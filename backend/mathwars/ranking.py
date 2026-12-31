"""Opaque agent-and-human-agnostic solution ranking via RACE sketches, RM3, and MMR.

References:
- Coleman & Shrivastava (WWW '20, arXiv:1912.02283): RACE (Repeated Array of Count
  Estimators) — LSH-indexed streaming sketches for unbiased angular Kernel Density
  Estimation (KDE) in fixed O(R * 2^k) memory without storing raw voter profiles.
- Lavrenko & Croft (SIGIR '01): RM3 query/profile interpolation for smooth neighborhood
  adaptation and cold-start handling.
- Carbonell & Goldstein (SIGIR '98): MMR (Maximal Marginal Relevance) diversity reranking
  to suppress near-duplicate solution floods while cross-pollinating orthogonal proofs.

Neither humans nor agents are blocked, labeled, or gatekept: every solver lives at a
continuous style coordinate derived from their submitted proof embeddings and structural
signals. Crowded high-volume regions (e.g. automated swarms) are sublinearly damped by
local RACE density, while viewers automatically receive ratings matched to their own
style neighborhood plus MMR-selected orthogonal proofs from other clusters.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass, field
from typing import Any

import numpy as np


def _l2_normalize(vec: np.ndarray) -> np.ndarray:
    arr = np.asarray(vec, dtype=np.float64).ravel()
    norm = float(np.linalg.norm(arr))
    if norm <= 1e-12:
        return arr
    return arr / norm


def cosine_sim(a: Sequence[float] | np.ndarray, b: Sequence[float] | np.ndarray) -> float:
    va = _l2_normalize(np.asarray(a, dtype=np.float64))
    vb = _l2_normalize(np.asarray(b, dtype=np.float64))
    if va.size == 0 or va.size != vb.size:
        return 0.0
    return float(np.clip(np.dot(va, vb), -1.0, 1.0))


class SimHashLSH:
    """Deterministic Signed Random Projections LSH family for angular (cosine) RACE sketches.

    Given `rows=R` independent tables of `bits=k` unit hyperplanes in R^d, the collision
    probability of vectors u, v with angle theta = arccos(cos(u, v)) is:
        P[h_r(u) == h_r(v)] = (1 - theta / pi)^k
    which is a positive-definite monotonic angular kernel directly approximated by RACE.
    """

    def __init__(self, dim: int, *, rows: int = 16, bits: int = 6, seed: int = 20261231) -> None:
        self.dim = int(dim)
        self.rows = int(rows)
        self.bits = int(bits)
        self.width = 1 << self.bits
        self.seed = int(seed)
        rng = np.random.default_rng(self.seed)
        # Shape: (rows, bits, dim)
        planes = rng.standard_normal((self.rows, self.bits, self.dim))
        self._planes = planes
        self._bit_weights = (1 << np.arange(self.bits, dtype=np.int64))

    def hashes(self, vec: Sequence[float] | np.ndarray) -> np.ndarray:
        """Return int64 bucket indices of shape `(rows,)` in `[0, 2^bits)`."""
        v = _l2_normalize(np.asarray(vec, dtype=np.float64))
        if v.size != self.dim:
            raise ValueError(f"Expected vector of dim {self.dim}, got {v.size}")
        # projections shape: (rows, bits)
        proj = np.tensordot(self._planes, v, axes=([2], [0]))
        bits_on = (proj >= 0.0).astype(np.int64)
        return bits_on @ self._bit_weights


class RaceSketch:
    """Fixed-size RACE (Repeated Array of Count Estimators) streaming kernel-sum sketch.

    Stores a `rows x width` float array (`16 x 64 = 1024` floats = ~4 KB) and estimates
    weighted angular kernel sums `sum_i w_i * K_LSH(q, x_i)` in O(rows) time.
    """

    def __init__(
        self,
        lsh: SimHashLSH,
        counts: np.ndarray | None = None,
    ) -> None:
        self.lsh = lsh
        if counts is None:
            self.counts = np.zeros((lsh.rows, lsh.width), dtype=np.float64)
        else:
            arr = np.asarray(counts, dtype=np.float64)
            if arr.shape != (lsh.rows, lsh.width):
                raise ValueError(f"Expected shape {(lsh.rows, lsh.width)}, got {arr.shape}")
            self.counts = arr.copy()

    def insert(self, vec: Sequence[float] | np.ndarray, weight: float = 1.0) -> None:
        idx = self.lsh.hashes(vec)
        self.counts[np.arange(self.lsh.rows), idx] += float(weight)

    def query(self, vec: Sequence[float] | np.ndarray, *, median_of_means_groups: int = 4) -> float:
        """Estimate weighted kernel density at `vec` using median-of-means across LSH rows."""
        idx = self.lsh.hashes(vec)
        vals = self.counts[np.arange(self.lsh.rows), idx]
        if median_of_means_groups > 1 and self.lsh.rows >= median_of_means_groups:
            groups = np.array_split(vals, median_of_means_groups)
            means = [float(np.mean(g)) for g in groups if len(g) > 0]
            return float(np.median(means))
        return float(np.mean(vals))

    def merge(self, other: RaceSketch) -> RaceSketch:
        return RaceSketch(self.lsh, self.counts + other.counts)

    def to_dict(self) -> dict[str, Any]:
        return {
            "dim": self.lsh.dim,
            "rows": self.lsh.rows,
            "bits": self.lsh.bits,
            "seed": self.lsh.seed,
            "counts": [round(float(x), 6) for x in self.counts.ravel()],
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any], lsh: SimHashLSH | None = None) -> RaceSketch:
        if lsh is None:
            lsh = SimHashLSH(
                dim=int(data["dim"]),
                rows=int(data["rows"]),
                bits=int(data["bits"]),
                seed=int(data["seed"]),
            )
        arr = np.asarray(data["counts"], dtype=np.float64).reshape((lsh.rows, lsh.width))
        return cls(lsh, arr)


def swarm_damping_weight(local_density: float) -> float:
    """Harmonic inverse-density damping `1 / (1 + max(0, density))`.

    Because the discrete integral `sum_{i=0}^{N-1} 1 / (1 + i) = H_N ~ ln(N)`, any
    tightly clustered automated swarm of size N accumulates only O(ln N) total vote mass
    instead of O(N) — mathematically matching logarithmic cardinality scaling while keeping
    every voter completely unlabeled and symmetric.
    """
    return 1.0 / (1.0 + max(0.0, float(local_density)))


class SolutionRatingSketches:
    """Per-solution dual-axis (Best Practice & Clever) Nadaraya-Watson RACE sketches."""

    AXES = ("best_practice", "clever")

    def __init__(self, lsh: SimHashLSH) -> None:
        self.lsh = lsh
        self.num: dict[str, RaceSketch] = {ax: RaceSketch(lsh) for ax in self.AXES}
        self.den: dict[str, RaceSketch] = {ax: RaceSketch(lsh) for ax in self.AXES}
        self.raw_votes: dict[str, int] = {ax: 0 for ax in self.AXES}

    def record_vote(
        self,
        *,
        axis: str,
        voter_style_vec: Sequence[float] | np.ndarray,
        value: float,
        density_sketch: RaceSketch | None = None,
    ) -> float:
        """Record a vote `value in [0, 1]` weighted by local RACE density damping."""
        if axis not in self.AXES:
            raise ValueError(f"Unknown voting axis {axis!r}; expected one of {self.AXES}")
        val = max(0.0, min(1.0, float(value)))
        local_d = density_sketch.query(voter_style_vec) if density_sketch is not None else 0.0
        w = swarm_damping_weight(local_d)
        self.num[axis].insert(voter_style_vec, w * val)
        self.den[axis].insert(voter_style_vec, w)
        if val > 0.0:
            self.raw_votes[axis] += 1
        return w

    def rating_for_viewer(
        self,
        *,
        axis: str,
        viewer_style_vec: Sequence[float] | np.ndarray,
        prior_mean: float = 0.5,
        prior_strength: float = 0.25,
    ) -> float:
        """Bayesian-smoothed kernel-weighted rating in `[0, 1]` matched to `viewer_style_vec`."""
        if axis not in self.AXES:
            raise ValueError(f"Unknown voting axis {axis!r}")
        n_hat = max(0.0, self.num[axis].query(viewer_style_vec))
        d_hat = max(0.0, self.den[axis].query(viewer_style_vec))
        return (n_hat + prior_strength * prior_mean) / (d_hat + prior_strength)

    def to_dict(self) -> dict[str, Any]:
        return {
            "raw_votes": dict(self.raw_votes),
            "num": {ax: self.num[ax].to_dict() for ax in self.AXES},
            "den": {ax: self.den[ax].to_dict() for ax in self.AXES},
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any], lsh: SimHashLSH) -> SolutionRatingSketches:
        obj = cls(lsh)
        obj.raw_votes = {ax: int((data.get("raw_votes") or {}).get(ax, 0)) for ax in cls.AXES}
        for ax in cls.AXES:
            if ax in (data.get("num") or {}):
                obj.num[ax] = RaceSketch.from_dict(data["num"][ax], lsh=lsh)
            if ax in (data.get("den") or {}):
                obj.den[ax] = RaceSketch.from_dict(data["den"][ax], lsh=lsh)
        return obj


def rm3_viewer_profile(
    own_proof_vecs: Sequence[Sequence[float] | np.ndarray],
    neighborhood_vecs: Sequence[tuple[Sequence[float] | np.ndarray, float]] = (),
    *,
    gamma: float = 0.35,
) -> np.ndarray:
    """Lavrenko & Croft RM3 interpolation on the unit embedding sphere.

    Blends a solver's own submitted-proof centroid with weighted top pseudo-relevant
    solutions (`(1 - gamma) * mu_own + gamma * sum_s p(s) * e_s`), handling cold-start
    gracefully and letting human-style agents naturally enter the human manifold.
    """
    own_arrs = [_l2_normalize(np.asarray(v, dtype=np.float64)) for v in own_proof_vecs if len(v) > 0]
    nb_items = [
        (_l2_normalize(np.asarray(v, dtype=np.float64)), max(0.0, float(w)))
        for v, w in neighborhood_vecs
        if len(v) > 0 and w > 0.0
    ]

    if not own_arrs and not nb_items:
        return np.zeros(0, dtype=np.float64)
    if not own_arrs:
        total_w = sum(w for _, w in nb_items)
        return _l2_normalize(sum(v * (w / total_w) for v, w in nb_items))

    mu_own = _l2_normalize(np.mean(np.stack(own_arrs, axis=0), axis=0))
    if not nb_items or gamma <= 0.0:
        return mu_own

    total_w = sum(w for _, w in nb_items)
    mu_nb = _l2_normalize(sum(v * (w / total_w) for v, w in nb_items))
    g = max(0.0, min(1.0, float(gamma)))
    return _l2_normalize((1.0 - g) * mu_own + g * mu_nb)


@dataclass(frozen=True)
class RankedCandidate:
    """One solution card entering MMR diversity reranking."""

    solution_id: str
    relevance: float  # viewer-matched RACE rating (plus optional prior/axis blend)
    embedding: np.ndarray
    metadata: dict[str, Any] = field(default_factory=dict)


def mmr_rerank(
    candidates: Sequence[RankedCandidate],
    *,
    lam: float = 0.72,
    limit: int = 20,
) -> list[tuple[RankedCandidate, float]]:
    """Carbonell & Goldstein Maximal Marginal Relevance greedy reranker.

    At each step picks:
        argmax_{s not in S} [ lam * rel(s) - (1 - lam) * max_{s' in S} cos(e_s, e_{s'}) ]
    Suppresses near-duplicate proofs after the best representative while deliberately
    surfacing genuinely orthogonal proofs from contrasting style clusters.
    """
    pool = list(candidates)
    if not pool or limit <= 0:
        return []
    lam_c = max(0.0, min(1.0, float(lam)))

    selected: list[tuple[RankedCandidate, float]] = []
    remaining = list(pool)

    # First slot: pure highest viewer-matched relevance
    remaining.sort(key=lambda c: (-c.relevance, c.solution_id))
    first = remaining.pop(0)
    selected.append((first, first.relevance))

    while remaining and len(selected) < limit:
        best_idx = 0
        best_score = -math.inf
        for i, cand in enumerate(remaining):
            max_sim = max(cosine_sim(cand.embedding, chosen.embedding) for chosen, _ in selected)
            mmr_score = lam_c * cand.relevance - (1.0 - lam_c) * max_sim
            if mmr_score > best_score + 1e-12 or (
                abs(mmr_score - best_score) <= 1e-12 and cand.solution_id < remaining[best_idx].solution_id
            ):
                best_score = mmr_score
                best_idx = i
        picked = remaining.pop(best_idx)
        selected.append((picked, best_score))

    return selected
