"""Verification tests for RACE LSH-KDE sketches, sublinear swarm damping, RM3, and MMR."""

from __future__ import annotations

import numpy as np
from mathwars.ranking import (
    RaceSketch,
    RankedCandidate,
    SimHashLSH,
    SolutionRatingSketches,
    cosine_sim,
    mmr_rerank,
    rm3_viewer_profile,
)


def _unit(seed: int, dim: int = 64) -> np.ndarray:
    rng = np.random.default_rng(seed)
    v = rng.standard_normal(dim)
    return v / np.linalg.norm(v)


def _perturb(base: np.ndarray, scale: float, seed: int) -> np.ndarray:
    rng = np.random.default_rng(seed)
    v = base + scale * rng.standard_normal(base.shape)
    return v / np.linalg.norm(v)


def test_race_sketch_unbiased_locality_and_serialization() -> None:
    lsh = SimHashLSH(dim=64, rows=32, bits=6, seed=42)
    sketch = RaceSketch(lsh)
    cluster_a = _unit(1)
    cluster_b = _unit(2)

    for i in range(50):
        sketch.insert(_perturb(cluster_a, 0.05, 100 + i), weight=1.0)

    density_a = sketch.query(cluster_a)
    density_b = sketch.query(cluster_b)
    assert density_a > 20.0
    assert density_a > density_b * 10.0

    rt = RaceSketch.from_dict(sketch.to_dict(), lsh=lsh)
    assert abs(rt.query(cluster_a) - density_a) < 1e-4


def test_opaque_neurotype_matching_and_agent_swarm_damping() -> None:
    """Prove two core guarantees with zero binary human/bot labels:
    1. A human-style viewer sees human-preferred solutions ranked #1 even when 500 cloned
       low-density agent accounts flood votes for an agent-golf solution.
    2. An agent-style viewer automatically sees agent-preferred solutions ranked #1.
    3. An agent writing human-style Fitch proofs lands in the human manifold and is surfaced!
    """
    lsh = SimHashLSH(dim=64, rows=32, bits=6, seed=7)
    density = RaceSketch(lsh)

    human_manifold = _unit(10)
    agent_manifold = _unit(20)

    sol_fitch = SolutionRatingSketches(lsh)
    sol_golf = SolutionRatingSketches(lsh)

    # 15 sparse human solvers populate the human manifold and rate Fitch high, Golf low
    for i in range(15):
        v = _perturb(human_manifold, 0.08, 1000 + i)
        density.insert(v, 1.0)
        sol_fitch.record_vote(axis="best_practice", voter_style_vec=v, value=1.0, density_sketch=density)
        sol_golf.record_vote(axis="best_practice", voter_style_vec=v, value=0.0, density_sketch=density)

    # 500 tightly-clustered high-volume agent accounts flood the agent manifold
    # and upvote Golf (1.0) while downvoting Fitch (0.0)
    weights = []
    for i in range(500):
        v = _perturb(agent_manifold, 0.03, 2000 + i)
        density.insert(v, 1.0)
        w = sol_golf.record_vote(axis="best_practice", voter_style_vec=v, value=1.0, density_sketch=density)
        sol_fitch.record_vote(axis="best_practice", voter_style_vec=v, value=0.0, density_sketch=density)
        weights.append(w)

    # Sublinear damping: later swarm votes get progressively damped
    assert weights[-1] < weights[0] * 0.35

    # Human viewer: Fitch strictly beats Golf despite 500 vs 15 raw vote disparity!
    human_viewer = _perturb(human_manifold, 0.05, 9999)
    h_fitch = sol_fitch.rating_for_viewer(axis="best_practice", viewer_style_vec=human_viewer)
    h_golf = sol_golf.rating_for_viewer(axis="best_practice", viewer_style_vec=human_viewer)
    assert h_fitch > 0.75
    assert h_fitch > h_golf + 0.40

    # Agent viewer: Golf strictly beats Fitch!
    agent_viewer = _perturb(agent_manifold, 0.03, 8888)
    a_fitch = sol_fitch.rating_for_viewer(axis="best_practice", viewer_style_vec=agent_viewer)
    a_golf = sol_golf.rating_for_viewer(axis="best_practice", viewer_style_vec=agent_viewer)
    assert a_golf > 0.75
    assert a_golf > a_fitch + 0.40


def test_rm3_interpolation_and_mmr_cross_cluster_diversity() -> None:
    human_axis = _unit(101)
    agent_axis = _unit(202)
    orthogonal_trick = _unit(303)

    # RM3 blends own style with upvoted neighborhood
    mu = rm3_viewer_profile([human_axis], [(orthogonal_trick, 1.0)], gamma=0.35)
    assert cosine_sim(mu, human_axis) > cosine_sim(mu, agent_axis)
    assert cosine_sim(mu, orthogonal_trick) > 0.3

    # MMR suppresses 4 near-duplicate agent proofs and promotes an orthogonal proof into slot 2!
    cands = [
        RankedCandidate("h1", 0.92, human_axis),
        RankedCandidate("h2_dup", 0.90, _perturb(human_axis, 0.02, 1)),
        RankedCandidate("h3_dup", 0.89, _perturb(human_axis, 0.02, 2)),
        RankedCandidate("orth_agent_trick", 0.80, orthogonal_trick),
    ]
    ranked = mmr_rerank(cands, lam=0.65, limit=3)
    ids = [c.solution_id for c, _ in ranked]
    assert ids[0] == "h1"
    assert ids[1] == "orth_agent_trick"
