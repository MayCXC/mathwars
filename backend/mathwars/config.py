"""Runtime configuration for MathWars backend."""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Settings:
    """Server-side configuration loaded from environment variables (never exposed to clients)."""

    # Gemini API (official google-genai >= 3.2.0)
    gemini_api_key: str
    model_interactive: str
    model_deep: str
    model_decision: str
    model_embedding: str
    embedding_dim: int

    # Lean 4 / lean-beam verifier
    lean_env_dir: Path
    lean_timeout_s: float
    lean_use_bwrap: bool

    # Storage: "sqlite" (local dev/tests) or "firestore" (Cloud Run prod via ADC)
    storage_backend: str
    sqlite_path: Path
    firestore_project: str
    firestore_collection_prefix: str

    # Security & abuse limits
    session_secret: str
    max_requests_per_min: int
    frontend_dist_dir: Path

    @classmethod
    def from_env(cls) -> Settings:
        repo_root = Path(__file__).resolve().parents[2]
        # Read strictly GEMINI_API_KEY (never GOOGLE_API_KEY, which may belong to another account in ~/.hermes/.env)
        api_key = (os.environ.get("GEMINI_API_KEY") or "").strip()
        lean_env = Path(os.environ.get("MATHWARS_LEAN_ENV", str(repo_root / "lean_env"))).resolve()
        sqlite_path = Path(os.environ.get("MATHWARS_SQLITE_PATH", str(repo_root / ".local_mathwars.db"))).resolve()
        frontend_dist = Path(
            os.environ.get("MATHWARS_FRONTEND_DIST", str(repo_root / "frontend" / "build" / "web"))
        ).resolve()
        return cls(
            gemini_api_key=api_key,
            model_interactive=os.environ.get("MATHWARS_MODEL_INTERACTIVE", "gemini-helium"),
            model_deep=os.environ.get("MATHWARS_MODEL_DEEP", "gemini-4-neon"),
            model_decision=os.environ.get("MATHWARS_MODEL_DECISION", "gemini-decision-2"),
            model_embedding=os.environ.get("MATHWARS_MODEL_EMBEDDING", "gemini-embedding-2"),
            embedding_dim=int(os.environ.get("MATHWARS_EMBEDDING_DIM", "768")),
            lean_env_dir=lean_env,
            lean_timeout_s=float(os.environ.get("MATHWARS_LEAN_TIMEOUT_S", "25.0")),
            lean_use_bwrap=os.environ.get("MATHWARS_USE_BWRAP", "auto").lower() != "false",
            storage_backend=os.environ.get("MATHWARS_STORAGE", "sqlite").strip().lower(),
            sqlite_path=sqlite_path,
            firestore_project=os.environ.get("GOOGLE_CLOUD_PROJECT", ""),
            firestore_collection_prefix=os.environ.get("MATHWARS_FIRESTORE_PREFIX", "mathwars_"),
            session_secret=os.environ.get("MATHWARS_SESSION_SECRET", "dev-mathwars-ephemeral-secret"),
            max_requests_per_min=int(os.environ.get("MATHWARS_RATE_LIMIT_RPM", "60")),
            frontend_dist_dir=frontend_dist,
        )
