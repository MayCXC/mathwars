"""Application settings via FastAPI's official `pydantic-settings` (`BaseSettings`) pattern.

Credential and cloud project discovery are NOT duplicated here:
- `google.genai.Client()` natively resolves `GOOGLE_API_KEY` / `GEMINI_API_KEY` / Vertex AI ADC
  (`https://aistudio.google.com/docs/api-key.md#set-api-env-var`).
- `google.cloud.firestore.Client()` natively resolves `GOOGLE_CLOUD_PROJECT` / Cloud Run ADC.
"""

from __future__ import annotations

import secrets
from pathlib import Path
from typing import Literal

from pydantic import Field
from pydantic_settings import BaseSettings, SettingsConfigDict

_REPO_ROOT = Path(__file__).resolve().parents[2]


class Settings(BaseSettings):
    """Server-side `MATHWARS_*` runtime settings (`https://fastapi.tiangolo.com/advanced/settings/`)."""

    model_config = SettingsConfigDict(env_prefix="MATHWARS_", extra="ignore")

    # Gemini model identifiers (`google-genai >= 3.2.0`)
    model_interactive: str = "gemini-helium"
    model_deep: str = "gemini-4-neon"
    model_decision: str = "gemini-decision-2"
    model_embedding: str = "gemini-embedding-2"
    embedding_dim: int = 768

    # Lean 4 / lean-beam verifier
    lean_env: Path = _REPO_ROOT / "lean_env"
    lean_timeout_s: float = 25.0
    use_bwrap: bool = True

    # Storage: "sqlite" (local dev/tests) or "firestore" (Cloud Run prod via ADC)
    storage: Literal["sqlite", "firestore"] = "sqlite"
    sqlite_path: Path = _REPO_ROOT / ".local_mathwars.db"
    firestore_prefix: str = "mathwars_"

    # Security & static bundle
    session_secret: str = Field(default_factory=lambda: secrets.token_hex(32))
    rate_limit_rpm: int = 60
    frontend_dist: Path = _REPO_ROOT / "frontend" / "build" / "web"
