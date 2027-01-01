"""Runtime settings loaded from `MATHWARS_*` environment variables."""

from __future__ import annotations

import secrets
from pathlib import Path
from typing import Literal

from pydantic import Field
from pydantic_settings import BaseSettings, SettingsConfigDict

_REPO_ROOT = Path(__file__).resolve().parents[2]


class Settings(BaseSettings):
    """Application configuration (`MATHWARS_*`).

    `google.genai.Client()` and `google.cloud.firestore.Client()` resolve their
    own credentials and project identifiers directly from standard environment
    variables and Application Default Credentials.
    """

    model_config = SettingsConfigDict(env_prefix="MATHWARS_", extra="ignore")

    model_interactive: str = "gemini-helium"
    model_deep: str = "gemini-4-neon"
    model_decision: str = "gemini-decision-2"
    model_embedding: str = "gemini-embedding-2"
    embedding_dim: int = 768

    lean_env: Path = _REPO_ROOT / "lean_env"
    lean_timeout_s: float = 25.0
    use_bwrap: bool = True

    storage: Literal["sqlite", "firestore"] = "sqlite"
    sqlite_path: Path = _REPO_ROOT / ".local_mathwars.db"
    firestore_prefix: str = "mathwars_"

    session_secret: str = Field(default_factory=lambda: secrets.token_hex(32))
    rate_limit_rpm: int = 60
    frontend_dist: Path = _REPO_ROOT / "frontend" / "dist"
