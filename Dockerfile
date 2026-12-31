# Reproducible multi-stage OCI Containerfile/Dockerfile for MathWars
# 100% official first-party base images & toolchains:
#   1. Official Debian + official flutter/flutter 3.41.6 (`flutter build web --wasm --release`)
#   2. Official Debian + official leanprover/elan Lean 4 v4.37.1 (bundled `lean-beam`) + MathWarsLib `.olean`
#   3. Official Python 3.12 + FastAPI + google-genai>=3.2 + SymPy + Firestore + stateless MCP on Cloud Run

# --- Stage 1: Flutter Web (--wasm) build ---
FROM debian:bookworm-slim AS flutter_builder
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl git unzip xz-utils zip libglu1-mesa \
    && rm -rf /var/lib/apt/lists/*
RUN git clone --depth 1 --branch 3.41.6 https://github.com/flutter/flutter.git /opt/flutter \
    && git config --global --add safe.directory /opt/flutter
ENV PATH="/opt/flutter/bin:/opt/flutter/bin/cache/dart-sdk/bin:${PATH}"
RUN flutter config --no-analytics && flutter precache --web
WORKDIR /app/frontend
COPY frontend/pubspec.yaml frontend/pubspec.lock* ./
RUN flutter pub get
COPY frontend/ ./
RUN flutter build web --wasm --release

# --- Stage 2: Precompile Lean 4 v4.37.1 + MathWarsLib (.olean layer) ---
FROM debian:bookworm-slim AS lean_builder
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    curl ca-certificates git zstd xz-utils \
    && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan
ENV PATH="/opt/elan/bin:${PATH}"
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain leanprover/lean4:v4.37.1
WORKDIR /app/lean_env
COPY lean_env/ ./
RUN lake build MathWarsLib

# --- Stage 3: Final Cloud Run runtime ---
FROM python:3.12-slim-bookworm
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    bubblewrap ca-certificates libgmp10 \
    && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/opt/elan
ENV PATH="/opt/elan/bin:${PATH}"
COPY --from=lean_builder /opt/elan /opt/elan
COPY --from=lean_builder /app/lean_env /app/lean_env

WORKDIR /app
COPY pyproject.toml ./
COPY backend/ ./backend/
RUN pip install --no-cache-dir -e .

COPY --from=flutter_builder /app/frontend/build/web /app/frontend/build/web

ENV MATHWARS_LEAN_ENV=/app/lean_env
ENV MATHWARS_FRONTEND_DIST=/app/frontend/build/web
ENV MATHWARS_USE_BWRAP=true
ENV PORT=8080

EXPOSE 8080
CMD ["uvicorn", "mathwars.app:app", "--host", "0.0.0.0", "--port", "8080"]
