# Stage 1: TypeScript / React + Dragology + KaTeX static bundle
FROM node:22-slim AS web_builder
WORKDIR /app/frontend
COPY frontend/package.json frontend/package-lock.json ./
RUN npm ci --no-audit --no-fund
COPY frontend/ ./
RUN npm run build

# Stage 2: Precompile Lean 4 v4.37.1 + MathWarsLib (.olean layer)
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

# Stage 3: Stateless Cloud Run runtime (runs inside Cloud Run's gVisor container sandbox)
FROM python:3.12-slim-bookworm
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates libgmp10 \
    && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/opt/elan
ENV PATH="/opt/elan/toolchains/leanprover--lean4---v4.37.1/bin:/opt/elan/bin:${PATH}"
COPY --from=lean_builder /opt/elan /opt/elan
COPY --from=lean_builder /app/lean_env /app/lean_env

WORKDIR /app
COPY pyproject.toml ./
COPY backend/ ./backend/
RUN pip install --no-cache-dir -e .

COPY --from=web_builder /app/frontend/dist /app/frontend/dist

ENV MATHWARS_LEAN_ENV=/app/lean_env
ENV MATHWARS_FRONTEND_DIST=/app/frontend/dist
ENV PORT=8080

EXPOSE 8080
CMD ["uvicorn", "--factory", "mathwars.app:create_app", "--host", "0.0.0.0", "--port", "8080"]
