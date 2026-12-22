# Multi-stage container build: Rust/WASM verified-core + React/Vite UI + Hono Node API

FROM rust:slim AS wasm-builder
WORKDIR /build
COPY rust-toolchain.toml ./
RUN apt-get update && apt-get install -y --no-install-recommends curl pkg-config libssl-dev \
    && rm -rf /var/lib/apt/lists/* \
    && rustup show active-toolchain \
    && curl https://rustwasm.github.io/wasm-pack/installer/init.sh -sSf | sh
COPY Cargo.toml Cargo.lock ./
COPY crates ./crates
RUN wasm-pack build crates/wasm-bridge --target web --out-dir ../../packages/core-wasm/pkg --out-name core_wasm

FROM node:22-slim AS web-builder
WORKDIR /app
COPY package.json package-lock.json tsconfig.base.json tsconfig.json ./
COPY packages ./packages
COPY --from=wasm-builder /build/packages/core-wasm/pkg ./packages/core-wasm/pkg
RUN npm ci
RUN npm run build:ui

FROM node:22-slim AS runtime
WORKDIR /app
ENV NODE_ENV=production
ENV PORT=8080
ENV SERVE_STATIC=1

COPY package.json package-lock.json ./
COPY packages/shared/package.json ./packages/shared/package.json
COPY packages/api/package.json ./packages/api/package.json
COPY packages/ui/package.json ./packages/ui/package.json
RUN npm ci --omit=dev

COPY packages/shared/src ./packages/shared/src
COPY packages/api/src ./packages/api/src
COPY --from=wasm-builder /build/packages/core-wasm/pkg ./packages/core-wasm/pkg
COPY --from=web-builder /app/packages/ui/dist ./packages/ui/dist

EXPOSE 8080
HEALTHCHECK --interval=30s --timeout=5s --start-period=5s --retries=3 \
  CMD node -e "fetch('http://127.0.0.1:' + (process.env.PORT || 8080) + '/api/health').then(r => process.exit(r.ok ? 0 : 1)).catch(() => process.exit(1))"

CMD ["npx", "tsx", "packages/api/src/entry.node.ts"]
