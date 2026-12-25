FROM ubuntu:24.04
ENV DEBIAN_FRONTEND=noninteractive

# Thin verifier image (~420 MB): keeps Lean v4.36.0 toolchain & Mathlib `.olean` cache
# on external NAS storage (/mnt/user/... mounted at /cache) instead of /var/lib/docker.
RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    git \
    build-essential \
    libgmp-dev \
    zstd \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -m -u 10001 verifier

ENV ELAN_HOME=/cache/elan
ENV PATH="/cache/elan/bin:${PATH}"

COPY docker/tao-verifier/init-cache.sh /usr/local/bin/init-cache.sh
COPY docker/tao-verifier/verify-tao.sh /usr/local/bin/verify-tao.sh
RUN sed -i 's/\r$//' /usr/local/bin/init-cache.sh /usr/local/bin/verify-tao.sh \
    && chmod 755 /usr/local/bin/init-cache.sh /usr/local/bin/verify-tao.sh

USER verifier

ENTRYPOINT ["/usr/local/bin/verify-tao.sh"]
