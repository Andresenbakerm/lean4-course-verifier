FROM debian:bookworm-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    git \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -m -u 10001 verifier

ENV ELAN_HOME=/opt/elan
ENV PATH="/opt/elan/bin:${PATH}"

# Install elan and pin the toolchain from the target Lean 4 repo
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none

WORKDIR /workspace/base-repo
COPY sample-lean-repo/ /workspace/base-repo/

# Install the exact repo toolchain (pinned >= v4.35.0 so lake check / lake comparator ship in-toolchain)
# and prebuild .olean artifacts into the image layer.
# For Mathlib-based repos, see docker/tao-verifier/Dockerfile (external cache mount + `lake exe cache get!`).
RUN elan toolchain install "$(cat lean-toolchain | tr -d '\r\n')" \
    && lake build \
    && chmod -R a+rX /opt/elan /workspace/base-repo

COPY docker/lean-verifier/verify.sh /usr/local/bin/verify.sh
RUN sed -i 's/\r$//' /usr/local/bin/verify.sh && chmod 755 /usr/local/bin/verify.sh

USER verifier

ENTRYPOINT ["/usr/local/bin/verify.sh"]
