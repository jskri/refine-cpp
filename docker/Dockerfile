# Trixie is required for tlapm 1.6.0 (GLIBC_2.38).
FROM node:20.20.0-trixie

ENV CLAUDE_CODE_MAX_OUTPUT_TOKENS=128000

ARG TZ
ENV TZ="$TZ"

ARG CLAUDE_CODE_VERSION=latest


################################
# Base tools and Git
################################

RUN apt-get update && apt-get install -y --no-install-recommends \
  less git procps sudo fzf zsh man-db unzip gnupg2 gh \
  iptables ipset iproute2 dnsutils aggregate jq vim python3-pip python3-pytest \
  openjdk-21-jre-headless wget ca-certificates \
  && apt-get clean && rm -rf /var/lib/apt/lists/*

# --- CHANGED: add UID/GID args, default username to claude ---
ARG USERNAME=claude
ARG UID=1000
ARG GID=1000

# Rename the existing node user/group to $USERNAME and move home
RUN groupmod -n $USERNAME node && \
    groupmod -g $GID $USERNAME && \
    usermod -l $USERNAME -u $UID -d /home/$USERNAME -m node

RUN mkdir -p /usr/local/share/npm-global && \
    chown -R $USERNAME:$USERNAME /usr/local/share

RUN SNIPPET="export PROMPT_COMMAND='history -a' && export HISTFILE=/commandhistory/.bash_history" \
  && mkdir /commandhistory \
  && touch /commandhistory/.bash_history \
  && chown -R $USERNAME /commandhistory

ENV DEVCONTAINER=true

# --- CHANGED: /home/node -> /home/$USERNAME ---
RUN mkdir -p /workspace /home/$USERNAME/.claude && \
    chown -R $USERNAME:$USERNAME /workspace /home/$USERNAME/.claude

WORKDIR /workspace

ARG GIT_DELTA_VERSION=0.18.2
RUN ARCH=$(dpkg --print-architecture) && \
  wget "https://github.com/dandavison/delta/releases/download/${GIT_DELTA_VERSION}/git-delta_${GIT_DELTA_VERSION}_${ARCH}.deb" && \
  dpkg -i "git-delta_${GIT_DELTA_VERSION}_${ARCH}.deb" && \
  rm "git-delta_${GIT_DELTA_VERSION}_${ARCH}.deb"

# Install tlapm (TLA+ proof manager). The 1.6.0-pre assets are rebuilt nightly under
# the same tag, and some builds need a newer glibc than Trixie's (2.41): running
# `tlapm --version` makes such a build fail here rather than in ci/check.sh tlapm.
ARG TLAPM_VERSION=1.6.0-pre
ARG TLAPM_ARCH=x86_64-linux-gnu
RUN wget -q "https://github.com/tlaplus/tlapm/releases/download/${TLAPM_VERSION}/tlapm-${TLAPM_VERSION}-${TLAPM_ARCH}.tar.gz" && \
    tar xf "tlapm-${TLAPM_VERSION}-${TLAPM_ARCH}.tar.gz" && \
    rm "tlapm-${TLAPM_VERSION}-${TLAPM_ARCH}.tar.gz" && \
    mv tlapm/bin/tlapm /usr/local/bin/ && \
    mv tlapm/lib/tlapm/ /usr/local/lib/ && \
    rm -r tlapm && \
    tlapm --version

# Install TLC (tla2tools.jar), for model checking models/sllist (ci/check.sh tlc).
# A stable release: the v1.8.0 prerelease jar is replaced under the same tag.
ARG TLA_VERSION=1.7.4
ARG TLA_SHA256=936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88
RUN mkdir -p /opt/tla && \
    wget -q -O /opt/tla/tla2tools.jar "https://github.com/tlaplus/tlaplus/releases/download/v${TLA_VERSION}/tla2tools.jar" && \
    echo "${TLA_SHA256}  /opt/tla/tla2tools.jar" | sha256sum -c -


################################
# Conan
################################

ARG CONAN_VERSION=2.34.0
RUN wget -q "https://github.com/conan-io/conan/releases/download/${CONAN_VERSION}/conan-${CONAN_VERSION}-amd64.deb" && \
  dpkg -i "conan-${CONAN_VERSION}-amd64.deb" && \
  rm "conan-${CONAN_VERSION}-amd64.deb"

################################
# CMake
################################

ARG CMAKE_VERSION=4.5.1
RUN wget -q "https://github.com/Kitware/CMake/releases/download/v${CMAKE_VERSION}/cmake-${CMAKE_VERSION}-linux-x86_64.sh" && \
  chmod u+x "cmake-${CMAKE_VERSION}-linux-x86_64.sh" && \
  "./cmake-${CMAKE_VERSION}-linux-x86_64.sh" --prefix=/usr --skip-license && \
  rm "cmake-${CMAKE_VERSION}-linux-x86_64.sh"

#############################
# Custom
#############################

# libclang-rt-18-dev: sanitizer and libFuzzer runtimes (-fsanitize=..., debug_clang profile).
# pocl-opencl-icd: CPU OpenCL driver, so that refine::gpu tests and benchmarks
# run without a GPU (in CI).
RUN apt-get update && apt-get install -y --no-install-recommends \
  libudev-dev libasound2-dev \
  clang-18 clang-tidy-18 clang-format-18 libc++-18-dev libc++abi-18-dev libclang-rt-18-dev \
  pocl-opencl-icd \
  && apt-get clean && rm -rf /var/lib/apt/lists/*

RUN update-alternatives --install /usr/bin/clang++ clang++ /usr/bin/clang++-18 100 && \
    update-alternatives --install /usr/bin/clang clang /usr/bin/clang-18 100

###############################
# Python
###############################

# Installed in /usr/local/bin (not /root/.local/bin) so that $USERNAME can run uv.
RUN wget -q -O astral_install.sh https://astral.sh/uv/install.sh && \
    chmod +x astral_install.sh && \
    UV_INSTALL_DIR=/usr/local/bin UV_NO_MODIFY_PATH=1 ./astral_install.sh && \
    rm astral_install.sh

###############################
# Rocq (models/sorts)
###############################

# The versions of the Rocq Platform 2025.08 switch used for development. Installed in
# /opt/opam rather than the home directory (which a devcontainer may mount over), and
# on the PATH so that rocq/dune work without `opam env`.
# coq-core/coq-stdlib: compatibility packages providing coqc, coqdep, ... which dune's
# `(using coq ...)` mode (models/sorts/dune-project) runs; rocq-core only has `rocq`.
ARG OCAML_VERSION=4.14.2
ARG ROCQ_VERSION=9.1.0
ARG ROCQ_STDLIB_VERSION=9.0.0
ARG DUNE_VERSION=3.19.1
ENV OPAMROOT=/opt/opam
RUN apt-get update && apt-get install -y --no-install-recommends \
    opam libgmp-dev linux-libc-dev pkg-config && \
  export OPAMROOTISOK=1 OPAMYES=1 && \
  opam init --bare --disable-sandboxing --no-setup && \
  opam switch create rocq "ocaml-base-compiler.${OCAML_VERSION}" && \
  opam install --switch rocq "dune.${DUNE_VERSION}" \
    "rocq-core.${ROCQ_VERSION}" "rocq-stdlib.${ROCQ_STDLIB_VERSION}" \
    "coq-core.${ROCQ_VERSION}" "coq-stdlib.${ROCQ_STDLIB_VERSION}" && \
  opam clean --all-switches --download-cache --logs && \
  chown -R $USERNAME:$USERNAME /opt/opam && \
  apt-get clean && rm -rf /var/lib/apt/lists/*
ENV PATH=/opt/opam/rocq/bin:$PATH

#############################
# Clean
#############################

RUN apt-get remove -y --auto-remove \
        wget \
        ; \
    rm -rf /var/lib/apt/lists/*

USER $USERNAME
