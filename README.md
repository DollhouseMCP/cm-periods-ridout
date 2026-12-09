# CM periods and finite-prime approximation

Mick Darling, Dollhouse Research.

The project studies two-sided finite-prime bounds on approximation to real
CM elliptic periods. Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` are pinned.

The Lean source from Gregory V. Chudnovsky and David V. Chudnovsky is an
external dependency. Fetch it with `scripts/fetch_cm_source.sh`. The script
verifies the archive SHA-256 and runs the authors’ manifest verifier. The
fetched dependency stays under the ignored `vendor/` directory.
[arXiv:2610.31112v1](https://arxiv.org/abs/2610.31112v1)

The upstream period theorem takes an oriented period lattice with normalized
Weierstrass invariants, membership of the real differential period,
a lattice-preserving CM scalar outside the integers, and nonvanishing of the
derivative of the full-lattice theta multiplier at zero.
