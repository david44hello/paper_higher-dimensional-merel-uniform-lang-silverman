# Higher-Dimensional Merel Torsion Bounds and the Uniform Lang–Silverman Conjecture for Abelian Varieties over Number Fields

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 12, 2026; This version: December 17, 2026)  
**Zenodo DOI (latest version):** [10.5281/zenodo.25146586](https://doi.org/10.5281/zenodo.25146586) (v1: [10.5281/zenodo.25146587](https://doi.org/10.5281/zenodo.25146587))  
**Hexagon:** [hexagon:2612.01616](https://hexagonmath.org/2612.01616)  
**Companion paper:** *Hindry's (2007) Generalized Szpiro Conjecture Holds in All Dimensions* — Zenodo [10.5281/zenodo.25143999](https://doi.org/10.5281/zenodo.25143999) ([GitHub](https://github.com/david44hello/paper_hindry-2007-generalized-szpiro-all-dimensions))

## Abstract

We prove that any linear generalized Szpiro inequality over Q (bounding the stable Faltings height linearly in the radical log-conductor) implies both the higher-dimensional Merel uniform torsion conjecture and the uniform Lang–Silverman canonical height lower bound conjecture for every g-dimensional abelian variety over every number field of degree at most d, without semistability or polarization restrictions. In particular, rational torsion is bounded in terms of (g, d) alone, every point generating a Zariski-dense subgroup has canonical height at least a uniform positive multiple of max{h_Fal(A), 1}, and every non-torsion point has a uniform positive lower bound. Combined with our companion preprint (building on OpenAI's unrefereed December 2026 truncated Vojta preprint), this yields both conjectures across all (g, d) via a direct Arakelov proof introducing an ideal-power jet construction, a three-case slope floor, a lattice box-coset bound in Z^8, and a uniform Weil-restriction height comparison. Several steps of the proofs are verified in Lean.

## Contents

- `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v2.pdf` — Complete manuscript, version `v2` (30 pages, 3 figures, 1 table; Sections 1–6; MD5 `aeefc9ff3ee1f555eefd5d870e2282d1`).
- `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v2.tex` — Self-contained single-file public LaTeX source (all vector figures inline; MD5 `abbdc3514bf3076e21569285320aabec`).
- `lean/` — Lean 4 formalization and `lake comparator` suite (zero custom axioms; checked with `lake comparator` using `nanoda`). Start with `lean/README.md` and `lean/WHAT_TO_READ.md`. Version `v2` adds this formalization; the theorems and proofs of the paper are unchanged from `v1` (preserved at tag [`v1`](https://github.com/david44hello/paper_higher-dimensional-merel-uniform-lang-silverman/tree/v1)).
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.

## Rights

- Manuscript (`Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v2.{pdf,tex}`): Copyright © Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion (`lean/`) and repository documentation: Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
