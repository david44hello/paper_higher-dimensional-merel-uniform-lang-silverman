# Higher-Dimensional Merel Torsion Bounds and the Uniform Lang–Silverman Conjecture for Abelian Varieties over Number Fields

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/SWDTT.SPERI  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25552932  
**Zenodo DOI (all versions):** https://doi.org/10.5281/zenodo.25146586  
**Hexagon:** https://hexagonmath.org/2612.01616  
**Companion paper:** *Hindry's (2007) Generalized Szpiro Conjecture Holds in All Dimensions* — Zenodo [10.5281/zenodo.25143999](https://doi.org/10.5281/zenodo.25143999) ([GitHub](https://github.com/david44hello/paper_hindry-2007-generalized-szpiro-all-dimensions))

## Abstract

We prove that any linear generalized Szpiro inequality over Q (bounding the stable Faltings height linearly in the radical log-conductor) implies both the higher-dimensional Merel uniform torsion conjecture and the uniform Lang–Silverman canonical height lower bound conjecture for every g-dimensional abelian variety over every number field of degree at most d, without semistability or polarization restrictions. In particular, rational torsion is bounded in terms of (g, d) alone, every point generating a Zariski-dense subgroup has canonical height at least a uniform positive multiple of max{h_Fal(A), 1}, and every non-torsion point has a uniform positive lower bound. Combined with our companion preprint (building on OpenAI's unrefereed December 2026 truncated Vojta preprint), this yields both conjectures across all (g, d) via a direct Arakelov proof introducing an ideal-power jet construction, a three-case slope floor, a lattice box-coset bound in Z^8, and a uniform Weil-restriction height comparison.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_higher-dimensional-merel-uniform-lang-silverman/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 2 of 5 checked statements are proved unconditionally (the box-slice bound in equation 5.6 of part 3 of Lemma 5.3 for every subgroup of Z^n and the Z^8 covering contradiction ending Proposition 5.4), and 3 (equation 1.2 in Theorem 1.1, Theorem 1.2, and Corollary 1.3) are proved from an arithmetic-geometry interface packaging published inputs of Section 2, Hypothesis S8gd or the companion Szpiro input of Goel (2026, Corollary 1.2(1)), and two explicit records packaging the unformalized scheme-theoretic steps of Sections 3.2–3.4, Lemma 5.1, and part 2 of Lemma 5.3, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The geometric statements of Theorems 1.1 and 1.2, Corollary 1.3, Propositions 3.1, 4.2, 4.4, 5.2, and 5.4, Corollaries 4.3 and 4.5, and Lemmas 3.3–3.5, 4.1, 5.1, 5.3, and 5.5 for actual abelian varieties over number fields are not formalized as stated.

## Contents

- `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3.pdf` — Complete manuscript, version `v3` (29 pages, 3 figures, 1 table; Sections 1–6).
- `Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v3.tex` — Self-contained single-file public LaTeX source (all vector figures inline).
- `lean/` — Lean 4 formalization and `lake comparator` suite (pinned at tag [`v2`](https://github.com/david44hello/paper_higher-dimensional-merel-uniform-lang-silverman/tree/v2/lean)). Start with `lean/README.md` and `lean/WHAT_TO_READ.md`.

## Rights

- Manuscript (`Goel_Higher_Dimensional_Merel_Uniform_Lang_Silverman_v2.{pdf,tex}`): Copyright © Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion (`lean/`) and repository documentation: Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:26:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
