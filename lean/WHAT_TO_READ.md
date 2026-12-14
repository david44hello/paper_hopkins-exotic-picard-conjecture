<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `HopkinsExoticPicardTarget.hopkins_exotic_picard_core_engines`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `HopkinsExoticPicardTarget.hopkins_exotic_picard_core_engines`, assembling all six pillars directly from the unconditional `HopkinsExoticPicard` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 7-row index mapping the unified target theorem and its 6 supporting unconditional declarations to Sections 1.2, 3.1–3.3, 4.1, 5.3, 6.1–6.2, and Appendices A.1–A.2 of *Hopkins's (1994) Exotic Picard Conjecture Is True at All Primes and Heights*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`HopkinsExoticPicard/`):**
   - `Core.lean` — Shared definitions for numerical parameters (`cumulativeDrift`, `filtrationCutoff`, `centralAnnihilatorExp`, `filtrationLengthBound`, `exponentBound`), inhomogeneous group cochains and central homotopy, sequential inverse systems, and descending filtrations.
   - `CentralHomotopy.lean` — Pillar 1 & 2 proofs (explicit central cochain homotopy Eq. (3.5), continuity preservation, cocycle annihilation, and optimal `p`-adic central-annihilator exponents `e_p(t)` Eq. (1.2)).
   - `ProfiniteCohomology.lean` — Pillar 3 proofs (Mittag–Leffler `lim^1 = 0`, finite inverse systems are Mittag–Leffler, and compact Hausdorff `ℤ_p`-Nakayama finite generation).
   - `PadicUnitGroup.lean` — Pillar 4 proof (Hensel–Newton `p`-th power inclusion Eq. (A.1) and full unit-group structure theorem `Additive Aˣ ≃+ ℤ_p^d × T` for finite commutative `ℤ_p`-algebras, Lemma 6.1 & Appendix A.2).
   - `ProfiniteStructure.lean` — Pillar 5 proofs (profinite abelian extension splitting `P ≃+ ℤ_p^r × T`, coprime canonical splitting `T ≃+ F × K`, and exact `p = 2, n ≥ 3` torsion classification).
   - `FiltrationBounds.lean` — Pillar 6 proofs (filtered finite abelian `p`-group length bound `L_{n,p}(k)`, exponent bound `M_{n,p}(k)`, and large-prime vanishing `L = 0, M = 1`).
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating external chromatic homotopy theory inputs outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
