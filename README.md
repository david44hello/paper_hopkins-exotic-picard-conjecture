# Hopkins's (1994) Exotic Picard Conjecture Is True at All Primes and Heights

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/KTUAA.IWOZK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25561996  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25195396  
**Hexagon:** https://hexagonmath.org/2612.02046  

## Abstract

We prove Hopkins's (1994) and Hovey–Strickland's (1999) conjecture that the exotic K(n)-local Picard group κₙ,ₚ is a finite abelian p-group for every prime p and every height n ≥ 1. Our proof combines the mod-p stabilizer cohomology finiteness theorem of OpenAI (2026) with the algebraic Picard computation and descent method of Barthel–Schlank–Stapleton–Weinstein (2025). We obtain explicit upper bounds on both the descent filtration length and the p-exponent of κₙ,ₚ in terms of the horizontal vanishing line parameters (r₀, N₀). Combined with Barthel–Schlank–Stapleton–Weinstein (2025), this shows that Pic(Sp(K(n))) is a topologically finitely generated profinite abelian group of the form ℤₚ⊕² ⊕ Tₙ,ₚ for n ≥ 2 (and ℤₚ ⊕ T₁,ₚ for n = 1), where Tₙ,ₚ is finite. The same method gives finiteness of the exotic relative Brauer group and all higher exotic Picard–Brauer groups, profinite finite generation of every homotopy group of the K(n)-local Picard spectrum, and an explicit uncountable subgroup of finite-type invertible spectra.

## Files

- `paper/hopkins_exotic_picard_v3.pdf` — Frozen `v3` manuscript PDF (20 pages).
- `paper/hopkins_exotic_picard_v3.tex` — Public LaTeX source for `v3` (with `paper/figs/`).
- Tagged Lean 4 companion: [`tree/v2.01/lean`](https://github.com/david44hello/paper_hopkins-exotic-picard-conjecture/tree/v2.01/lean) (Apache License 2.0).
- Earlier release: tag [`v1.02`](https://github.com/david44hello/paper_hopkins-exotic-picard-conjecture/tree/v1.02).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hopkins-exotic-picard-conjecture/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). The one checked statement (six coupled pure-Mathlib general algebraic engines proved under their explicit algebraic hypotheses: central cochain homotopy and cocycle annihilation from equation 3.5 and Appendix A.1, optimal p-adic central-annihilator exponents from equation 1.2, Mittag–Leffler vanishing and compact Hausdorff p-adic Nakayama from Sections 3.1 and 3.3, the abstract additive unit-group decomposition of finite commutative p-adic algebras for Lemma 6.1 and Appendix A.2, abstract additive abelian-extension and torsion splittings for finite-kernel extensions and the snake-lemma kernel isomorphism for Proposition 4.2 part 1 and Sections 4.1 and 6.1, and filtered finite abelian p-group length, exponent, and large-prime vanishing bounds given finite annihilated graded pieces and a vanishing tail for Section 5.3 and Theorem 1.2) is proved unconditionally using only Lean's three standard axioms. The topological continuity assertions of Lemma 6.1 and Section 6.1, the chromatic instantiations of the engine hypotheses including finiteness of the exotic kernel, vanishing of the filtration tail, and graded-piece bounds in Theorems 1.1, 1.4, and 5.2, the cited chromatic homotopy-theory inputs, and the unconditional topological statements of Theorems 1.1–1.5 are not formalized as stated.

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:57:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
