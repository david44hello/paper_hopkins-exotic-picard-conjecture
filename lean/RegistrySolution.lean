-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.Center
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Separation.Hausdorff

import HopkinsExoticPicard

/-! # Central Cochain Homotopy, Optimal `p`-Adic Central Annihilators, Compact `ℤ_p`-Nakayama, Finite `ℤ_p`-Algebra Unit Groups, Profinite Splitting, and Filtered `p`-Group Bounds for Hopkins's Exotic Picard Conjecture

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for the six
unconditional pure-Mathlib mathematical pillars backing Theorems 1.1--1.5,
Proposition 4.2(1), and Lemma 6.1 (Sections 1.2, 3.1--3.3, 4.1, 5.3, 6.1--6.2,
and Appendices A.1--A.2; Eqs. (1.1), (1.2), (3.5), (A.1)) of *Hopkins's
(1994) Exotic Picard Conjecture Is True at All Primes and Heights*.

With zero custom definitions, zero custom interface structures, and zero custom
axioms, it establishes six coupled pure-Mathlib theorems:

1. **Central cochain homotopy and cohomology annihilation (Appendix A.1,
   Section 3.2, Eq. (3.5)):**
   - Explicit inhomogeneous central contracting homotopy `h^a` satisfying
     `d^{a-1}(h^{a-1} f) + h^a(d^a f) = z • f - f` for every `z ∈ Z(G)`,
     continuity preservation for topological `G, M`, and cocycle annihilation.

2. **Optimal central-annihilator `p`-adic exponents `e_p(t)` (Eq. (1.2),
   Section 3.2):**
   - Exact achievability (`∃ z u : ℤ_[p]ˣ, z^{-t} - 1 = p^{e_p(t)} · u`) and
     optimality (`∀ z : ℤ_[p]ˣ, p^{e_p(t)} ∣ z^{-t} - 1`) for every prime `p`
     and nonzero `t ∈ ℤ`, forcing every `ℤ_p`-module killed by `z^{-t} - 1`
     to be killed by `p^{e_p(t)}`, to vanish if `p > 2` and `(p - 1) ∤ t`, and
     to be a finite abelian `p`-group when finitely generated over `ℤ_p`.

3. **Mittag--Leffler `lim^1 = 0`, finite inverse systems, and compact Hausdorff
   `ℤ_p`-Nakayama (Sections 3.1, 3.3):**
   - Every Mittag--Leffler sequential inverse system of abelian groups has
     surjective Milnor shift (`lim^1 = 0`), every inverse system of finite
     abelian groups is Mittag--Leffler, and every compact Hausdorff `ℤ_p`-module
     with open submodule basis `U_r ⊇ p^r H` and finite `H / pH` is finitely
     generated over `ℤ_p`.

4. **Unit group structure theorem for finite commutative `ℤ_p`-algebras
   (Lemma 6.1, Section 6.2, Appendix A.2, Eq. (A.1)):**
   - Hensel/Newton `p`-th power inclusion `1 + p q_0 A ⊆ (1 + q_0 A)^p`
     (`q_0 = 4` for `p = 2`, `q_0 = p` for `p > 2`) and full additive
     decomposition `A^× ≃+ ℤ_p^d × T` with `T` finite and
     `d = dim_{ℚ_p}(ℚ_p ⊗_{ℤ_p} A)`.

5. **Profinite abelian extension splitting, torsion classification, and
   Proposition 4.2(1) short-exact-sequence kernel isomorphism (Sections 4.1,
   6.1):**
   - Splitting `P ≃+ ℤ_p^r × T` with `|T| = |ker ε| · |F|`, coprime canonical
     splitting `T ≃+ F × K`, exact `p = 2, n ≥ 3` splitting
     `T ≃+ ZMod (2^n - 1) × T_2` with `|T_2| = 4 |K|`, and the snake-lemma
     kernel isomorphism `ker f_A ≃+ ker f_B` across a short-exact ladder.

6. **Filtered finite abelian `p`-group length and exponent bounds
   `L_{n,p}(k)`, `M_{n,p}(k)` and large-prime vanishing (Section 5.3,
   Theorem 1.2(1),(2),(4)):**
   - Finiteness, nontrivial graded-piece count `≤ L_{n,p}(k)`, and exponent
     dividing `M_{n,p}(k)` for filtered abelian groups, together with
     large-prime vanishing `L = 0, M = 1` whenever `p > n + 1` and
     `2p - 2 > n^2 - k`.

Published external chromatic homotopy theory inputs (mod-`p` stabilizer
cohomology finiteness, pro-étale Picard descent spectral sequences,
Mathew--Stojanoska truncation equivalences, uniform horizontal vanishing lines,
algebraic Picard computations, and Gross--Hopkins duality) remain outside this
pure-Mathlib comparison.
-/

@[expose] public section

namespace HopkinsExoticPicardTarget

open scoped BigOperators

private lemma transLE_eq_natRec (S : HopkinsExoticPicard.InverseSystem) (n d : ℕ) :
    S.transLE (Nat.le_add_right n d) =
      Nat.rec (AddMonoidHom.id (S.A n)) (fun k ih => ih.comp (S.trans (n + k))) d := by
  induction d with
  | zero =>
    unfold HopkinsExoticPicard.InverseSystem.transLE
    simp
  | succ k ih =>
    unfold HopkinsExoticPicard.InverseSystem.transLE
    have hne : n ≠ n + (k + 1) := by omega
    simp only [hne, ↓reduceDIte]
    exact congrArg (fun f => f.comp (S.trans (n + k))) ih

/-- Unified zero-custom-definition theorem establishing all six unconditional
pure-Mathlib mathematical pillars of *Hopkins's (1994) Exotic Picard Conjecture
Is True at All Primes and Heights*. -/
theorem hopkins_exotic_picard_core_engines :
    -- Pure-Mathlib local shorthands (zero custom declarations in environment)
    let isFiniteAbelianPGroup : ℕ → (H : Type) → [AddCommGroup H] → Prop :=
      fun p H [_] => Finite H ∧ IsPGroup p (Multiplicative H)
    let cumulativeDrift : ℕ → ℕ :=
      fun r => if r ≤ 1 then 0 else r * (r - 1) / 2
    let filtrationCutoff : ℕ → ℕ → ℕ → ℕ :=
      fun N₀ k r₀ => max N₀ (k + 3 * cumulativeDrift (r₀ - 1) + 1)
    let centralAnnihilatorExp : ℕ → ℤ → ℕ := fun p t =>
      if p = 2 then
        if (2 : ℤ) ∣ t then 2 + padicValInt 2 t else 1
      else
        if ((p - 1 : ℕ) : ℤ) ∣ t then 1 + padicValInt p t else 0
    let filtrationLengthBound : ℕ → ℕ → ℕ → ℕ := fun p S₀ k =>
      if p = 2 then (S₀ - k - 1) / 2 else (S₀ - k - 1) / (2 * (p - 1))
    let exponentBound : ℕ → ℕ → ℕ → ℕ := fun p S₀ k =>
      ∏ t ∈ (Finset.Icc 1 ((S₀ - k - 1) / 2)).filter (fun t => p = 2 ∨ (p - 1) ∣ t),
        p ^ centralAnnihilatorExp p (t : ℤ)
    let mulFace : {G : Type} → [Mul G] → {a : ℕ} → Fin a → (Fin (a + 1) → G) → (Fin a → G) :=
      fun {G} [_] {a} j g i =>
        if i.val < j.val then g i.castSucc
        else if i.val = j.val then g j.castSucc * g j.succ
        else g i.succ
    let inhomCoboundary : {G M : Type} → [Group G] → [AddCommGroup M] → [DistribMulAction G M] →
        (a : ℕ) → ((Fin a → G) → M) → ((Fin (a + 1) → G) → M) :=
      fun {G M} [_] [_] [_] a f g =>
        g 0 • f (fun i => g i.succ)
        + ∑ j : Fin a, ((-1 : ℤ) ^ (j.val + 1)) • f (mulFace j g)
        + ((-1 : ℤ) ^ (a + 1)) • f (fun i => g i.castSucc)
    let centralHomotopy : {G M : Type} → [AddCommGroup M] →
        G → (a : ℕ) → ((Fin (a + 1) → G) → M) → ((Fin a → G) → M) :=
      fun {G M} [_] z a f g =>
        ∑ i : Fin (a + 1), ((-1 : ℤ) ^ i.val) • f (i.insertNth z g)
    let cochainAct : {G M : Type} → [SMul G M] → {a : ℕ} →
        G → ((Fin a → G) → M) → ((Fin a → G) → M) :=
      fun {G M} [_] {a} z f g => z • f g
    let transStep : {A : ℕ → Type} → [∀ n, AddCommGroup (A n)] →
        (∀ n, A (n + 1) →+ A n) → (n d : ℕ) → A (n + d) →+ A n :=
      fun {A} [_] tr n d =>
        Nat.rec (AddMonoidHom.id (A n)) (fun k ih => ih.comp (tr (n + k))) d
    -- Pillar 1: Central Cochain Homotopy & Cohomology Annihilation (App. A.1, Sec. 3.2, Eq. (3.5))
    ((∀ {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
        (z : G), z ∈ Subgroup.center G →
        (∀ (f : (Fin 0 → G) → M),
          centralHomotopy z 0 (inhomCoboundary 0 f) = cochainAct z f - f) ∧
        (∀ (a : ℕ) (f : (Fin (a + 1) → G) → M),
          inhomCoboundary a (centralHomotopy z a f) +
            centralHomotopy z (a + 1) (inhomCoboundary (a + 1) f) =
          cochainAct z f - f)) ∧
      (∀ {G M : Type} [TopologicalSpace G] [TopologicalSpace M]
        [AddCommGroup M] [ContinuousAdd M] [ContinuousNeg M]
        (z : G) (a : ℕ) (f : (Fin (a + 1) → G) → M),
        Continuous f → Continuous (centralHomotopy z a f)) ∧
      (∀ {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
        (z : G), z ∈ Subgroup.center G →
        (∀ (f : (Fin 0 → G) → M), inhomCoboundary 0 f = 0 → cochainAct z f - f = 0) ∧
        (∀ (a : ℕ) (f : (Fin (a + 1) → G) → M), inhomCoboundary (a + 1) f = 0 →
          ∃ b : (Fin a → G) → M, inhomCoboundary a b = cochainAct z f - f))) ∧
    -- Pillar 2: Optimal Central-Annihilator p-Adic Exponents e_p(t) (Eq. (1.2), Sec. 3.2)
    (∀ (p : ℕ) [Fact p.Prime] (t : ℤ), t ≠ 0 →
      (∃ (z u : ℤ_[p]ˣ),
        (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
          (p : ℤ_[p]) ^ centralAnnihilatorExp p t * (u : ℤ_[p])) ∧
      (∀ z : ℤ_[p]ˣ,
        (p : ℤ_[p]) ^ centralAnnihilatorExp p t ∣ (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1)) ∧
      (∀ (H : Type) [AddCommGroup H] [Module ℤ_[p] H],
        (∀ (z : ℤ_[p]ˣ) (x : H), (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1) • x = 0) →
        (∀ x : H, (p ^ centralAnnihilatorExp p t : ℕ) • x = 0) ∧
        (p > 2 → ¬ (((p - 1 : ℕ) : ℤ) ∣ t) → Subsingleton H) ∧
        (Module.Finite ℤ_[p] H → isFiniteAbelianPGroup p H))) ∧
    -- Pillar 3: Mittag-Leffler lim^1 = 0, Finite Inverse Systems & Compact Hausdorff Z_p-Nakayama (Secs. 3.1, 3.3)
    ((∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (tr : ∀ n, A (n + 1) →+ A n),
        (∀ n : ℕ, ∃ d : ℕ, ∀ k : ℕ,
          (transStep tr n (d + k)).range = (transStep tr n d).range) →
        Function.Surjective (fun (x : ∀ n, A n) => fun n => x n - tr n (x (n + 1)))) ∧
      (∀ (A : ℕ → Type) [∀ n, AddCommGroup (A n)] (tr : ∀ n, A (n + 1) →+ A n),
        (∀ n, Finite (A n)) →
        ∀ n : ℕ, ∃ d : ℕ, ∀ k : ℕ,
          (transStep tr n (d + k)).range = (transStep tr n d).range) ∧
      (∀ (p : ℕ) [Fact p.Prime] (H : Type) [AddCommGroup H] [Module ℤ_[p] H]
        [TopologicalSpace H] [CompactSpace H] [T2Space H]
        [ContinuousAdd H] [ContinuousSMul ℤ_[p] H]
        (U : ℕ → Submodule ℤ_[p] H),
        (∀ r, IsOpen (U r : Set H)) →
        (∀ W : Set H, IsOpen W → (0 : H) ∈ W → ∃ r, (U r : Set H) ⊆ W) →
        (∀ r (x : H), ((p : ℤ_[p]) ^ r) • x ∈ U r) →
        Finite (H ⧸ (Submodule.span ℤ_[p] {(p : ℤ_[p])} • (⊤ : Submodule ℤ_[p] H))) →
        Module.Finite ℤ_[p] H)) ∧
    -- Pillar 4: Unit Group Structure Theorem for Finite Commutative Z_p-Algebras (Lem. 6.1, App. A.2, Eq. (A.1))
    (∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A],
      (let q₀ : ℕ := if p = 2 then 4 else p
       ∀ y : A, (∃ a : A, y = ((p * q₀ : ℕ) : A) * a) →
         IsUnit (1 + y) ∧ ∃ x : A, (∃ b : A, x = (q₀ : A) * b) ∧ (1 + x) ^ p = 1 + y) ∧
      ∃ (T : Type) (_ : AddCommGroup T), Finite T ∧
        Nonempty (Additive Aˣ ≃+
          (Fin (Module.finrank ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] A)) → ℤ_[p]) × T)) ∧
    -- Pillar 5: Profinite Abelian Extension Splitting, Torsion Classification & Prop. 4.2(1) Snake Kernel Iso (Secs. 4.1, 6.1)
    ((∀ (p : ℕ) [Fact p.Prime] (r : ℕ)
        (P I F P_p P_np : Type) [AddCommGroup P] [AddCommGroup I] [AddCommGroup F]
        [AddCommGroup P_p] [Module ℤ_[p] P_p] [AddCommGroup P_np]
        (ε : P →+ I) (hI : I ≃+ (Fin r → ℤ_[p]) × F)
        (hSylow : P ≃+ P_p × P_np)
        (π : P_p →ₗ[ℤ_[p]] (Fin r → ℤ_[p])),
        Function.Surjective ε →
        Function.Surjective π →
        (∀ x : P, (hI (ε x)).1 = π (hSylow x).1) →
        Finite ε.ker →
        Finite F →
        let T : AddSubgroup P :=
          (AddMonoidHom.comp (AddMonoidHom.fst (Fin r → ℤ_[p]) F) hI.toAddMonoidHom).ker.comap ε
        Finite T ∧
        Nat.card T = Nat.card ε.ker * Nat.card F ∧
        Nonempty (P ≃+ (Fin r → ℤ_[p]) × T)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (K T F : Type) [AddCommGroup K] [AddCommGroup T] [AddCommGroup F]
        (i : K →+ T) (q : T →+ F),
        Function.Injective i → Function.Surjective q → (∀ t, q t = 0 ↔ ∃ k, i k = t) →
        isFiniteAbelianPGroup p K → Finite F → Nat.Coprime (Nat.card F) p →
        Nonempty (T ≃+ F × K)) ∧
      (∀ (K T : Type) [AddCommGroup K] [AddCommGroup T] (n : ℕ), 3 ≤ n →
        ∀ (i : K →+ T) (q : T →+ ZMod (2 ^ n - 1) × (ZMod 2 × ZMod 2)),
        Function.Injective i → Function.Surjective q → (∀ t, q t = 0 ↔ ∃ k, i k = t) →
        isFiniteAbelianPGroup 2 K →
        ∃ (T2 : Type) (_ : AddCommGroup T2),
          isFiniteAbelianPGroup 2 T2 ∧
          Nat.card T2 = 4 * Nat.card K ∧
          Nonempty (T ≃+ ZMod (2 ^ n - 1) × T2)) ∧
      (∀ (A B C A' B' C' : Type)
        [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
        [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
        (i : A →+ B) (q : B →+ C) (i' : A' →+ B') (q' : B' →+ C')
        (fA : A →+ A') (fB : B →+ B') (fC : C ≃+ C'),
        Function.Injective i → Function.Injective i' →
        (∀ b, q b = 0 ↔ ∃ a, i a = b) →
        (∀ b', q' b' = 0 ↔ ∃ a', i' a' = b') →
        (∀ a, fB (i a) = i' (fA a)) →
        (∀ b, fC (q b) = q' (fB b)) →
        Nonempty (fA.ker ≃+ fB.ker))) ∧
    -- Pillar 6: Filtered p-Group Bounds & Large-Prime Vanishing (Sec. 5.3, Thm. 1.2(1),(2),(4))
    ((∀ (p : ℕ) [Fact p.Prime] (k S₀ : ℕ) (K : Type) [AddCommGroup K]
        (F : ℕ → AddSubgroup K),
        (∀ s, F (s + 1) ≤ F s) →
        1 ≤ k → F (k + 1) = ⊤ → F S₀ = ⊥ →
        (∀ s : ℕ, k + 1 ≤ s → s < S₀ → Odd (s - k) →
          Subsingleton (F s ⧸ (F (s + 1)).comap (F s).subtype)) →
        (∀ s t : ℕ, k + 1 ≤ s → s < S₀ → s - k = 2 * t →
          let gr := F s ⧸ (F (s + 1)).comap (F s).subtype
          isFiniteAbelianPGroup p gr ∧
          (∀ x : gr, (p ^ centralAnnihilatorExp p (t : ℤ) : ℕ) • x = 0) ∧
          (p > 2 → ¬ ((p - 1) ∣ t) → Subsingleton gr)) →
        isFiniteAbelianPGroup p K ∧
        (Nat.card { s : ℕ // k + 1 ≤ s ∧ s < S₀ ∧ Nontrivial (F s ⧸ (F (s + 1)).comap (F s).subtype) } ≤
          filtrationLengthBound p S₀ k) ∧
        (∀ x : K, exponentBound p S₀ k • x = 0)) ∧
      (∀ (p n k : ℕ), Nat.Prime p → 1 ≤ n → 1 ≤ k →
        n + 1 < p → (n : ℤ) ^ 2 - (k : ℤ) < 2 * (p : ℤ) - 2 →
        let S₀ := filtrationCutoff (n ^ 2 + 1) k 2
        filtrationLengthBound p S₀ k = 0 ∧ exponentBound p S₀ k = 1)) := by
  refine ⟨HopkinsExoticPicard.central_cochain_homotopy_and_annihilation,
    HopkinsExoticPicard.padic_central_annihilator_exponent_optimal,
    ⟨?_, ?_, HopkinsExoticPicard.compact_nakayama_and_mittag_leffler.2.2⟩,
    HopkinsExoticPicard.unit_group_finite_zp_algebra,
    ⟨HopkinsExoticPicard.profinite_abelian_extension_splitting.1,
      HopkinsExoticPicard.profinite_abelian_extension_splitting.2.1,
      HopkinsExoticPicard.profinite_abelian_extension_splitting.2.2.1,
      ?_⟩,
    ⟨?_, HopkinsExoticPicard.filtered_pgroup_bounds_and_large_prime_vanishing.2.1⟩⟩
  · intro A _ tr hML
    let S : HopkinsExoticPicard.InverseSystem := ⟨A, tr⟩
    have hS : S.IsMittagLeffler := by
      intro n
      obtain ⟨d, hd⟩ := hML n
      refine ⟨n + d, Nat.le_add_right n d, ?_⟩
      intro k hk
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
      have hkm : k = n + (d + m) := by omega
      subst hkm
      have h1 : S.transLE (le_trans (Nat.le_add_right n d) hk) =
          Nat.rec (AddMonoidHom.id (S.A n)) (fun j ih => ih.comp (S.trans (n + j))) (d + m) :=
        transLE_eq_natRec S n (d + m)
      have h2 : S.transLE (Nat.le_add_right n d) =
          Nat.rec (AddMonoidHom.id (S.A n)) (fun j ih => ih.comp (S.trans (n + j))) d :=
        transLE_eq_natRec S n d
      rw [h1, h2]
      exact hd m
    exact HopkinsExoticPicard.compact_nakayama_and_mittag_leffler.1 S hS
  · intro A _ tr hFin
    let S : HopkinsExoticPicard.InverseSystem := ⟨A, tr⟩
    have hS : S.IsMittagLeffler :=
      HopkinsExoticPicard.compact_nakayama_and_mittag_leffler.2.1 S hFin
    intro n
    obtain ⟨N, hN, hstab⟩ := hS n
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine ⟨d, ?_⟩
    intro k
    have hk : n + d ≤ n + (d + k) := by omega
    have hEq := hstab (n + (d + k)) hk
    have h1 : S.transLE (le_trans hN hk) =
        Nat.rec (AddMonoidHom.id (S.A n)) (fun j ih => ih.comp (S.trans (n + j))) (d + k) :=
      transLE_eq_natRec S n (d + k)
    have h2 : S.transLE hN =
        Nat.rec (AddMonoidHom.id (S.A n)) (fun j ih => ih.comp (S.trans (n + j))) d :=
      transLE_eq_natRec S n d
    dsimp only
    rw [← h1, ← h2]
    exact hEq
  · intro A B C A' B' C' _ _ _ _ _ _ i q i' q' fA fB fC hi hi' hexTop hexBot hcommL hcommR
    have hpre : ∀ b : fB.ker, ∃ a : A, i a = b.1 := fun ⟨b, hb⟩ => by
      apply (hexTop b).mp
      apply fC.injective
      rw [map_zero, hcommR, hb, map_zero]
    let invFun : fB.ker → fA.ker := fun b =>
      ⟨Classical.choose (hpre b), by
        change fA (Classical.choose (hpre b)) = 0
        apply hi'
        rw [map_zero, ← hcommL, Classical.choose_spec (hpre b)]
        exact b.2⟩
    refine ⟨{
      toFun := fun a => ⟨i a.1, by
        change fB (i a.1) = 0
        rw [hcommL, a.2, map_zero]⟩
      invFun := invFun
      left_inv := fun a => by
        ext
        apply hi
        exact Classical.choose_spec (hpre ⟨i a.1, by change fB (i a.1) = 0; rw [hcommL, a.2, map_zero]⟩)
      right_inv := fun b => by
        ext
        exact Classical.choose_spec (hpre b)
      map_add' := fun a₁ a₂ => by
        ext
        exact map_add i a₁.1 a₂.1
    }⟩
  · intro p _ k S₀ K _ F hanti hk htop hbot hodd heven
    exact HopkinsExoticPicard.filtered_pgroup_bounds_and_large_prime_vanishing.1
      p k S₀ K ⟨F, hanti⟩ hk htop hbot hodd heven

end HopkinsExoticPicardTarget
