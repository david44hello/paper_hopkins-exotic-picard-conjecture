/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import HopkinsExoticPicard.Core

/-!
# Compact Nakayama and Mittag--Leffler `lim^1 = 0`

Unconditional pure-Mathlib proofs of `compact_nakayama_and_mittag_leffler` (§3.1 & §3.3):
1. Every Mittag--Leffler inverse system of abelian groups has `lim^1 = 0`;
2. Every inverse system of finite abelian groups is Mittag--Leffler;
3. Compact Nakayama lemma for compact Hausdorff topological `ℤ_p`-modules with finite `H / pH`;
-/

@[expose] public section

namespace HopkinsExoticPicard

/-! ## Helper Lemmas for `InverseSystem.transLE` -/

lemma InverseSystem.transLE_refl (S : InverseSystem) (n : ℕ) :
    S.transLE (le_refl n) = AddMonoidHom.id (S.A n) := by
  unfold InverseSystem.transLE
  simp

lemma InverseSystem.transLE_succ (S : InverseSystem) {m k : ℕ} (h : m ≤ k) :
    S.transLE (Nat.le_succ_of_le h) = (S.transLE h).comp (S.trans k) := by
  conv_lhs => unfold InverseSystem.transLE
  have hne : m ≠ k + 1 := by omega
  simp [hne]

lemma InverseSystem.transLE_comp (S : InverseSystem) {l m n : ℕ} (h1 : l ≤ m) (h2 : m ≤ n) :
    (S.transLE h1).comp (S.transLE h2) = S.transLE (le_trans h1 h2) := by
  induction h2 with
  | refl =>
    rw [S.transLE_refl, AddMonoidHom.comp_id]
  | @step k hmk ih =>
    rw [S.transLE_succ hmk, ← AddMonoidHom.comp_assoc, ih, S.transLE_succ (le_trans h1 hmk)]

lemma InverseSystem.transLE_step (S : InverseSystem) (n : ℕ) :
    S.transLE (Nat.le_succ n) = S.trans n := by
  rw [S.transLE_succ (le_refl n), S.transLE_refl, AddMonoidHom.id_comp]

/-! ## Part 1: Mittag--Leffler Implies `lim^1 = 0` -/

private lemma limOneVanishes_of_surjective (S : InverseSystem)
    (hSurj : ∀ n, Function.Surjective (S.trans n)) : S.LimOneVanishes := by
  intro y
  -- Build `x : ∀ n, S.A n` recursively by lifting `x n - y n` through `S.trans n`.
  let x : ∀ n, S.A n := Nat.rec (0 : S.A 0) fun n xn => Classical.choose (hSurj n (xn - y n))
  refine ⟨x, ?_⟩
  ext n
  change x n - S.trans n (x (n + 1)) = y n
  have hspec : S.trans n (x (n + 1)) = x n - y n :=
    Classical.choose_spec (hSurj n (x n - y n))
  rw [hspec]
  abel

private lemma limOneVanishes_of_eventually_zero (S : InverseSystem)
    (hZero : ∀ n, ∃ M, ∃ hM : n ≤ M, S.transLE hM = 0) : S.LimOneVanishes := by
  choose M hM hZeroM using hZero
  have hZeroGe : ∀ n k (hk : M n ≤ k), S.transLE (le_trans (hM n) hk) = 0 := by
    intro n k hk
    rw [← S.transLE_comp (hM n) hk, hZeroM n, AddMonoidHom.zero_comp]
  intro y
  -- Define `x n = ∑_{j ∈ range (M n - n)} transLE (n ≤ n + j) (y (n + j))`.
  let x : ∀ n, S.A n := fun n =>
    ∑ j ∈ Finset.range (M n - n), S.transLE (Nat.le_add_right n j) (y (n + j))
  refine ⟨x, ?_⟩
  ext n
  change x n - S.trans n (x (n + 1)) = y n
  -- Pad both sums up to `K = max (M n) (M (n + 1))`.
  let K := max (M n) (M (n + 1))
  have hMn : n ≤ M n := hM n
  have hMn1 : n + 1 ≤ M (n + 1) := hM (n + 1)
  have hK1 : M n ≤ K := le_max_left _ _
  have hK2 : M (n + 1) ≤ K := le_max_right _ _
  have hx_pad : x n = ∑ j ∈ Finset.range (K - n), S.transLE (Nat.le_add_right n j) (y (n + j)) := by
    change ∑ j ∈ Finset.range (M n - n), S.transLE (Nat.le_add_right n j) (y (n + j)) =
      ∑ j ∈ Finset.range (K - n), S.transLE (Nat.le_add_right n j) (y (n + j))
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hK1 n)) fun j hj hnot => ?_
    rw [Finset.mem_range] at hj hnot
    have hge : M n ≤ n + j := by omega
    have h0 := hZeroGe n (n + j) hge
    exact congrArg (fun f => f (y (n + j))) h0
  have hx1_pad : S.trans n (x (n + 1)) =
      ∑ j ∈ Finset.range (K - (n + 1)),
        S.transLE (Nat.le_add_right n (j + 1)) (y (n + (j + 1))) := by
    have hpad1 : x (n + 1) =
        ∑ j ∈ Finset.range (K - (n + 1)),
          S.transLE (Nat.le_add_right (n + 1) j) (y (n + 1 + j)) := by
      change ∑ j ∈ Finset.range (M (n + 1) - (n + 1)),
          S.transLE (Nat.le_add_right (n + 1) j) (y (n + 1 + j)) =
        ∑ j ∈ Finset.range (K - (n + 1)),
          S.transLE (Nat.le_add_right (n + 1) j) (y (n + 1 + j))
      refine Finset.sum_subset (Finset.range_mono (Nat.sub_le_sub_right hK2 (n + 1))) fun j hj hnot => ?_
      rw [Finset.mem_range] at hj hnot
      have hge : M (n + 1) ≤ (n + 1) + j := by omega
      have h0 := hZeroGe (n + 1) ((n + 1) + j) hge
      exact congrArg (fun f => f (y ((n + 1) + j))) h0
    rw [hpad1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomp : (S.trans n).comp (S.transLE (Nat.le_add_right (n + 1) j)) =
        S.transLE (by omega : n ≤ (n + 1) + j) := by
      rw [← S.transLE_step n, S.transLE_comp]
    have h1 := congrArg (fun f => f (y (n + 1 + j))) hcomp
    have heq : n + 1 + j = n + (j + 1) := by omega
    have h2 : S.transLE (by omega : n ≤ (n + 1) + j) (y (n + 1 + j)) =
        S.transLE (Nat.le_add_right n (j + 1)) (y (n + (j + 1))) := by
      generalize_proofs hp1 hp2
      have hArg : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (hp1 : n ≤ k₁) (hp2 : n ≤ k₂),
          S.transLE hp1 (y k₁) = S.transLE hp2 (y k₂) := by
        rintro _ _ rfl _ _; rfl
      exact hArg _ _ heq hp1 hp2
    exact h1.trans h2
  have hKgt : n < K := by omega
  rw [hx_pad, hx1_pad]
  have hRange : K - n = (K - (n + 1)) + 1 := by omega
  rw [hRange, Finset.sum_range_succ']
  simp only [S.transLE_refl]
  change (∑ k ∈ Finset.range (K - (n + 1)), S.transLE (Nat.le_add_right n (k + 1)) (y (n + (k + 1))) + y n) -
    ∑ j ∈ Finset.range (K - (n + 1)), S.transLE (Nat.le_add_right n (j + 1)) (y (n + (j + 1))) = y n
  abel

lemma limOneVanishes_of_isMittagLeffler (S : InverseSystem) (hML : S.IsMittagLeffler) :
    S.LimOneVanishes := by
  choose N hN hStab using hML
  -- Stabilized image subgroup `B n ≤ S.A n`
  let B : ∀ n, AddSubgroup (S.A n) := fun n => (S.transLE (hN n)).range
  have hB_map : ∀ n (b : B (n + 1)), S.trans n b.1 ∈ B n := by
    intro n b
    rcases b with ⟨x, hx⟩
    change S.trans n x ∈ (S.transLE (hN n)).range
    let K := max (N n) (N (n + 1))
    have hMemK : x ∈ (S.transLE (le_trans (hN (n + 1)) (le_max_right (N n) (N (n + 1))))).range := by
      rw [hStab (n + 1) K (le_max_right _ _)]
      exact hx
    obtain ⟨z, rfl⟩ := hMemK
    have hcomp : S.trans n (S.transLE (le_trans (hN (n + 1)) (le_max_right (N n) (N (n + 1)))) z) =
        S.transLE (le_trans (hN n) (le_max_left (N n) (N (n + 1)))) z := by
      rw [← S.transLE_step n]
      exact congrArg (fun f => f z) (S.transLE_comp (Nat.le_succ n) _)
    rw [hcomp, ← hStab n K (le_max_left _ _)]
    exact ⟨z, rfl⟩
  let SB : InverseSystem :=
    { A := fun n => B n
      trans := fun n =>
        { toFun := fun b => ⟨S.trans n b.1, hB_map n b⟩
          map_zero' := by ext; simp
          map_add' := fun _ _ => by ext; simp } }
  have hSB_surj : ∀ n, Function.Surjective (SB.trans n) := by
    intro n ⟨x, hx⟩
    let K := max (N n) (N (n + 1))
    have hxK : x ∈ (S.transLE (le_trans (hN n) (le_max_left (N n) (N (n + 1))))).range := by
      rw [hStab n K (le_max_left _ _)]
      exact hx
    obtain ⟨z, rfl⟩ := hxK
    have hzB : S.transLE (le_trans (hN (n + 1)) (le_max_right (N n) (N (n + 1)))) z ∈ B (n + 1) := by
      change _ ∈ (S.transLE (hN (n + 1))).range
      rw [← hStab (n + 1) K (le_max_right _ _)]
      exact ⟨z, rfl⟩
    refine ⟨⟨_, hzB⟩, ?_⟩
    ext
    change S.trans n (S.transLE _ z) = S.transLE _ z
    rw [← S.transLE_step n]
    exact congrArg (fun f => f z) (S.transLE_comp (Nat.le_succ n) _)
  -- Quotient inverse system `Q n = S.A n ⧸ B n`
  let SQ : InverseSystem :=
    { A := fun n => S.A n ⧸ B n
      trans := fun n =>
        QuotientAddGroup.lift (B (n + 1)) ((QuotientAddGroup.mk' (B n)).comp (S.trans n))
          (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr (hB_map n ⟨x, hx⟩)) }
  have hSQ_transLE : ∀ {m k : ℕ} (h : m ≤ k) (x : S.A k),
      SQ.transLE h (QuotientAddGroup.mk x) = QuotientAddGroup.mk (S.transLE h x) := by
    intro m k h
    induction h with
    | refl =>
      intro x
      simp [InverseSystem.transLE_refl]
    | @step k hmk ih =>
      intro x
      rw [SQ.transLE_succ hmk, S.transLE_succ hmk]
      exact ih (S.trans k x)
  have hSQ_zero : ∀ n, ∃ M, ∃ hM : n ≤ M, SQ.transLE hM = 0 := by
    intro n
    refine ⟨N n, hN n, ?_⟩
    refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun x => ?_
    rw [hSQ_transLE (hN n) x, AddMonoidHom.zero_apply]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
  intro y
  -- Step 1: Solve in quotient `SQ`
  obtain ⟨q, hq⟩ := limOneVanishes_of_eventually_zero SQ hSQ_zero (fun n => QuotientAddGroup.mk (y n))
  have hLift : ∀ n, ∃ z : S.A n, QuotientAddGroup.mk z = q n := fun n =>
    QuotientAddGroup.mk'_surjective (B n) (q n)
  choose z hz using hLift
  have hRem : ∀ n, y n - (z n - S.trans n (z (n + 1))) ∈ B n := by
    intro n
    rw [← QuotientAddGroup.eq_zero_iff]
    have hqn := congrFun hq n
    change q n - SQ.trans n (q (n + 1)) = QuotientAddGroup.mk (y n) at hqn
    rw [← hz n, ← hz (n + 1)] at hqn
    change QuotientAddGroup.mk (z n) - QuotientAddGroup.mk (S.trans n (z (n + 1))) =
      QuotientAddGroup.mk (y n) at hqn
    rw [← QuotientAddGroup.mk_sub] at hqn
    rw [QuotientAddGroup.mk_sub, hqn, sub_self]
  -- Step 2: Solve remainder in surjective subsystem `SB`
  obtain ⟨w, hw⟩ := limOneVanishes_of_surjective SB hSB_surj (fun n => ⟨_, hRem n⟩)
  refine ⟨fun n => z n + (w n).1, ?_⟩
  ext n
  change (z n + (w n).1) - S.trans n (z (n + 1) + (w (n + 1)).1) = y n
  have hwn : (w n).1 - S.trans n (w (n + 1)).1 = y n - (z n - S.trans n (z (n + 1))) :=
    congrArg Subtype.val (congrFun hw n)
  rw [map_add]
  calc (z n + (w n).1) - (S.trans n (z (n + 1)) + S.trans n (w (n + 1)).1)
      = (z n - S.trans n (z (n + 1))) + ((w n).1 - S.trans n (w (n + 1)).1) := by abel
    _ = (z n - S.trans n (z (n + 1))) + (y n - (z n - S.trans n (z (n + 1)))) := by rw [hwn]
    _ = y n := by abel

/-! ## Part 2: Finite Inverse Systems Are Mittag--Leffler -/

lemma isMittagLeffler_of_finite (S : InverseSystem) (hFin : ∀ n, Finite (S.A n)) :
    S.IsMittagLeffler := by
  intro n
  have : Finite (S.A n) := hFin n
  -- The sequence of subgroup cardinalities `k ↦ Nat.card (transLE (n ≤ n + k)).range` attains a min.
  let c : ℕ → ℕ := fun k => Nat.card (S.transLE (Nat.le_add_right n k)).range
  have hAnti : ∀ k₁ k₂, k₁ ≤ k₂ →
      (S.transLE (Nat.le_add_right n k₂)).range ≤ (S.transLE (Nat.le_add_right n k₁)).range := by
    intro k₁ k₂ hle x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨S.transLE (by omega : n + k₁ ≤ n + k₂) y, ?_⟩
    exact congrArg (fun f => f y) (S.transLE_comp (Nat.le_add_right n k₁) (by omega))
  obtain ⟨mMin, ⟨k0, hk0Eq⟩, hMin⟩ :=
    WellFounded.has_min Nat.lt_wfRel.wf (Set.range c) ⟨c 0, 0, rfl⟩
  have hk0 : ∀ j : ℕ, c k0 ≤ c j := fun j =>
    le_of_not_gt fun hlt => hMin (c j) ⟨j, rfl⟩ (hk0Eq ▸ hlt)
  refine ⟨n + k0, Nat.le_add_right n k0, fun k hk => ?_⟩
  have hSub : (S.transLE (le_trans (Nat.le_add_right n k0) hk)).range ≤
      (S.transLE (Nat.le_add_right n k0)).range := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨S.transLE hk y, ?_⟩
    exact congrArg (fun f => f y) (S.transLE_comp (Nat.le_add_right n k0) hk)
  have hCardLe : Nat.card (S.transLE (Nat.le_add_right n k0)).range ≤
      Nat.card (S.transLE (le_trans (Nat.le_add_right n k0) hk)).range := by
    have hmin : c k0 ≤ c (k - n) := hk0 (k - n)
    have hEq : n + (k - n) = k := by omega
    have hRangeEq : (S.transLE (Nat.le_add_right n (k - n))).range =
        (S.transLE (le_trans (Nat.le_add_right n k0) hk)).range := by
      have hArg : ∀ (a b : ℕ) (hab : a = b) (ha : n ≤ a) (hb : n ≤ b),
          (S.transLE ha).range = (S.transLE hb).range := by
        rintro _ _ rfl _ _; rfl
      exact hArg _ _ hEq _ _
    simpa only [c, hRangeEq] using hmin
  let _ : Fintype (S.A n) := Fintype.ofFinite (S.A n)
  classical
  have hFinEq :
      ((S.transLE (le_trans (Nat.le_add_right n k0) hk)).range : Set (S.A n)).toFinset =
      ((S.transLE (Nat.le_add_right n k0)).range : Set (S.A n)).toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [Set.mem_toFinset] at hx ⊢; exact hSub hx
    · simp only [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact hCardLe
  ext x
  have hmem := Finset.ext_iff.mp hFinEq x
  simpa only [Set.mem_toFinset, SetLike.mem_coe] using hmem

/-! ## Part 3: Compact Nakayama Lemma over `ℤ_p` (§3.1) -/

lemma compact_nakayama_fg (p : ℕ) [Fact p.Prime] (H : Type) [AddCommGroup H] [Module ℤ_[p] H]
    [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [ContinuousAdd H] [ContinuousSMul ℤ_[p] H]
    (U : ℕ → Submodule ℤ_[p] H)
    (_hU_open : ∀ r, IsOpen (U r : Set H))
    (hU_basis : ∀ W : Set H, IsOpen W → (0 : H) ∈ W → ∃ r, (U r : Set H) ⊆ W)
    (hU_pow : ∀ r (x : H), ((p : ℤ_[p]) ^ r) • x ∈ U r)
    (hModP : Finite (H ⧸ (Submodule.span ℤ_[p] {(p : ℤ_[p])} • (⊤ : Submodule ℤ_[p] H)))) :
    Module.Finite ℤ_[p] H := by
  let P : Submodule ℤ_[p] H := Submodule.span ℤ_[p] {(p : ℤ_[p])} • ⊤
  have hP_mem : ∀ x : H, (p : ℤ_[p]) • x ∈ P := fun x =>
    Submodule.smul_mem_smul (Submodule.subset_span (Set.mem_singleton _)) Submodule.mem_top
  have hP_elim : ∀ y ∈ P, ∃ z : H, y = (p : ℤ_[p]) • z := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr x _
      rw [Submodule.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      exact ⟨c • x, by rw [smul_eq_mul, mul_comm, mul_smul]⟩
    · intro x₁ x₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
      exact ⟨z₁ + z₂, by rw [hz₁, hz₂, smul_add]⟩
  let _ : Fintype (H ⧸ P) := Fintype.ofFinite (H ⧸ P)
  -- Pick a finite set of lifts covering every coset of `H / pH`.
  let d := Fintype.card (H ⧸ P)
  let e : Fin d ≃ (H ⧸ P) := (Fintype.equivFin (H ⧸ P)).symm
  let lift : Fin d → H := fun i => Quotient.out (e i)
  let Φ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] H :=
    { toFun := fun c => ∑ i : Fin d, c i • lift i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
  let M : Submodule ℤ_[p] H := LinearMap.range Φ
  have hCont : Continuous (Φ : (Fin d → ℤ_[p]) → H) := by
    change Continuous (fun c : Fin d → ℤ_[p] => ∑ i : Fin d, c i • lift i)
    refine continuous_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => ?_
    exact (continuous_apply i).smul continuous_const
  have hClosed : IsClosed (M : Set H) := by
    have hComp : IsCompact (Set.range (Φ : (Fin d → ℤ_[p]) → H)) := by
      rw [← Set.image_univ]
      exact isCompact_univ.image hCont
    have hEq : (M : Set H) = Set.range (Φ : (Fin d → ℤ_[p]) → H) := rfl
    rw [hEq]
    exact hComp.isClosed
  have hMod1 : ∀ x : H, ∃ m ∈ M, ∃ y : H, x = m + (p : ℤ_[p]) • y := by
    intro x
    let i : Fin d := e.symm (Submodule.Quotient.mk x)
    have hq : Submodule.Quotient.mk (p := P) (lift i) = Submodule.Quotient.mk x := by
      simp [lift, i]
    have hdiff : x - lift i ∈ P := (Submodule.Quotient.eq P).mp hq.symm
    obtain ⟨y, hy⟩ := hP_elim _ hdiff
    have hm : lift i ∈ M := ⟨Pi.single i 1, by simp [Φ, Pi.single_apply]⟩
    refine ⟨lift i, hm, y, ?_⟩
    calc x = lift i + (x - lift i) := by abel
      _ = lift i + (p : ℤ_[p]) • y := by rw [hy]
  have hModPow : ∀ r : ℕ, ∀ x : H, ∃ m ∈ M, ∃ y : H, x = m + ((p : ℤ_[p]) ^ r) • y := by
    intro r
    induction r with
    | zero =>
      intro x
      exact ⟨0, M.zero_mem, x, by simp⟩
    | succ r ih =>
      intro x
      obtain ⟨m₁, hm₁, y₁, hy₁⟩ := ih x
      obtain ⟨m₂, hm₂, y₂, hy₂⟩ := hMod1 y₁
      refine ⟨m₁ + ((p : ℤ_[p]) ^ r) • m₂, M.add_mem hm₁ (M.smul_mem _ hm₂), y₂, ?_⟩
      rw [hy₁, hy₂, smul_add, pow_succ, mul_smul]
      abel
  have hDense : Dense (M : Set H) := by
    intro x
    rw [mem_closure_iff]
    intro W hW hxW
    -- `W - x` is an open neighborhood of `0`, so contains `U r` for some `r`.
    let W0 : Set H := (fun z => x + z) ⁻¹' W
    have hW0_open : IsOpen W0 := hW.preimage (continuous_const.add continuous_id)
    have h0W0 : (0 : H) ∈ W0 := by simpa [W0] using hxW
    obtain ⟨r, hr⟩ := hU_basis W0 hW0_open h0W0
    obtain ⟨m, hm, y, hy⟩ := hModPow r x
    have hmy : -(((p : ℤ_[p]) ^ r) • y) ∈ U r := (U r).neg_mem (hU_pow r y)
    have hmW : m ∈ W := by
      have hsub : m = x + -(((p : ℤ_[p]) ^ r) • y) := by
        rw [hy]; abel
      rw [hsub]
      exact hr hmy
    exact ⟨m, hmW, hm⟩
  have hEqUniv : (M : Set H) = Set.univ := by
    rw [← hClosed.closure_eq, hDense.closure_eq]
  have hSurj : Function.Surjective Φ := by
    intro x
    have : x ∈ (M : Set H) := by rw [hEqUniv]; trivial
    exact this
  exact Module.Finite.of_surjective Φ hSurj


/-- Sections 3.1 & 3.3 (Mittag--Leffler `lim^1 = 0`, finite inverse systems, and Compact Nakayama). -/
theorem compact_nakayama_and_mittag_leffler :
    (∀ S : InverseSystem, S.IsMittagLeffler → S.LimOneVanishes) ∧
    (∀ S : InverseSystem, (∀ n, Finite (S.A n)) → S.IsMittagLeffler) ∧
    (∀ (p : ℕ) [Fact p.Prime] (H : Type) [AddCommGroup H] [Module ℤ_[p] H]
      [TopologicalSpace H] [CompactSpace H] [T2Space H]
      [ContinuousAdd H] [ContinuousSMul ℤ_[p] H]
      (U : ℕ → Submodule ℤ_[p] H),
      (∀ r, IsOpen (U r : Set H)) →
      (∀ W : Set H, IsOpen W → (0 : H) ∈ W → ∃ r, (U r : Set H) ⊆ W) →
      (∀ r (x : H), ((p : ℤ_[p]) ^ r) • x ∈ U r) →
      Finite (H ⧸ (Submodule.span ℤ_[p] {(p : ℤ_[p])} • (⊤ : Submodule ℤ_[p] H))) →
      Module.Finite ℤ_[p] H) :=
  ⟨limOneVanishes_of_isMittagLeffler, isMittagLeffler_of_finite, compact_nakayama_fg⟩

end HopkinsExoticPicard
