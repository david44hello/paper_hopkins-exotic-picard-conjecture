/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import HopkinsExoticPicard.Core

/-!
# Central Cochain Homotopy and Optimal `p`-Adic Annihilator Exponents

Unconditional pure-Mathlib proofs of:
1. `central_cochain_homotopy_and_annihilation` (Appendix A.1, Eq. (3.5)):
   explicit central contracting homotopy `h^a` on inhomogeneous group cochains,
   continuity preservation, and `(z - 1)` cohomology annihilation;
2. `padic_central_annihilator_exponent_optimal` (Eq. (1.2), §3.2):
   exact achievability and optimality of `e_p(t)` over `ℤ_p^×` via Lifting-the-Exponent
   and mod-`p` primitive units, plus finite `p`-group annihilation for `ℤ_p`-modules.
-/

@[expose] public section

namespace HopkinsExoticPicard

/-! ## Part 1: Explicit Central Cochain Homotopy (Appendix A.1, Eq. (3.5)) -/

private lemma tailTuple_insertNth_zero {G : Type*} {a : ℕ} (z : G) (g : Fin (a + 1) → G) :
    tailTuple ((0 : Fin (a + 2)).insertNth z g) = g := by
  ext i
  simp [tailTuple]

private lemma fin_val_succAbove {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j).val = if j.val < p.val then j.val else j.val + 1 := by
  by_cases h : j.castSucc < p
  · have hlt : j.val < p.val := h
    simp [Fin.succAbove, h, hlt]
  · have hlt : ¬ j.val < p.val := h
    simp [Fin.succAbove, h, hlt]

private lemma tailTuple_insertNth_succ {G : Type*} {a : ℕ} (z : G) (k : Fin (a + 1))
    (g : Fin (a + 1) → G) :
    tailTuple (k.succ.insertNth (α := fun _ => G) z g) = k.insertNth z (tailTuple g) := by
  ext i
  refine Fin.succAboveCases k ?_ ?_ i
  · simp [tailTuple]
  · intro j
    have h1 : k.succ.succAbove j.succ = (k.succAbove j).succ := by
      ext
      simp only [fin_val_succAbove, Fin.val_succ]
      split_ifs <;> omega
    simp only [tailTuple, ← h1, Fin.insertNth_apply_succAbove]

private lemma insertNth_succ_zero {G : Type*} {a : ℕ} (z : G) (k : Fin (a + 1))
    (g : Fin (a + 1) → G) :
    (k.succ.insertNth (α := fun _ => G) z g) 0 = g 0 := by
  have h0 : k.succ.succAbove (0 : Fin (a + 1)) = 0 := by
    ext
    simp
  rw [← h0, Fin.insertNth_apply_succAbove]

private lemma initTuple_insertNth_last {G : Type*} {a : ℕ} (z : G) (g : Fin (a + 1) → G) :
    initTuple ((Fin.last (a + 1)).insertNth (α := fun _ => G) z g) = g := by
  ext i
  simp [initTuple]

private lemma initTuple_insertNth_castSucc {G : Type*} {a : ℕ} (z : G) (k : Fin (a + 1))
    (g : Fin (a + 1) → G) :
    initTuple (k.castSucc.insertNth (α := fun _ => G) z g) = k.insertNth z (initTuple g) := by
  ext i
  refine Fin.succAboveCases k ?_ ?_ i
  · simp [initTuple]
  · intro j
    have h1 : k.castSucc.succAbove j.castSucc = (k.succAbove j).castSucc := by
      ext
      simp only [fin_val_succAbove, Fin.val_castSucc]
    simp only [initTuple, ← h1, Fin.insertNth_apply_succAbove]

private lemma insertNth_apply_of_lt {G : Type*} {n : ℕ} (p : Fin (n + 1)) (z : G)
    (g : Fin n → G) (i : Fin (n + 1)) (hi : i.val < p.val) :
    p.insertNth (α := fun _ => G) z g i = g ⟨i.val, by omega⟩ := by
  have h : p.succAbove ⟨i.val, by omega⟩ = i := by
    ext
    simp [fin_val_succAbove, hi]
  conv_lhs => rw [← h]
  exact Fin.insertNth_apply_succAbove (α := fun _ => G) p z g ⟨i.val, by omega⟩

private lemma insertNth_apply_of_gt {G : Type*} {n : ℕ} (p : Fin (n + 1)) (z : G)
    (g : Fin n → G) (i : Fin (n + 1)) (hi : p.val < i.val) :
    p.insertNth (α := fun _ => G) z g i = g ⟨i.val - 1, by omega⟩ := by
  have h : p.succAbove ⟨i.val - 1, by omega⟩ = i := by
    ext
    simp only [fin_val_succAbove]
    split_ifs <;> omega
  conv_lhs => rw [← h]
  exact Fin.insertNth_apply_succAbove (α := fun _ => G) p z g ⟨i.val - 1, by omega⟩

private lemma mulFace_insertNth_eq_right {G : Type*} [Group G] {a : ℕ} (z : G)
    (hz : z ∈ Subgroup.center G) (j : Fin (a + 1)) (g : Fin (a + 1) → G) :
    mulFace j (j.castSucc.insertNth z g) = mulFace j (j.succ.insertNth z g) := by
  ext i
  simp only [mulFace]
  split_ifs with hlt heq
  · rw [insertNth_apply_of_lt j.castSucc z g i.castSucc (by simpa using hlt),
        insertNth_apply_of_lt j.succ z g i.castSucc (by simp; omega)]
  · rw [Fin.insertNth_apply_same,
        insertNth_apply_of_gt j.castSucc z g j.succ (by simp),
        insertNth_apply_of_lt j.succ z g j.castSucc (by simp),
        Fin.insertNth_apply_same]
    have hEq : (⟨j.succ.val - 1, by have := j.isLt; simp; omega⟩ : Fin (a + 1)) =
        ⟨j.castSucc.val, by have := j.isLt; simp; omega⟩ := by
      ext; simp
    rw [hEq]
    exact (Subgroup.mem_center_iff.mp hz _).symm
  · have hgt : j.val < i.val := by omega
    rw [insertNth_apply_of_gt j.castSucc z g i.succ (by simp; omega),
        insertNth_apply_of_gt j.succ z g i.succ (by simp; omega)]

private lemma mulFace_insertNth_lt {G : Type*} [Mul G] {a : ℕ} (z : G)
    (m : Fin (a + 1)) (k : Fin a) (hmk : m.val ≤ k.val) (g : Fin (a + 1) → G) :
    mulFace k.succ (m.castSucc.insertNth z g) = m.insertNth z (mulFace k g) := by
  ext i
  by_cases him : i.val < m.val
  · have hik : i.val < k.succ.val := by simp; omega
    have hik' : i.val < k.val := by omega
    simp only [mulFace, hik, ↓reduceIte]
    rw [insertNth_apply_of_lt m.castSucc z g i.castSucc (by simp; omega),
        insertNth_apply_of_lt m z (mulFace k g) i him]
    simp [mulFace, hik']
  · by_cases heqm : i.val = m.val
    · have himEq : i = m := Fin.ext heqm
      subst himEq
      have hik : i.val < k.succ.val := by simp; omega
      simp only [mulFace, hik, ↓reduceIte]
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · have hmi : m.val < i.val := by omega
      rw [insertNth_apply_of_gt m z (mulFace k g) i hmi]
      simp only [mulFace]
      by_cases h1 : i.val < k.succ.val
      · have h3 : i.val - 1 < k.val := by simp at h1; omega
        simp only [h1, h3, ↓reduceIte]
        rw [insertNth_apply_of_gt m.castSucc z g i.castSucc (by simp; omega)]
        rfl
      · by_cases h2 : i.val = k.succ.val
        · have h3 : ¬ (i.val - 1 < k.val) := by simp at h2; omega
          have h4 : i.val - 1 = k.val := by simp at h2; omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_left_iff.mpr (fun h => absurd h2 h),
              ite_eq_right_iff.mpr (fun h => absurd h h3),
              ite_eq_left_iff.mpr (fun h => absurd h4 h),
              insertNth_apply_of_gt m.castSucc z g k.succ.castSucc (by simp; omega),
              insertNth_apply_of_gt m.castSucc z g k.succ.succ (by simp; omega)]
          rfl
        · have h3 : ¬ (i.val - 1 < k.val) := by simp at h1 h2; omega
          have h4 : ¬ (i.val - 1 = k.val) := by simp at h1 h2; omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h h2),
              ite_eq_right_iff.mpr (fun h => absurd h h3),
              ite_eq_right_iff.mpr (fun h => absurd h h4),
              insertNth_apply_of_gt m.castSucc z g i.succ (by simp; omega)]
          congr 1; ext; simp; omega

private lemma mulFace_insertNth_gt {G : Type*} [Mul G] {a : ℕ} (z : G)
    (m : Fin (a + 1)) (k : Fin a) (hkm : k.val < m.val) (g : Fin (a + 1) → G) :
    mulFace k.castSucc (m.succ.insertNth z g) = m.insertNth z (mulFace k g) := by
  ext i
  by_cases him : i.val < m.val
  · rw [insertNth_apply_of_lt m z (mulFace k g) i him]
    simp only [mulFace]
    by_cases h1 : i.val < k.val
    · have h1' : i.val < k.castSucc.val := h1
      rw [ite_eq_left_iff.mpr (fun h => absurd h1' h),
          ite_eq_left_iff.mpr (fun h => absurd h1 h),
          insertNth_apply_of_lt m.succ z g i.castSucc (by simp; omega)]
      rfl
    · by_cases h2 : i.val = k.val
      · have h1' : ¬ i.val < k.castSucc.val := h1
        have h2' : i.val = k.castSucc.val := h2
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1'),
            ite_eq_left_iff.mpr (fun h => absurd h2' h),
            ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_left_iff.mpr (fun h => absurd h2 h),
            insertNth_apply_of_lt m.succ z g k.castSucc.castSucc (by simp; omega),
            insertNth_apply_of_lt m.succ z g k.castSucc.succ (by simp; omega)]
        rfl
      · have h1' : ¬ i.val < k.castSucc.val := h1
        have h2' : ¬ i.val = k.castSucc.val := h2
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1'),
            ite_eq_right_iff.mpr (fun h => absurd h h2'),
            ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_right_iff.mpr (fun h => absurd h h2),
            insertNth_apply_of_lt m.succ z g i.succ (by simp; omega)]
        rfl
  · by_cases heqm : i.val = m.val
    · have himEq : i = m := Fin.ext heqm
      subst himEq
      have h1 : ¬ i.val < k.castSucc.val := by simp; omega
      have h2 : ¬ i.val = k.castSucc.val := by simp; omega
      simp only [mulFace, h1, h2, ↓reduceIte]
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · have hmi : m.val < i.val := by omega
      have h1 : ¬ i.val < k.castSucc.val := by simp; omega
      have h2 : ¬ i.val = k.castSucc.val := by simp; omega
      have h3 : ¬ (i.val - 1) < k.val := by omega
      have h4 : ¬ (i.val - 1) = k.val := by omega
      rw [insertNth_apply_of_gt m z (mulFace k g) i hmi]
      simp only [mulFace, h1, h2, h3, h4, ↓reduceIte]
      rw [insertNth_apply_of_gt m.succ z g i.succ (by simp; omega)]
      congr 1; ext; simp; omega

private lemma central_homotopy_step {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (z : G) (hz : z ∈ Subgroup.center G) (a : ℕ)
    (f : Cochain G M (a + 1)) (g : Fin (a + 1) → G) :
    inhomCoboundary a (centralHomotopy z a f) g +
      centralHomotopy z (a + 1) (inhomCoboundary (a + 1) f) g =
    z • f g - f g := by
  simp only [inhomCoboundary, centralHomotopy]
  -- Expand the second term into leading, interior, and trailing sums.
  simp_rw [smul_add, Finset.sum_add_distrib]
  -- Leading sum cancellation: split i = 0 vs i = k.succ
  have hLead :
      (g 0 • ∑ i : Fin (a + 1), ((-1 : ℤ) ^ i.val) • f (i.insertNth z (tailTuple g))) +
      ∑ i : Fin (a + 2), ((-1 : ℤ) ^ i.val) •
        ((i.insertNth (α := fun _ => G) z g) 0 • f (tailTuple (i.insertNth z g))) =
      z • f g := by
    conv_lhs => enter [2]; rw [Fin.sum_univ_succ]
    rw [Finset.smul_sum]
    have hZero : ((-1 : ℤ) ^ (0 : Fin (a + 2)).val) •
        (((0 : Fin (a + 2)).insertNth (α := fun _ => G) z g) 0 •
          f (tailTuple ((0 : Fin (a + 2)).insertNth z g))) = z • f g := by
      rw [tailTuple_insertNth_zero]
      have h0 : ((0 : Fin (a + 2)).insertNth (α := fun _ => G) z g) 0 = z :=
        Fin.insertNth_apply_same (α := fun _ => G) (0 : Fin (a + 2)) z g
      rw [h0]
      simp
    have hRest : ∀ i : Fin (a + 1),
        ((-1 : ℤ) ^ i.succ.val) •
          ((i.succ.insertNth (α := fun _ => G) z g) 0 •
            f (tailTuple (i.succ.insertNth z g))) =
        -(g 0 • (((-1 : ℤ) ^ i.val) • f (i.insertNth z (tailTuple g)))) := by
      intro i
      rw [insertNth_succ_zero, tailTuple_insertNth_succ, Fin.val_succ, pow_succ,
        mul_neg_one, neg_zsmul, smul_comm (g 0)]
    rw [hZero, Finset.sum_congr rfl fun i _ => hRest i, Finset.sum_neg_distrib]
    abel
  -- Trailing sum cancellation: split i = k.castSucc vs i = last
  have hTrail :
      ((-1 : ℤ) ^ (a + 1)) • (∑ i : Fin (a + 1), ((-1 : ℤ) ^ i.val) • f (i.insertNth z (initTuple g))) +
      ∑ i : Fin (a + 2), ((-1 : ℤ) ^ i.val) •
        (((-1 : ℤ) ^ (a + 2)) • f (initTuple (i.insertNth z g))) =
      - f g := by
    conv_lhs => enter [2]; rw [Fin.sum_univ_castSucc]
    rw [Finset.smul_sum]
    simp only [Fin.val_last, initTuple_insertNth_last, Fin.val_castSucc,
      initTuple_insertNth_castSucc, ← mul_zsmul]
    have hLast : (-1 : ℤ) ^ (a + 1) * (-1 : ℤ) ^ (a + 2) = -1 := by
      rw [← pow_add, show a + 1 + (a + 2) = 2 * (a + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [hLast, neg_one_zsmul]
    have hCast : ∀ i : Fin (a + 1),
        (-1 : ℤ) ^ (a + 1) * (-1 : ℤ) ^ i.val + (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ (a + 2) = 0 := by
      intro i
      rw [pow_succ (-1 : ℤ) (a + 1)]
      ring
    have hSumZero :
        (∑ i : Fin (a + 1), ((-1 : ℤ) ^ (a + 1) * (-1 : ℤ) ^ i.val) • f (i.insertNth z (initTuple g))) +
        (∑ i : Fin (a + 1), ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ (a + 2)) • f (i.insertNth z (initTuple g))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← add_zsmul, hCast i, zero_zsmul]
    calc _ = ((∑ i : Fin (a + 1), ((-1 : ℤ) ^ (a + 1) * (-1 : ℤ) ^ i.val) • f (i.insertNth z (initTuple g))) +
              (∑ i : Fin (a + 1), ((-1 : ℤ) ^ i.val * (-1 : ℤ) ^ (a + 2)) • f (i.insertNth z (initTuple g)))) +
              -f g := by abel
      _ = -f g := by rw [hSumZero, zero_add]
  -- Interior double sum cancellation:
  have hInt :
      (∑ j : Fin a, ∑ i : Fin (a + 1),
        ((-1 : ℤ) ^ (j.val + 1)) • (((-1 : ℤ) ^ i.val) • f (i.insertNth z (mulFace j g)))) +
      (∑ i : Fin (a + 2), ∑ j : Fin (a + 1),
        ((-1 : ℤ) ^ i.val) • (((-1 : ℤ) ^ (j.val + 1)) • f (mulFace j (i.insertNth z g)))) = 0 := by
    -- Re-express both sums over products and partition Fin (a+2) × Fin (a+1) into 4 regions.
    let term : Fin (a + 2) × Fin (a + 1) → M := fun p =>
      ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ (p.2.val + 1)) • f (mulFace p.2 (p.1.insertNth z g))
    have hRHS :
        (∑ i : Fin (a + 2), ∑ j : Fin (a + 1),
          ((-1 : ℤ) ^ i.val) • (((-1 : ℤ) ^ (j.val + 1)) • f (mulFace j (i.insertNth z g)))) =
        ∑ p : Fin (a + 2) × Fin (a + 1), term p := by
      rw [Fintype.sum_prod_type]
      simp only [term, ← mul_zsmul]
    rw [hRHS]
    -- Partition Fin (a+2) × Fin (a+1) by comparing p.1.val and p.2.val:
    let S_lt := Finset.univ.filter fun p : Fin (a + 2) × Fin (a + 1) => p.1.val < p.2.val
    let S_eq := Finset.univ.filter fun p : Fin (a + 2) × Fin (a + 1) => p.1.val = p.2.val
    let S_succ := Finset.univ.filter fun p : Fin (a + 2) × Fin (a + 1) => p.1.val = p.2.val + 1
    let S_gt := Finset.univ.filter fun p : Fin (a + 2) × Fin (a + 1) => p.2.val + 1 < p.1.val
    have hPart : (∑ p : Fin (a + 2) × Fin (a + 1), term p) =
        (∑ p ∈ S_lt, term p) + (∑ p ∈ S_eq, term p) + (∑ p ∈ S_succ, term p) + (∑ p ∈ S_gt, term p) := by
      have hDisj : ∀ p : Fin (a + 2) × Fin (a + 1),
          term p = (if p ∈ S_lt then term p else 0) + (if p ∈ S_eq then term p else 0) +
                   (if p ∈ S_succ then term p else 0) + (if p ∈ S_gt then term p else 0) := by
        intro p
        simp only [S_lt, S_eq, S_succ, S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> first | omega | abel
      calc ∑ p, term p
          = ∑ p, ((if p ∈ S_lt then term p else 0) + (if p ∈ S_eq then term p else 0) +
                  (if p ∈ S_succ then term p else 0) + (if p ∈ S_gt then term p else 0)) :=
            Finset.sum_congr rfl fun p _ => hDisj p
        _ = (∑ p ∈ S_lt, term p) + (∑ p ∈ S_eq, term p) +
            (∑ p ∈ S_succ, term p) + (∑ p ∈ S_gt, term p) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hPart]
    -- S_eq + S_succ = 0 via z ∈ center G
    have hEqSucc : (∑ p ∈ S_eq, term p) + (∑ p ∈ S_succ, term p) = 0 := by
      have h1 : ∑ p ∈ S_eq, term p = ∑ j : Fin (a + 1), term (j.castSucc, j) := by
        refine Finset.sum_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          ext
          · omega
          · exact congrArg Fin.val h
        · intro j _
          exact ⟨(j.castSucc, j), by simp [S_eq], rfl⟩
        · intro p hp
          simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hEq : p = (p.2.castSucc, p.2) := Prod.ext (Fin.ext hp) rfl
          conv_lhs => rw [hEq]
      have h2 : ∑ p ∈ S_succ, term p = ∑ j : Fin (a + 1), term (j.succ, j) := by
        refine Finset.sum_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [S_succ, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          ext
          · omega
          · exact congrArg Fin.val h
        · intro j _
          exact ⟨(j.succ, j), by simp [S_succ], rfl⟩
        · intro p hp
          simp only [S_succ, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hEq : p = (p.2.succ, p.2) := Prod.ext (Fin.ext hp) rfl
          conv_lhs => rw [hEq]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [term, Fin.val_castSucc, Fin.val_succ, mulFace_insertNth_eq_right z hz j g]
      rw [← add_zsmul]
      have hSign : (-1 : ℤ) ^ j.val * (-1 : ℤ) ^ (j.val + 1) +
          (-1 : ℤ) ^ (j.val + 1) * (-1 : ℤ) ^ (j.val + 1) = 0 := by
        rw [pow_succ (-1 : ℤ) j.val]; ring
      rw [hSign, zero_zsmul]
    -- S_lt + S_gt cancels the first sum!
    let lterm : Fin a × Fin (a + 1) → M := fun q =>
      ((-1 : ℤ) ^ (q.1.val + 1) * (-1 : ℤ) ^ q.2.val) • f (q.2.insertNth z (mulFace q.1 g))
    have hLHS :
        (∑ j : Fin a, ∑ i : Fin (a + 1),
          ((-1 : ℤ) ^ (j.val + 1)) • (((-1 : ℤ) ^ i.val) • f (i.insertNth z (mulFace j g)))) =
        (∑ q ∈ Finset.univ.filter (fun q : Fin a × Fin (a + 1) => q.2.val ≤ q.1.val), lterm q) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin a × Fin (a + 1) => q.1.val < q.2.val), lterm q) := by
      have h1 : (∑ j : Fin a, ∑ i : Fin (a + 1),
          ((-1 : ℤ) ^ (j.val + 1)) • (((-1 : ℤ) ^ i.val) • f (i.insertNth z (mulFace j g)))) =
          ∑ q : Fin a × Fin (a + 1), lterm q := by
        rw [Fintype.sum_prod_type]
        simp only [lterm, ← mul_zsmul]
      rw [h1]
      have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin a × Fin (a + 1))))
        (p := fun q => q.2.val ≤ q.1.val) lterm
      simpa only [not_le] using this.symm
    have hCancelLt :
        (∑ q ∈ Finset.univ.filter (fun q : Fin a × Fin (a + 1) => q.2.val ≤ q.1.val), lterm q) +
        (∑ p ∈ S_lt, term p) = 0 := by
      have hBij : ∑ p ∈ S_lt, term p =
          ∑ q ∈ Finset.univ.filter (fun q : Fin a × Fin (a + 1) => q.2.val ≤ q.1.val), (- lterm q) := by
        refine Finset.sum_bij (fun p hp =>
            have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
            (⟨p.2.val - 1, by omega⟩, ⟨p.1.val, by omega⟩)) ?_ ?_ ?_ ?_
        · intro p hp
          have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
          simp; omega
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 : p₁.1.val < p₁.2.val := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1.val < p₂.2.val := (Finset.mem_filter.mp hp₂).2
          have hc1 := congrArg (fun x => x.1.val) h
          have hc2 := congrArg (fun x => x.2.val) h
          dsimp at hc1 hc2
          ext <;> omega
        · intro q hq
          have hle : q.2.val ≤ q.1.val := (Finset.mem_filter.mp hq).2
          refine ⟨(q.2.castSucc, q.1.succ), ?_, ?_⟩
          · simp [S_lt]; omega
          · ext <;> simp
        · intro p hp
          have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
          let k : Fin a := ⟨p.2.val - 1, by omega⟩
          let m : Fin (a + 1) := ⟨p.1.val, by omega⟩
          have hpEq : p = (m.castSucc, k.succ) :=
            Prod.ext (Fin.ext rfl) (Fin.ext (by simp [k]; omega))
          change term p = -lterm (k, m)
          rw [hpEq]
          simp only [term, lterm, mulFace_insertNth_lt z m k (by simp [m, k]; omega) g,
            Fin.val_castSucc, Fin.val_succ, ← neg_zsmul]
          congr 1
          rw [pow_succ (-1 : ℤ) (k.val + 1)]
          ring
      rw [hBij, Finset.sum_neg_distrib, add_neg_cancel]
    have hCancelGt :
        (∑ q ∈ Finset.univ.filter (fun q : Fin a × Fin (a + 1) => q.1.val < q.2.val), lterm q) +
        (∑ p ∈ S_gt, term p) = 0 := by
      have hBij : ∑ p ∈ S_gt, term p =
          ∑ q ∈ Finset.univ.filter (fun q : Fin a × Fin (a + 1) => q.1.val < q.2.val), (- lterm q) := by
        refine Finset.sum_bij (fun p hp =>
            have hgt : p.2.val + 1 < p.1.val := (Finset.mem_filter.mp hp).2
            (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)) ?_ ?_ ?_ ?_
        · intro p hp
          have hgt : p.2.val + 1 < p.1.val := (Finset.mem_filter.mp hp).2
          simp; omega
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 : p₁.2.val + 1 < p₁.1.val := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.2.val + 1 < p₂.1.val := (Finset.mem_filter.mp hp₂).2
          have hc1 := congrArg (fun x => x.1.val) h
          have hc2 := congrArg (fun x => x.2.val) h
          dsimp at hc1 hc2
          ext <;> omega
        · intro q hq
          have hlt : q.1.val < q.2.val := (Finset.mem_filter.mp hq).2
          refine ⟨(q.2.succ, q.1.castSucc), ?_, ?_⟩
          · simp [S_gt]; omega
          · ext <;> simp
        · intro p hp
          have hgt : p.2.val + 1 < p.1.val := (Finset.mem_filter.mp hp).2
          let k : Fin a := ⟨p.2.val, by omega⟩
          let m : Fin (a + 1) := ⟨p.1.val - 1, by omega⟩
          have hpEq : p = (m.succ, k.castSucc) :=
            Prod.ext (Fin.ext (by simp [m]; omega)) (Fin.ext rfl)
          change term p = -lterm (k, m)
          rw [hpEq]
          simp only [term, lterm, mulFace_insertNth_gt z m k (by simp [m, k]; omega) g,
            Fin.val_castSucc, Fin.val_succ, ← neg_zsmul]
          congr 1
          rw [pow_succ (-1 : ℤ) m.val]
          ring
      rw [hBij, Finset.sum_neg_distrib, add_neg_cancel]
    rw [hLHS]
    calc _ = ((∑ q ∈ Finset.univ.filter (fun q : Fin a × Fin (a + 1) => q.2.val ≤ q.1.val), lterm q) +
              (∑ p ∈ S_lt, term p)) +
             ((∑ q ∈ Finset.univ.filter (fun q : Fin a × Fin (a + 1) => q.1.val < q.2.val), lterm q) +
              (∑ p ∈ S_gt, term p)) +
             ((∑ p ∈ S_eq, term p) + (∑ p ∈ S_succ, term p)) := by abel
      _ = 0 := by rw [hCancelLt, hCancelGt, hEqSucc, add_zero, add_zero]
  calc _ = ((g 0 • ∑ i : Fin (a + 1), ((-1 : ℤ) ^ i.val) • f (i.insertNth z (tailTuple g))) +
            ∑ i : Fin (a + 2), ((-1 : ℤ) ^ i.val) • ((i.insertNth (α := fun _ => G) z g) 0 • f (tailTuple (i.insertNth z g)))) +
           ((∑ j : Fin a, ∑ i : Fin (a + 1), ((-1 : ℤ) ^ (j.val + 1)) • (((-1 : ℤ) ^ i.val) • f (i.insertNth z (mulFace j g)))) +
            (∑ i : Fin (a + 2), ∑ j : Fin (a + 1), ((-1 : ℤ) ^ i.val) • (((-1 : ℤ) ^ (j.val + 1)) • f (mulFace j (i.insertNth z g))))) +
           (((-1 : ℤ) ^ (a + 1)) • (∑ i : Fin (a + 1), ((-1 : ℤ) ^ i.val) • f (i.insertNth z (initTuple g))) +
            ∑ i : Fin (a + 2), ((-1 : ℤ) ^ i.val) • (((-1 : ℤ) ^ (a + 2)) • f (initTuple (i.insertNth z g)))) := by
            simp_rw [Finset.smul_sum]; abel
    _ = z • f g + 0 + -f g := by rw [hLead, hInt, hTrail]
    _ = z • f g - f g := by abel

/-- Appendix A.1 & Eq. (3.5) (Central Cochain Homotopy and Cohomology Annihilation). -/
theorem central_cochain_homotopy_and_annihilation :
    (∀ {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
      (z : G), z ∈ Subgroup.center G →
      (∀ (f : Cochain G M 0),
        centralHomotopy z 0 (inhomCoboundary 0 f) = cochainAct z f - f) ∧
      (∀ (a : ℕ) (f : Cochain G M (a + 1)),
        inhomCoboundary a (centralHomotopy z a f) +
          centralHomotopy z (a + 1) (inhomCoboundary (a + 1) f) =
        cochainAct z f - f)) ∧
    (∀ {G M : Type} [TopologicalSpace G] [TopologicalSpace M]
      [AddCommGroup M] [ContinuousAdd M] [ContinuousNeg M]
      (z : G) (a : ℕ) (f : Cochain G M (a + 1)),
      Continuous f → Continuous (centralHomotopy z a f)) ∧
    (∀ {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
      (z : G), z ∈ Subgroup.center G →
      (∀ (f : Cochain G M 0), inhomCoboundary 0 f = 0 → cochainAct z f - f = 0) ∧
      (∀ (a : ℕ) (f : Cochain G M (a + 1)), inhomCoboundary (a + 1) f = 0 →
        ∃ b : Cochain G M a, inhomCoboundary a b = cochainAct z f - f)) := by
  have hMain : ∀ {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
      (z : G), z ∈ Subgroup.center G →
      (∀ (f : Cochain G M 0),
        centralHomotopy z 0 (inhomCoboundary 0 f) = cochainAct z f - f) ∧
      (∀ (a : ℕ) (f : Cochain G M (a + 1)),
        inhomCoboundary a (centralHomotopy z a f) +
          centralHomotopy z (a + 1) (inhomCoboundary (a + 1) f) =
        cochainAct z f - f) := by
    intro G M _ _ _ z hz
    constructor
    · intro f
      funext g
      simp only [centralHomotopy, inhomCoboundary, cochainAct, Pi.sub_apply,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one, neg_one_zsmul]
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.insertNth_apply_same]
      have h1 : tailTuple ((0 : Fin 1).insertNth (α := fun _ => G) z g) = g := Subsingleton.elim _ _
      have h2 : initTuple ((0 : Fin 1).insertNth (α := fun _ => G) z g) = g := Subsingleton.elim _ _
      rw [h1, h2]
      abel
    · intro a f
      funext g
      exact central_homotopy_step z hz a f g
  refine ⟨hMain, ?_, ?_⟩
  · intro G M _ _ _ _ _ z a f hf
    unfold centralHomotopy
    refine continuous_finsetSum (Finset.univ : Finset (Fin (a + 1))) fun i _ => ?_
    have hIns : Continuous (fun g : Fin a → G => i.insertNth (α := fun _ => G) z g) := by
      refine continuous_pi fun j => ?_
      refine Fin.succAboveCases i ?_ ?_ j
      · simpa using continuous_const
      · intro k
        simpa using continuous_apply k
    rcases neg_one_pow_eq_or ℤ i.val with h1 | h1 <;> rw [h1]
    · simp only [one_zsmul]; exact hf.comp hIns
    · simp only [neg_one_zsmul]; exact (hf.comp hIns).neg
  · intro G M _ _ _ z hz
    obtain ⟨h0, hS⟩ := hMain (G := G) (M := M) z hz
    constructor
    · intro f hf
      rw [← h0 f, hf]
      funext g
      simp [centralHomotopy]
    · intro a f hf
      refine ⟨centralHomotopy z a f, ?_⟩
      have h := hS a f
      rw [hf] at h
      have hZero : centralHomotopy z (a + 1) (0 : Cochain G M (a + 2)) = 0 := by
        funext g; simp [centralHomotopy]
      rw [hZero, add_zero] at h
      exact h

/-! ## Part 2: Optimal Central-Annihilator `p`-Adic Exponents `e_p(t)` (Eq. (1.2), §3.2) -/

private lemma padicInt_isUnit_of_not_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p])
    (h : ¬ ((p : ℤ_[p]) ∣ x)) : IsUnit x := by
  by_contra hnu
  exact h ((PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hnu))

private lemma padicInt_toZMod_p {p : ℕ} [Fact p.Prime] :
    PadicInt.toZMod (p : ℤ_[p]) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

private lemma zpow_neg_sub_one_eq_unit_mul_natAbs {p : ℕ} [Fact p.Prime] (z : ℤ_[p]ˣ) (t : ℤ) :
    ∃ w : ℤ_[p]ˣ,
      (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
        (w : ℤ_[p]) * ((((z ^ t.natAbs : ℤ_[p]ˣ) : ℤ_[p]) - 1)) := by
  by_cases ht : 0 ≤ t
  · refine ⟨-(z ^ (-t)), ?_⟩
    have hm : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg ht
    have hmul : (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p])) * (((z ^ t.natAbs : ℤ_[p]ˣ) : ℤ_[p])) = 1 := by
      rw [← Units.val_mul, ← zpow_natCast, hm, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    simp only [Units.val_neg]
    calc (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1)
        = (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) -
            (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p])) * (((z ^ t.natAbs : ℤ_[p]ˣ) : ℤ_[p]))) := by rw [hmul]
      _ = -((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) * ((((z ^ t.natAbs : ℤ_[p]ˣ) : ℤ_[p]) - 1)) := by ring
  · refine ⟨1, ?_⟩
    have hm : (t.natAbs : ℤ) = -t := by omega
    rw [Units.val_one, one_mul]
    have hpow : (z ^ (-t) : ℤ_[p]ˣ) = z ^ t.natAbs := by
      rw [← zpow_natCast, hm]
    rw [hpow]

/-- Lifting-the-Exponent step in any commutative ring: if `r ≥ 1` (`r ≥ 2` for `p = 2`)
and `x = 1 + p^r * a`, then `x^p = 1 + p^{r+1} * (a + p * b)` for some `b`. -/
private lemma lte_pow_p_step {R : Type*} [CommRing R] {p r : ℕ} (hp : p.Prime)
    (hr : 1 ≤ r) (hr2 : p = 2 → 2 ≤ r) (a : R) :
    ∃ b : R, (1 + (p : R) ^ r * a) ^ p = 1 + (p : R) ^ (r + 1) * (a + (p : R) * b) := by
  have hBin : (1 + (p : R) ^ r * a) ^ p =
      1 + (p : R) * ((p : R) ^ r * a) +
        ∑ j ∈ Finset.Icc 2 p, ((p.choose j : ℕ) : R) * ((p : R) ^ r * a) ^ j := by
    rw [add_comm, add_pow]
    have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have h1 : 1 ∈ (Finset.range (p + 1)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨by decide, by have := hp.one_lt; omega⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Nat.choose_one_right, one_pow, mul_one]
    have hSet : ((Finset.range (p + 1)).erase 0).erase 1 = Finset.Icc 2 p := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hSet]
    have hSum : ∑ j ∈ Finset.Icc 2 p, ((p : R) ^ r * a) ^ j * (p.choose j : R) =
        ∑ j ∈ Finset.Icc 2 p, (p.choose j : R) * ((p : R) ^ r * a) ^ j := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hSum]
    ring
  have hDiv : ∀ j ∈ Finset.Icc 2 p,
      ∃ c : R, ((p.choose j : ℕ) : R) * ((p : R) ^ r * a) ^ j = (p : R) ^ (r + 2) * c := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hjp : j = p
    · have hexp : r + 2 ≤ r * p := by
        by_cases hp2 : p = 2
        · have := hr2 hp2; subst hp2; omega
        · have hp3 : 3 ≤ p := by
            have := hp.two_le; omega
          nlinarith
      refine ⟨(p : R) ^ (r * p - (r + 2)) * a ^ p, ?_⟩
      rw [hjp]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, mul_pow, ← pow_mul]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hexp]
    · have hjlt : j < p := lt_of_le_of_ne hj.2 hjp
      have hpdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hjlt
      obtain ⟨q, hq⟩ := hpdvd
      have hexp : r + 1 ≤ r * j := by nlinarith
      refine ⟨(q : R) * (p : R) ^ (r * j - (r + 1)) * a ^ j, ?_⟩
      rw [hq, Nat.cast_mul, mul_pow, ← pow_mul]
      calc ((p : R) * (q : R)) * ((p : R) ^ (r * j) * a ^ j)
          = ((p : R) * (p : R) ^ (r + 1)) * ((q : R) * (p : R) ^ (r * j - (r + 1)) * a ^ j) := by
            have hpow : (p : R) ^ (r * j) = (p : R) ^ (r + 1) * (p : R) ^ (r * j - (r + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le hexp]
            rw [hpow]; ring
        _ = (p : R) ^ (r + 2) * ((q : R) * (p : R) ^ (r * j - (r + 1)) * a ^ j) := by
            rw [pow_succ (p : R) (r + 1)]; ring
  choose c hc using hDiv
  refine ⟨∑ j ∈ (Finset.Icc 2 p).attach, c j.1 j.2, ?_⟩
  rw [hBin]
  have hSum : ∑ j ∈ Finset.Icc 2 p, ((p.choose j : ℕ) : R) * ((p : R) ^ r * a) ^ j =
      (p : R) ^ (r + 2) * ∑ j ∈ (Finset.Icc 2 p).attach, c j.1 j.2 := by
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 2 p)]
    exact Finset.sum_congr rfl fun j _ => hc j.1 j.2
  rw [hSum, pow_succ (p : R) r, pow_succ (p : R) (r + 1), pow_succ (p : R) r]
  ring

/-- Lifting-the-Exponent step for coprime exponent `q` (`¬ p ∣ q`):
`(1 + p^r * a)^q = 1 + p^r * (q * a + p * b)`. -/
private lemma lte_pow_coprime {R : Type*} [CommRing R] {p r q : ℕ} (hr : 1 ≤ r) (a : R) :
    ∃ b : R, (1 + (p : R) ^ r * a) ^ q = 1 + (p : R) ^ r * ((q : R) * a + (p : R) * b) := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + (p : R) ^ (r - 1) * a * ((q : R) * a + (p : R) * b), ?_⟩
    rw [pow_succ, hb]
    have hpr : (p : R) ^ r = (p : R) * (p : R) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ, mul_comm]
    push_cast
    calc (1 + (p : R) ^ r * ((q : R) * a + (p : R) * b)) * (1 + (p : R) ^ r * a)
        = 1 + (p : R) ^ r * (((q : R) + 1) * a + (p : R) * b +
            (p : R) ^ r * a * ((q : R) * a + (p : R) * b)) := by ring
      _ = 1 + (p : R) ^ r * (((q : R) + 1) * a +
            (p : R) * (b + (p : R) ^ (r - 1) * a * ((q : R) * a + (p : R) * b))) := by
            conv_lhs => enter [2, 2, 2]; rw [hpr]
            ring

/-- General Lifting-the-Exponent in `ℤ_[p]`: for `r ≥ 1` (`r ≥ 2` when `p = 2`),
`m ≥ 1`, and `a ∈ ℤ_[p]`, `(1 + p^r * a)^m - 1 = p^{r + v_p(m)} * (u * a + p * c)`
for some unit `u ∈ ℤ_[p]ˣ` and `c ∈ ℤ_[p]`. -/
private lemma lte_padicInt {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hr2 : p = 2 → 2 ≤ r)
    (m : ℕ) (hm : m ≠ 0) (a : ℤ_[p]) :
    ∃ (u : ℤ_[p]ˣ) (c : ℤ_[p]),
      (1 + (p : ℤ_[p]) ^ r * a) ^ m - 1 =
        (p : ℤ_[p]) ^ (r + padicValNat p m) * ((u : ℤ_[p]) * a + (p : ℤ_[p]) * c) := by
  have hp : p.Prime := Fact.out
  -- Strong induction on `padicValNat p m`
  suffices ∀ (k : ℕ) (r : ℕ), 1 ≤ r → (p = 2 → 2 ≤ r) → ∀ (m : ℕ), m ≠ 0 →
      padicValNat p m = k → ∀ (a : ℤ_[p]),
        ∃ (u : ℤ_[p]ˣ) (c : ℤ_[p]),
          (1 + (p : ℤ_[p]) ^ r * a) ^ m - 1 =
            (p : ℤ_[p]) ^ (r + k) * ((u : ℤ_[p]) * a + (p : ℤ_[p]) * c) by
    exact this (padicValNat p m) r hr hr2 m hm rfl a
  intro k
  induction k with
  | zero =>
    intro r hr _ m hm hval a
    have hndvd : ¬ p ∣ m := by
      intro hdvd
      have hpos : 0 < padicValNat p m := one_le_padicValNat_of_dvd hm hdvd
      omega
    obtain ⟨b, hb⟩ := lte_pow_coprime (R := ℤ_[p]) (p := p) (q := m) hr a
    have hu : IsUnit (m : ℤ_[p]) := by
      refine padicInt_isUnit_of_not_dvd (m : ℤ_[p]) ?_
      intro hd
      have hmod : PadicInt.toZMod (m : ℤ_[p]) = 0 := by
        obtain ⟨y, hy⟩ := hd
        rw [hy, map_mul, padicInt_toZMod_p (p := p), zero_mul]
      rw [map_natCast] at hmod
      exact hndvd ((ZMod.natCast_eq_zero_iff m p).mp hmod)
    exact ⟨hu.unit, b, by rw [hb, add_zero, IsUnit.unit_spec]; ring⟩
  | succ k ih =>
    intro r hr hr2 m hm hval a
    have hpdvd : p ∣ m := by
      by_contra hndvd
      have := padicValNat.eq_zero_of_not_dvd hndvd
      omega
    obtain ⟨m', rfl⟩ := hpdvd
    have hm' : m' ≠ 0 := right_ne_zero_of_mul hm
    have hval' : padicValNat p m' = k := by
      have := padicValNat.mul (p := p) hp.ne_zero hm'
      rw [padicValNat.self hp.one_lt] at this
      omega
    obtain ⟨b, hb⟩ := lte_pow_p_step (R := ℤ_[p]) hp hr hr2 a
    obtain ⟨u, c, huc⟩ := ih (r + 1) (by omega) (fun h2 => by have := hr2 h2; omega) m' hm' hval' (a + (p : ℤ_[p]) * b)
    refine ⟨u, (u : ℤ_[p]) * b + c, ?_⟩
    rw [pow_mul, hb, huc]
    have hexp : r + 1 + k = r + (k + 1) := by omega
    rw [hexp]
    ring

private lemma padicInt_unit_sub_one_dvd_p {p : ℕ} [Fact p.Prime] (z : ℤ_[p]ˣ) :
    (p : ℤ_[p]) ∣ (((z ^ (p - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
  have hp : p.Prime := Fact.out
  have hmod : PadicInt.toZMod ((((z ^ (p - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1)) = 0 := by
    rw [map_sub, map_one]
    have hzu : IsUnit (PadicInt.toZMod (z : ℤ_[p])) := (Units.map PadicInt.toZMod.toMonoidHom z).isUnit
    have hne : PadicInt.toZMod (z : ℤ_[p]) ≠ 0 := hzu.ne_zero
    rw [Units.val_pow_eq_pow_val, map_pow, ZMod.pow_card_sub_one_eq_one hne, sub_self]
  exact (PadicInt.norm_lt_one_iff_dvd _).mp (by
    have hmem : (((z ^ (p - 1) : ℤ_[p]ˣ) : ℤ_[p]) - 1) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod (p := p)]
      exact hmod
    exact PadicInt.not_isUnit_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem))

private lemma padicInt_two_sq_sub_one_dvd_eight (z : ℤ_[2]ˣ) :
    ((2 : ℤ_[2]) ^ 3) ∣ (((z ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod : PadicInt.toZModPow 3 ((((z ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) - 1)) = 0 := by
    rw [map_sub, map_one, Units.val_pow_eq_pow_val, map_pow]
    have hzu : IsUnit (PadicInt.toZModPow 3 (z : ℤ_[2])) :=
      (Units.map (PadicInt.toZModPow 3).toMonoidHom z).isUnit
    have hsq : ∀ x : ZMod (2 ^ 3), IsUnit x → x ^ 2 = 1 := by decide
    rw [hsq _ hzu, sub_self]
  have hmem : (((z ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) - 1) ∈ Ideal.span {(((2 : ℕ) : ℤ_[2]) ^ 3)} := by
    rw [← PadicInt.ker_toZModPow (p := 2) 3]
    exact hmod
  simpa only [Nat.cast_ofNat] using Ideal.mem_span_singleton.mp hmem

/-- Eq. (1.2) & Section 3.2 (Optimal Central-Annihilator `p`-Adic Exponents `e_p(t)`). -/
theorem padic_central_annihilator_exponent_optimal :
    ∀ (p : ℕ) [Fact p.Prime] (t : ℤ), t ≠ 0 →
      (∃ (z u : ℤ_[p]ˣ),
        (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
          (p : ℤ_[p]) ^ centralAnnihilatorExp p t * (u : ℤ_[p])) ∧
      (∀ z : ℤ_[p]ˣ,
        (p : ℤ_[p]) ^ centralAnnihilatorExp p t ∣ (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1)) ∧
      (∀ (H : Type) [AddCommGroup H] [Module ℤ_[p] H],
        (∀ (z : ℤ_[p]ˣ) (x : H), (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1) • x = 0) →
        (∀ x : H, (p ^ centralAnnihilatorExp p t : ℕ) • x = 0) ∧
        (p > 2 → ¬ (((p - 1 : ℕ) : ℤ) ∣ t) → Subsingleton H) ∧
        (Module.Finite ℤ_[p] H → IsFiniteAbelianPGroup p H)) := by
  intro p _ t ht
  have hp : p.Prime := Fact.out
  set m : ℕ := t.natAbs
  have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr ht
  have hval : padicValInt p t = padicValNat p m := rfl
  have hAchieve : ∃ (z u : ℤ_[p]ˣ),
      (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
        (p : ℤ_[p]) ^ centralAnnihilatorExp p t * (u : ℤ_[p]) := by
    -- Enough to achieve on `z ^ m - 1` because `z^{-t} - 1 = w * (z^m - 1)` for a unit `w`.
    suffices ∃ (z u : ℤ_[p]ˣ),
        (((z ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
          (p : ℤ_[p]) ^ centralAnnihilatorExp p t * (u : ℤ_[p]) by
      obtain ⟨z, u, hzu⟩ := this
      obtain ⟨w, hw⟩ := zpow_neg_sub_one_eq_unit_mul_natAbs z t
      refine ⟨z, w * u, ?_⟩
      rw [hw, hzu, Units.val_mul]
      ring
    by_cases hp2 : p = 2
    · subst hp2
      by_cases h2 : (2 : ℤ) ∣ t
      · have h2m : 2 ∣ m := Int.ofNat_dvd_left.mp h2
        have he : centralAnnihilatorExp 2 t = 2 + padicValNat 2 m := by
          simp [centralAnnihilatorExp, h2, hval]
        rw [he]
        have h5u : IsUnit (5 : ℤ_[2]) := by
          refine padicInt_isUnit_of_not_dvd (5 : ℤ_[2]) ?_
          intro hd
          have hmod : PadicInt.toZMod (5 : ℤ_[2]) = 0 := by
            obtain ⟨y, hy⟩ := hd; rw [hy, map_mul, padicInt_toZMod_p (p := 2), zero_mul]
          have h5 : ((5 : ℕ) : ZMod 2) = 0 := by
            simpa only [Nat.cast_ofNat, map_ofNat] using hmod
          have h2dvd : 2 ∣ 5 := (ZMod.natCast_eq_zero_iff 5 2).mp h5
          omega
        obtain ⟨u, c, huc⟩ := lte_padicInt (p := 2) (r := 2) (by decide) (fun _ => le_rfl) m hm (1 : ℤ_[2])
        have h14 : (1 + ((2 : ℕ) : ℤ_[2]) ^ 2 * 1) = (5 : ℤ_[2]) := by norm_num
        have huc' : (((h5u.unit ^ m : ℤ_[2]ˣ) : ℤ_[2]) - 1) =
            (2 : ℤ_[2]) ^ (2 + padicValNat 2 m) * ((u : ℤ_[2]) + (2 : ℤ_[2]) * c) := by
          rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← h14]
          simpa only [Nat.cast_ofNat, mul_one] using huc
        have hu2 : IsUnit ((u : ℤ_[2]) + (2 : ℤ_[2]) * c) := by
          refine padicInt_isUnit_of_not_dvd _ ?_
          intro hd
          have hmod : PadicInt.toZMod ((u : ℤ_[2]) + (2 : ℤ_[2]) * c) = 0 := by
            obtain ⟨y, hy⟩ := hd; rw [hy, map_mul, padicInt_toZMod_p (p := 2), zero_mul]
          rw [map_add, map_mul] at hmod
          have h2z : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
            simpa only [Nat.cast_ofNat] using padicInt_toZMod_p (p := 2)
          rw [h2z, zero_mul, add_zero] at hmod
          exact (Units.map PadicInt.toZMod.toMonoidHom u).isUnit.ne_zero hmod
        exact ⟨h5u.unit, hu2.unit, by simpa using huc'⟩
      · have hmOdd : Odd m := by
          have : ¬ (2 ∣ m) := fun h => h2 (Int.ofNat_dvd_left.mpr h)
          exact Nat.odd_iff.mpr (by omega)
        have he : centralAnnihilatorExp 2 t = 1 := by simp [centralAnnihilatorExp, h2]
        rw [he, pow_one]
        refine ⟨-1, -1, ?_⟩
        simp only [Units.val_neg, Units.val_one, hmOdd.neg_one_pow]
        ring
    · -- p > 2
      by_cases hpm1 : ((p - 1 : ℕ) : ℤ) ∣ t
      · have he : centralAnnihilatorExp p t = 1 + padicValNat p m := by
          simp [centralAnnihilatorExp, hp2, hpm1, hval]
        rw [he]
        have h1pu : IsUnit (1 + (p : ℤ_[p])) := by
          refine padicInt_isUnit_of_not_dvd _ ?_
          intro hd
          have hmod : PadicInt.toZMod (1 + (p : ℤ_[p])) = 0 := by
            obtain ⟨y, hy⟩ := hd; rw [hy, map_mul, padicInt_toZMod_p, zero_mul]
          rw [map_add, map_one, padicInt_toZMod_p, add_zero] at hmod
          exact one_ne_zero hmod
        obtain ⟨u, c, huc⟩ := lte_padicInt (p := p) (r := 1) le_rfl (fun h => absurd h hp2) m hm (1 : ℤ_[p])
        have h1p : (1 + (p : ℤ_[p]) ^ 1 * 1) = (1 + (p : ℤ_[p])) := by simp
        have huc' : (((h1pu.unit ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) =
            (p : ℤ_[p]) ^ (1 + padicValNat p m) * ((u : ℤ_[p]) + (p : ℤ_[p]) * c) := by
          rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← h1p]
          simpa only [mul_one] using huc
        have hu2 : IsUnit ((u : ℤ_[p]) + (p : ℤ_[p]) * c) := by
          refine padicInt_isUnit_of_not_dvd _ ?_
          intro hd
          have hmod : PadicInt.toZMod ((u : ℤ_[p]) + (p : ℤ_[p]) * c) = 0 := by
            obtain ⟨y, hy⟩ := hd; rw [hy, map_mul, padicInt_toZMod_p, zero_mul]
          rw [map_add, map_mul, padicInt_toZMod_p, zero_mul, add_zero] at hmod
          exact (Units.map PadicInt.toZMod.toMonoidHom u).isUnit.ne_zero hmod
        exact ⟨h1pu.unit, hu2.unit, by simpa using huc'⟩
      · have hpm1m : ¬ ((p - 1) ∣ m) := fun h => hpm1 (Int.ofNat_dvd_left.mpr h)
        have he : centralAnnihilatorExp p t = 0 := by simp [centralAnnihilatorExp, hp2, hpm1]
        rw [he, pow_zero]
        -- Pick a generator of `(ZMod p)ˣ` and lift to `ℤ_[p]ˣ`.
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp]
        have hne1 : g ^ m ≠ 1 := by
          intro h1
          exact hpm1m (hord ▸ orderOf_dvd_of_pow_eq_one h1)
        let z0 : ℤ_[p] := ((g : ZMod p).val : ℤ_[p])
        have hz0 : PadicInt.toZMod z0 = (g : ZMod p) := by
          simp [z0]
        have hzu : IsUnit z0 := by
          refine padicInt_isUnit_of_not_dvd z0 ?_
          intro hd
          have hmod : PadicInt.toZMod z0 = 0 := by
            obtain ⟨y, hy⟩ := hd; rw [hy, map_mul, padicInt_toZMod_p, zero_mul]
          rw [hz0] at hmod
          exact g.isUnit.ne_zero hmod
        have hsub : IsUnit ((((hzu.unit ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)) := by
          refine padicInt_isUnit_of_not_dvd _ ?_
          intro hd
          have hmod : PadicInt.toZMod ((((hzu.unit ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1)) = 0 := by
            obtain ⟨y, hy⟩ := hd; rw [hy, map_mul, padicInt_toZMod_p, zero_mul]
          rw [map_sub, map_one, Units.val_pow_eq_pow_val, map_pow] at hmod
          change (PadicInt.toZMod z0) ^ m - 1 = 0 at hmod
          rw [hz0, sub_eq_zero] at hmod
          exact hne1 (Units.ext (by simpa using hmod))
        exact ⟨hzu.unit, hsub.unit, by simp⟩
  have hOpt : ∀ z : ℤ_[p]ˣ,
      (p : ℤ_[p]) ^ centralAnnihilatorExp p t ∣ (((z ^ (-t) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
    intro z
    obtain ⟨w, hw⟩ := zpow_neg_sub_one_eq_unit_mul_natAbs z t
    rw [hw]
    refine dvd_mul_of_dvd_right ?_ _
    by_cases hp2 : p = 2
    · subst hp2
      by_cases h2 : (2 : ℤ) ∣ t
      · have h2m : 2 ∣ m := Int.ofNat_dvd_left.mp h2
        obtain ⟨q, hq⟩ := h2m
        have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hm)
        have he : centralAnnihilatorExp 2 t = 3 + padicValNat 2 q := by
          simp only [centralAnnihilatorExp, ↓reduceIte, h2, hval, hq]
          rw [padicValNat.mul (by decide) hq0, padicValNat.self (by decide)]
          omega
        rw [he]
        obtain ⟨a, ha⟩ := padicInt_two_sq_sub_one_dvd_eight z
        have hsq : ((z ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) = 1 + (2 : ℤ_[2]) ^ 3 * a := by
          linear_combination ha
        obtain ⟨u, c, huc⟩ := lte_padicInt (p := 2) (r := 3) (by decide) (fun _ => by decide) q hq0 a
        refine ⟨(u : ℤ_[2]) * a + (2 : ℤ_[2]) * c, ?_⟩
        change (((z ^ m : ℤ_[2]ˣ) : ℤ_[2]) - 1) = _
        rw [hq, Units.val_pow_eq_pow_val, pow_mul, ← Units.val_pow_eq_pow_val, hsq]
        simpa only [Nat.cast_ofNat] using huc
      · have he : centralAnnihilatorExp 2 t = 1 := by simp [centralAnnihilatorExp, h2]
        rw [he, pow_one]
        have h1 := padicInt_unit_sub_one_dvd_p (p := 2) (z ^ m)
        simpa using h1
    · by_cases hpm1 : ((p - 1 : ℕ) : ℤ) ∣ t
      · have hpm1m : (p - 1) ∣ m := Int.ofNat_dvd_left.mp hpm1
        obtain ⟨q, hq⟩ := hpm1m
        have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hm)
        have hndvd : ¬ p ∣ (p - 1) := by
          intro h
          have hp2' := hp.two_le
          have hle := Nat.le_of_dvd (by omega) h
          omega
        have he : centralAnnihilatorExp p t = 1 + padicValNat p q := by
          simp only [centralAnnihilatorExp, hp2, ↓reduceIte, hpm1, hval, hq]
          rw [padicValNat.mul (by have := hp.two_le; omega) hq0,
            padicValNat.eq_zero_of_not_dvd hndvd, zero_add]
        rw [he]
        obtain ⟨a, ha⟩ := padicInt_unit_sub_one_dvd_p z
        have hpow : ((z ^ (p - 1) : ℤ_[p]ˣ) : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ 1 * a := by
          rw [pow_one]; linear_combination ha
        obtain ⟨u, c, huc⟩ := lte_padicInt (p := p) (r := 1) le_rfl (fun h => absurd h hp2) q hq0 a
        refine ⟨(u : ℤ_[p]) * a + (p : ℤ_[p]) * c, ?_⟩
        change (((z ^ m : ℤ_[p]ˣ) : ℤ_[p]) - 1) = _
        rw [hq, Units.val_pow_eq_pow_val, pow_mul, ← Units.val_pow_eq_pow_val, hpow, huc]
      · have he : centralAnnihilatorExp p t = 0 := by simp [centralAnnihilatorExp, hp2, hpm1]
        rw [he, pow_zero]
        exact one_dvd _
  refine ⟨hAchieve, hOpt, ?_⟩
  intro H _ _ hKill
  obtain ⟨z, u, hzu⟩ := hAchieve
  have hPowKill : ∀ x : H, (p ^ centralAnnihilatorExp p t : ℕ) • x = 0 := by
    intro x
    have h1 := hKill z x
    rw [hzu, mul_comm, mul_smul] at h1
    have h2 : ((p : ℤ_[p]) ^ centralAnnihilatorExp p t) • x = 0 := by
      have h3 := congrArg (fun y : H => ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y) h1
      rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_zero] at h3
      exact h3
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h2
    exact h2
  refine ⟨hPowKill, ?_, ?_⟩
  · intro hp2 hpm1
    have he : centralAnnihilatorExp p t = 0 := by
      have hpne2 : p ≠ 2 := by omega
      simp [centralAnnihilatorExp, hpne2, hpm1]
    refine ⟨fun x y => ?_⟩
    have hx := hPowKill x
    have hy := hPowKill y
    rw [he, pow_zero, one_nsmul] at hx hy
    rw [hx, hy]
  · intro hFin
    set e := centralAnnihilatorExp p t
    have hPGroup : IsPGroup p (Multiplicative H) := by
      intro x
      refine ⟨e, ?_⟩
      change (p ^ e : ℕ) • (Multiplicative.toAdd x) = 0
      exact hPowKill (Multiplicative.toAdd x)
    have hFinite : Finite H := by
      obtain ⟨s, hs⟩ := hFin.fg_top
      -- Every element of `H` is a `ℤ_[p]`-linear combination of `s`, depending only on `toZModPow e`.
      let liftZMod : ZMod (p ^ e) → ℤ_[p] := fun c => (c.val : ℤ_[p])
      let Φ : (s → ZMod (p ^ e)) → H := fun f => ∑ i : s, liftZMod (f i) • (i : H)
      have hSurj : Function.Surjective Φ := by
        intro x
        have hx : x ∈ Submodule.span ℤ_[p] (s : Set H) := hs ▸ Submodule.mem_top
        rw [Submodule.mem_span_finset] at hx
        obtain ⟨c, _, hc⟩ := hx
        refine ⟨fun i => PadicInt.toZModPow e (c i.1), ?_⟩
        rw [← hc]
        simp only [Φ]
        rw [← Finset.sum_attach s (fun i => c i • i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdiff : ((p : ℤ_[p]) ^ e) ∣ (liftZMod (PadicInt.toZModPow e (c i.1)) - c i.1) := by
          have hmod : PadicInt.toZModPow e (liftZMod (PadicInt.toZModPow e (c i.1)) - c i.1) = 0 := by
            rw [map_sub]
            simp [liftZMod]
          have hmem : (liftZMod (PadicInt.toZModPow e (c i.1)) - c i.1) ∈ Ideal.span {((p : ℤ_[p]) ^ e)} := by
            rw [← PadicInt.ker_toZModPow (p := p) e]
            exact hmod
          exact Ideal.mem_span_singleton.mp hmem
        obtain ⟨q, hq⟩ := hdiff
        have hzero : (liftZMod (PadicInt.toZModPow e (c i.1)) - c i.1) • (i : H) = 0 := by
          rw [hq, mul_comm, mul_smul]
          have hpk : ((p : ℤ_[p]) ^ e) • (i : H) = 0 := by
            rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
            exact hPowKill (i : H)
          rw [hpk, smul_zero]
        rw [sub_smul, sub_eq_zero] at hzero
        exact hzero
      have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      exact Finite.of_surjective Φ hSurj
    exact ⟨hFinite, hPGroup⟩

end HopkinsExoticPicard
