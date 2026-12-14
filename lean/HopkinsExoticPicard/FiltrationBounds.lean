/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import HopkinsExoticPicard.Core

/-!
# Filtered `p`-Group Bounds and Large-Prime Vanishing Thresholds

Unconditional pure-Mathlib proof of
`HopkinsExoticPicard.filtered_pgroup_bounds_and_large_prime_vanishing`
(Section 5.3 and Theorem 1.2(1),(2),(4)).
-/

@[expose] public section

namespace HopkinsExoticPicard

section PGroupHelpers

private lemma isFiniteAbelianPGroup_of_subsingleton (p : ℕ) (H : Type*) [AddCommGroup H]
    [Subsingleton H] : IsFiniteAbelianPGroup p H := by
  refine ⟨Finite.of_subsingleton, ?_⟩
  intro x
  exact ⟨0, Subsingleton.elim _ _⟩

private lemma isFiniteAbelianPGroup_of_addEquiv (p : ℕ) {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (hA : IsFiniteAbelianPGroup p A) : IsFiniteAbelianPGroup p B := by
  have : Finite A := hA.1
  refine ⟨Finite.of_equiv A e.toEquiv, ?_⟩
  intro y
  rcases hA.2 (Multiplicative.ofAdd (e.symm (Multiplicative.toAdd y))) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : (p ^ k : ℕ) • e.symm (Multiplicative.toAdd y) = 0 := by
    simpa [← ofAdd_nsmul] using hk
  have h2 : (p ^ k : ℕ) • Multiplicative.toAdd y = 0 := by
    have := congrArg e h1
    simpa [map_nsmul] using this
  change Multiplicative.ofAdd ((p ^ k : ℕ) • Multiplicative.toAdd y) = Multiplicative.ofAdd 0
  rw [h2]

private lemma isFiniteAbelianPGroup_extension (p : ℕ) {B : Type*} [AddCommGroup B]
    (H : AddSubgroup B)
    (hH : IsFiniteAbelianPGroup p H)
    (hQ : IsFiniteAbelianPGroup p (B ⧸ H)) :
    IsFiniteAbelianPGroup p B := by
  have : Finite H := hH.1
  have : Finite (B ⧸ H) := hQ.1
  let q := QuotientAddGroup.mk' H
  have hq_surj : Function.Surjective q := QuotientAddGroup.mk'_surjective H
  let sec : (B ⧸ H) → B := fun c => Classical.choose (hq_surj c)
  have hsec : ∀ c, q (sec c) = c := fun c => Classical.choose_spec (hq_surj c)
  have hdiff : ∀ b : B, b - sec (q b) ∈ H := fun b => by
    have h0 : q (b - sec (q b)) = 0 := by rw [map_sub, hsec, sub_self]
    exact (QuotientAddGroup.eq_zero_iff (b - sec (q b))).mp h0
  let e : B ≃ H × (B ⧸ H) :=
    { toFun := fun b => (⟨b - sec (q b), hdiff b⟩, q b)
      invFun := fun p => p.1.1 + sec p.2
      left_inv := fun b => by simp
      right_inv := fun ⟨⟨h, hh⟩, c⟩ => by
        have hqh : q h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
        have hqc : q (h + sec c) = c := by rw [map_add, hqh, zero_add, hsec]
        ext
        · dsimp only
          rw [hqc]
          abel
        · exact hqc }
  refine ⟨Finite.of_equiv (H × (B ⧸ H)) e.symm, ?_⟩
  intro x
  let b : B := Multiplicative.toAdd x
  rcases hQ.2 (Multiplicative.ofAdd (q b)) with ⟨a, ha⟩
  have hqa : (p ^ a : ℕ) • q b = 0 := by
    simpa [← ofAdd_nsmul] using ha
  have hmem : (p ^ a : ℕ) • b ∈ H := by
    have : q ((p ^ a : ℕ) • b) = 0 := by rw [map_nsmul, hqa]
    exact (QuotientAddGroup.eq_zero_iff _).mp this
  rcases hH.2 (Multiplicative.ofAdd ⟨(p ^ a : ℕ) • b, hmem⟩) with ⟨c, hc⟩
  have hca : (p ^ c : ℕ) • (⟨(p ^ a : ℕ) • b, hmem⟩ : H) = 0 := by
    simpa [← ofAdd_nsmul] using hc
  have hca_val : (p ^ (c + a) : ℕ) • b = 0 := by
    have hval := congrArg Subtype.val hca
    change (p ^ c : ℕ) • ((p ^ a : ℕ) • b) = 0 at hval
    rw [← mul_nsmul, mul_comm, ← pow_add] at hval
    exact hval
  refine ⟨c + a, ?_⟩
  change Multiplicative.ofAdd ((p ^ (c + a) : ℕ) • b) = Multiplicative.ofAdd 0
  rw [hca_val]

private lemma card_exponentIndexSet_le (p S₀ k : ℕ) (hp : Nat.Prime p) :
    (exponentIndexSet p S₀ k).card ≤ filtrationLengthBound p S₀ k := by
  unfold exponentIndexSet filtrationLengthBound
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte, true_or, Finset.filter_true]
    rw [Nat.card_Icc]
    omega
  · simp only [hp2, ↓reduceIte, false_or]
    have hp1 : 0 < p - 1 := by
      have := hp.two_le
      omega
    let m := (S₀ - k - 1) / (2 * (p - 1))
    have hsub : ((Finset.Icc 1 ((S₀ - k - 1) / 2)).filter fun t => (p - 1) ∣ t) ⊆
        (Finset.Icc 1 m).image (fun q => (p - 1) * q) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      rcases ht with ⟨⟨ht1, ht2⟩, ⟨q, rfl⟩⟩
      rw [Finset.mem_image]
      refine ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have : q = 0 := by omega
        subst this
        omega
      · dsimp only [m]
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * (p - 1))]
        have h2 : (p - 1) * q * 2 ≤ S₀ - k - 1 := by
          have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp ht2
          omega
        linarith
    calc
      ((Finset.Icc 1 ((S₀ - k - 1) / 2)).filter fun t => (p - 1) ∣ t).card
          ≤ ((Finset.Icc 1 m).image (fun q => (p - 1) * q)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 m).card := Finset.card_image_le
      _ = m := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel m 1

private lemma filtered_step_induction (p : ℕ) [Fact p.Prime] (k S₀ : ℕ)
    (K : Type) [AddCommGroup K] (Φ : DescendingFiltration K)
    (hk : 1 ≤ k) (hbot : Φ.F S₀ = ⊥)
    (hodd : ∀ s : ℕ, k + 1 ≤ s → s < S₀ → Odd (s - k) → Subsingleton (Φ.gr s))
    (heven : ∀ s t : ℕ, k + 1 ≤ s → s < S₀ → s - k = 2 * t →
      IsFiniteAbelianPGroup p (Φ.gr s) ∧
      (∀ x : Φ.gr s, (p ^ centralAnnihilatorExp p (t : ℤ) : ℕ) • x = 0) ∧
      (p > 2 → ¬ ((p - 1) ∣ t) → Subsingleton (Φ.gr s))) :
    ∀ d : ℕ, d ≤ S₀ - (k + 1) →
      let s := S₀ - d
      IsFiniteAbelianPGroup p (Φ.F s) ∧
      ∀ x : Φ.F s,
        (∏ t ∈ (exponentIndexSet p S₀ k).filter (fun t => s ≤ k + 2 * t),
          p ^ centralAnnihilatorExp p (t : ℤ)) • x.1 = 0 := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have hsub : Subsingleton (Φ.F S₀) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : a.1 = 0 := AddSubgroup.mem_bot.mp (hbot ▸ a.2)
      have hb : b.1 = 0 := AddSubgroup.mem_bot.mp (hbot ▸ b.2)
      exact ha.trans hb.symm
    refine ⟨isFiniteAbelianPGroup_of_subsingleton p (Φ.F S₀), fun x => ?_⟩
    have hx : x.1 = 0 := AddSubgroup.mem_bot.mp (hbot ▸ x.2)
    rw [hx, smul_zero]
  | succ d ih =>
    intro hd
    have hih := ih (by omega)
    set s := S₀ - (d + 1)
    have hs_ge : k + 1 ≤ s := by omega
    have hs_lt : s < S₀ := by omega
    have hs_succ : s + 1 = S₀ - d := by omega
    rw [← hs_succ] at hih
    rcases hih with ⟨hpg_next, hexp_next⟩
    set H : AddSubgroup (Φ.F s) := (Φ.F (s + 1)).comap (Φ.F s).subtype
    have hH_equiv : H ≃+ Φ.F (s + 1) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, Φ.antitone s y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have hH_pg : IsFiniteAbelianPGroup p H :=
      isFiniteAbelianPGroup_of_addEquiv p hH_equiv.symm hpg_next
    have hgr_pg : IsFiniteAbelianPGroup p (Φ.gr s) := by
      rcases Nat.even_or_odd (s - k) with ⟨t, ht⟩ | hodd_s
      · have h2t : s - k = 2 * t := by omega
        exact (heven s t hs_ge hs_lt h2t).1
      · have : Subsingleton (Φ.gr s) := hodd s hs_ge hs_lt hodd_s
        exact isFiniteAbelianPGroup_of_subsingleton p (Φ.gr s)
    refine ⟨isFiniteAbelianPGroup_extension p H hH_pg hgr_pg, ?_⟩
    set Fs := (exponentIndexSet p S₀ k).filter (fun t => s ≤ k + 2 * t)
    set Fs1 := (exponentIndexSet p S₀ k).filter (fun t => s + 1 ≤ k + 2 * t)
    have hFs1_sub : Fs1 ⊆ Fs := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, by omega⟩
    by_cases hsub : Subsingleton (Φ.gr s)
    · intro x
      have hx_in_next : x.1 ∈ Φ.F (s + 1) := by
        have hq0 : QuotientAddGroup.mk' H x = 0 := Subsingleton.elim _ _
        exact (QuotientAddGroup.eq_zero_iff x).mp hq0
      obtain ⟨m, hm⟩ := Finset.prod_dvd_prod_of_subset Fs1 Fs
        (fun t => p ^ centralAnnihilatorExp p (t : ℤ)) hFs1_sub
      rw [hm, mul_nsmul, hexp_next ⟨x.1, hx_in_next⟩, smul_zero]
    · rcases Nat.even_or_odd (s - k) with ⟨t, ht⟩ | hodd_s
      · have h2t : s - k = 2 * t := by omega
        have hev := heven s t hs_ge hs_lt h2t
        have ht_ge1 : 1 ≤ t := by omega
        have ht_le : t ≤ (S₀ - k - 1) / 2 := by omega
        have ht_cond : p = 2 ∨ (p - 1) ∣ t := by
          by_cases hp2 : p = 2
          · exact Or.inl hp2
          · right
            have hp_gt2 : p > 2 := by
              have := (Fact.out : Nat.Prime p).two_le
              omega
            by_contra hndiv
            exact hsub (hev.2.2 hp_gt2 hndiv)
        have ht_mem : t ∈ exponentIndexSet p S₀ k := by
          unfold exponentIndexSet
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨ht_ge1, ht_le⟩, ht_cond⟩
        have ht_eq : s = k + 2 * t := by omega
        have hFs_eq : Fs = insert t Fs1 := by
          ext u
          simp only [Fs, Fs1, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hu, hle⟩
            by_cases heq : u = t
            · exact Or.inl heq
            · exact Or.inr ⟨hu, by omega⟩
          · rintro (rfl | ⟨hu, hle⟩)
            · exact ⟨ht_mem, by omega⟩
            · exact ⟨hu, by omega⟩
        have ht_not_mem : t ∉ Fs1 := by
          simp only [Fs1, Finset.mem_filter]
          rintro ⟨_, hle⟩
          omega
        intro x
        rw [hFs_eq, Finset.prod_insert ht_not_mem, mul_nsmul]
        have hx_kill : QuotientAddGroup.mk' H ((p ^ centralAnnihilatorExp p (t : ℤ) : ℕ) • x) = 0 := by
          rw [map_nsmul]
          exact hev.2.1 (QuotientAddGroup.mk' H x)
        have hx_in_next : ((p ^ centralAnnihilatorExp p (t : ℤ) : ℕ) • x) ∈ H :=
          (QuotientAddGroup.eq_zero_iff ((p ^ centralAnnihilatorExp p (t : ℤ) : ℕ) • x)).mp hx_kill
        exact hexp_next ⟨((p ^ centralAnnihilatorExp p (t : ℤ) : ℕ) • x).1, hx_in_next⟩
      · exact absurd (hodd s hs_ge hs_lt hodd_s) hsub

end PGroupHelpers

/-- Section 5.3 & Theorem 1.2(1),(2),(4) (Filtered `p`-Group Bounds `L_{n,p}(k)`, `M_{n,p}(k)`,
and Large-Prime Vanishing Thresholds). -/
theorem filtered_pgroup_bounds_and_large_prime_vanishing :
    (∀ (p : ℕ) [Fact p.Prime] (k S₀ : ℕ) (K : Type) [AddCommGroup K]
      (Φ : DescendingFiltration K),
      1 ≤ k → Φ.F (k + 1) = ⊤ → Φ.F S₀ = ⊥ →
      (∀ s : ℕ, k + 1 ≤ s → s < S₀ → Odd (s - k) → Subsingleton (Φ.gr s)) →
      (∀ s t : ℕ, k + 1 ≤ s → s < S₀ → s - k = 2 * t →
        IsFiniteAbelianPGroup p (Φ.gr s) ∧
        (∀ x : Φ.gr s, (p ^ centralAnnihilatorExp p (t : ℤ) : ℕ) • x = 0) ∧
        (p > 2 → ¬ ((p - 1) ∣ t) → Subsingleton (Φ.gr s))) →
      IsFiniteAbelianPGroup p K ∧
      (Nat.card { s : ℕ // k + 1 ≤ s ∧ s < S₀ ∧ Nontrivial (Φ.gr s) } ≤
        filtrationLengthBound p S₀ k) ∧
      (∀ x : K, exponentBound p S₀ k • x = 0)) ∧
    (∀ (p n k : ℕ), Nat.Prime p → 1 ≤ n → 1 ≤ k →
      n + 1 < p → (n : ℤ) ^ 2 - (k : ℤ) < 2 * (p : ℤ) - 2 →
      let S₀ := filtrationCutoff (n ^ 2 + 1) k 2
      filtrationLengthBound p S₀ k = 0 ∧ exponentBound p S₀ k = 1) ∧
    (∀ (p n : ℕ), 1 ≤ n →
      ((n + 1 < p ∧ (n : ℤ) ^ 2 - 1 < 2 * (p : ℤ) - 2) ↔
        max ((n : ℤ) ^ 2 - 1) (2 * (n : ℤ)) < 2 * (p : ℤ) - 2) ∧
      ((n + 1 < p ∧ (n : ℤ) ^ 2 - 2 < 2 * (p : ℤ) - 2) ↔
        max ((n : ℤ) ^ 2 - 2) (2 * (n : ℤ)) < 2 * (p : ℤ) - 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Filtered `p`-group finiteness, length bound `L`, and exponent bound `M`
    intro p _ k S₀ K _ Φ hk htop hbot hodd heven
    have hp : Nat.Prime p := Fact.out
    have hcard : Nat.card { s : ℕ // k + 1 ≤ s ∧ s < S₀ ∧ Nontrivial (Φ.gr s) } ≤
        filtrationLengthBound p S₀ k := by
      let f : { s : ℕ // k + 1 ≤ s ∧ s < S₀ ∧ Nontrivial (Φ.gr s) } → exponentIndexSet p S₀ k :=
        fun s =>
          ⟨(s.1 - k) / 2, by
            rcases s.2 with ⟨hs1, hs2, hnt⟩
            rcases Nat.even_or_odd (s.1 - k) with ⟨t, ht⟩ | hodd_s
            · have h2t : s.1 - k = 2 * t := by omega
              have hdiv2 : (s.1 - k) / 2 = t := by omega
              rw [hdiv2]
              unfold exponentIndexSet
              rw [Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              by_cases hp2 : p = 2
              · exact Or.inl hp2
              · right
                have hp_gt2 : p > 2 := by have := hp.two_le; omega
                by_contra hndiv
                have hsub_s := (heven s.1 t hs1 hs2 h2t).2.2 hp_gt2 hndiv
                exact not_subsingleton_iff_nontrivial.mpr hnt hsub_s
            · exact False.elim (not_subsingleton_iff_nontrivial.mpr hnt (hodd s.1 hs1 hs2 hodd_s))⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have hval : (a.1 - k) / 2 = (b.1 - k) / 2 := congrArg Subtype.val hab
        have ha_even : Even (a.1 - k) := by
          rcases Nat.even_or_odd (a.1 - k) with h | h
          · exact h
          · exact absurd (hodd a.1 a.2.1 a.2.2.1 h) (not_subsingleton_iff_nontrivial.mpr a.2.2.2)
        have hb_even : Even (b.1 - k) := by
          rcases Nat.even_or_odd (b.1 - k) with h | h
          · exact h
          · exact absurd (hodd b.1 b.2.1 b.2.2.1 h) (not_subsingleton_iff_nontrivial.mpr b.2.2.2)
        rcases ha_even with ⟨ta, hta⟩
        rcases hb_even with ⟨tb, htb⟩
        exact Subtype.ext (by omega)
      have h1 : Nat.card { s : ℕ // k + 1 ≤ s ∧ s < S₀ ∧ Nontrivial (Φ.gr s) } ≤
          Nat.card (exponentIndexSet p S₀ k) :=
        Nat.card_le_card_of_injective f hf_inj
      have h2 : Nat.card (exponentIndexSet p S₀ k) = (exponentIndexSet p S₀ k).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact le_trans (h2 ▸ h1) (card_exponentIndexSet_le p S₀ k hp)
    by_cases hle : S₀ ≤ k + 1
    · have hmono : ∀ a b, a ≤ b → Φ.F b ≤ Φ.F a := fun a b hab => by
        have hanti : Antitone Φ.F := antitone_nat_of_succ_le Φ.antitone
        exact hanti hab
      have htop_le_bot : (⊤ : AddSubgroup K) ≤ ⊥ := by
        rw [← htop, ← hbot]
        exact hmono S₀ (k + 1) hle
      have hsub : Subsingleton K := by
        refine ⟨fun a b => ?_⟩
        have ha : a = 0 := AddSubgroup.mem_bot.mp (htop_le_bot (AddSubgroup.mem_top a))
        have hb : b = 0 := AddSubgroup.mem_bot.mp (htop_le_bot (AddSubgroup.mem_top b))
        exact ha.trans hb.symm
      exact ⟨isFiniteAbelianPGroup_of_subsingleton p K, hcard, fun x => Subsingleton.elim _ _⟩
    · have hstep := filtered_step_induction p k S₀ K Φ hk hbot hodd heven (S₀ - (k + 1)) (le_refl _)
      have hsub_eq : S₀ - (S₀ - (k + 1)) = k + 1 := by omega
      rw [hsub_eq] at hstep
      rcases hstep with ⟨hpg_top, hexp_top⟩
      let htop_equiv : Φ.F (k + 1) ≃+ K :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, htop.symm ▸ AddSubgroup.mem_top x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }
      refine ⟨isFiniteAbelianPGroup_of_addEquiv p htop_equiv hpg_top, hcard, ?_⟩
      have hfilt_eq : (exponentIndexSet p S₀ k).filter (fun t => k + 1 ≤ k + 2 * t) =
          exponentIndexSet p S₀ k := by
        rw [Finset.filter_eq_self]
        intro t ht
        unfold exponentIndexSet at ht
        rw [Finset.mem_filter, Finset.mem_Icc] at ht
        omega
      rw [hfilt_eq] at hexp_top
      intro x
      exact hexp_top ⟨x, htop.symm ▸ AddSubgroup.mem_top x⟩
  · -- Part 2: Large-prime vanishing `L = 0, M = 1`
    intro p n k hp hn hk hpn hquad
    dsimp only
    have hS0 : filtrationCutoff (n ^ 2 + 1) k 2 = max (n ^ 2 + 1) (k + 1) := by
      unfold filtrationCutoff causalThreshold cumulativeDrift
      simp
    rw [hS0]
    have hp2 : p ≠ 2 := by omega
    have hdiff : max (n ^ 2 + 1) (k + 1) - k - 1 < 2 * (p - 1) := by
      rcases le_or_gt (n ^ 2 + 1) (k + 1) with h | h
      · rw [max_eq_right h]
        omega
      · rw [max_eq_left h.le]
        have hsq : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
        omega
    constructor
    · unfold filtrationLengthBound
      simp only [hp2, ↓reduceIte]
      exact Nat.div_eq_of_lt hdiff
    · unfold exponentBound exponentIndexSet
      have hempty : ((Finset.Icc 1 ((max (n ^ 2 + 1) (k + 1) - k - 1) / 2)).filter
          fun t => p = 2 ∨ (p - 1) ∣ t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht
        rw [Finset.mem_Icc] at ht
        rintro (rfl | hdvd)
        · exact hp2 rfl
        · have hle := Nat.le_of_dvd (by omega : 0 < t) hdvd
          omega
      rw [hempty, Finset.prod_empty]
  · -- Part 3: Equivalent threshold inequalities
    intro p n hn
    constructor <;> constructor <;> intro h <;> omega

end HopkinsExoticPicard
