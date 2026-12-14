/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import HopkinsExoticPicard.Core

/-!
# Unit Group of a Finite Commutative `ℤ_p`-Algebra (Lemma 6.1 & Appendix A.2)

Unconditional pure-Mathlib proof of `unit_group_finite_zp_algebra`:
1. Exact PID structure splitting for any finitely generated `ℤ_p`-module `M ≃+ ℤ_p^d × T`
   with `T` finite and `d = dim_{ℚ_p}(ℚ_p ⊗_{ℤ_p} M)`;
2. `p`-adic completeness and Hausdorffness of every finitely generated `ℤ_p`-module;
3. Eq. (A.1) Hensel/Newton `p`-th power inclusion `1 + p q_0 A ⊆ (1 + q_0 A)^p` (with `q_0 = 4`
   for `p = 2` and `q_0 = p` for `p > 2`);
4. Scaled `p`-adic exponential isomorphism `expScaled : (A / A_tors, +) ≃* (1 + p q_0 (A / A_tors), *)`;
5. Full unit-group decomposition `Additive A^× ≃+ (Fin d → ℤ_p) × T` with `T` finite.
-/

@[expose] public section

namespace HopkinsExoticPicard

/-! ## Section 1: PID Structure Splitting and `p`-Adic Completeness of Finite `ℤ_p`-Modules -/

/-- Every nonzero element of `ℤ_[p]` is a `p`-power times a unit. -/
private lemma padicInt_eq_pow_mul_unit {p : ℕ} [Fact p.Prime] {c : ℤ_[p]} (hc : c ≠ 0) :
    ∃ (k : ℕ) (u : ℤ_[p]ˣ), c = (p : ℤ_[p]) ^ k * (u : ℤ_[p]) :=
  ⟨c.valuation, PadicInt.unitCoeff hc, by rw [mul_comm]; exact PadicInt.unitCoeff_spec hc⟩

/-- Every finitely generated torsion `ℤ_[p]`-module is killed by some `p^K` and is finite. -/
private lemma finite_zp_torsion_bounded {p : ℕ} [Fact p.Prime] {T : Type*}
    [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T]
    (hTors : ∀ x : T, ∃ c : ℤ_[p], c ≠ 0 ∧ c • x = 0) :
    (∃ K : ℕ, ∀ x : T, ((p : ℤ_[p]) ^ K) • x = 0) ∧ Finite T := by
  have hp : p.Prime := Fact.out
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite ℤ_[p] T).fg_top
  have hEach : ∀ x : T, ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • x = 0 := fun x => by
    obtain ⟨c, hc0, hcx⟩ := hTors x
    obtain ⟨k, u, rfl⟩ := padicInt_eq_pow_mul_unit hc0
    refine ⟨k, ?_⟩
    have h1 := congrArg (fun y : T => ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • y) hcx
    rw [mul_comm ((p : ℤ_[p]) ^ k), mul_smul, ← mul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul, smul_zero] at h1
    exact h1
  choose kf hkf using hEach
  set K : ℕ := s.sup kf
  have hKill : ∀ x : T, ((p : ℤ_[p]) ^ K) • x = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℤ_[p] (s : Set T) := hs ▸ Submodule.mem_top
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨c, _, rfl⟩ := hx
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hle : kf y ≤ K := Finset.le_sup hy
    rw [smul_comm, ← Nat.sub_add_cancel hle, pow_add, mul_smul, hkf y, smul_zero, smul_zero]
  have hFin : Finite T := by
    let liftZMod : ZMod (p ^ K) → ℤ_[p] := fun z => (z.val : ℤ_[p])
    let Φ : (s → ZMod (p ^ K)) → T := fun f => ∑ i : s, liftZMod (f i) • (i : T)
    have hSurj : Function.Surjective Φ := by
      intro x
      have hx : x ∈ Submodule.span ℤ_[p] (s : Set T) := hs ▸ Submodule.mem_top
      rw [Submodule.mem_span_finset] at hx
      obtain ⟨c, _, rfl⟩ := hx
      refine ⟨fun i => PadicInt.toZModPow K (c i.1), ?_⟩
      simp only [Φ]
      rw [← Finset.sum_attach s (fun i => c i • i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmod : PadicInt.toZModPow K (liftZMod (PadicInt.toZModPow K (c i.1)) - c i.1) = 0 := by
        rw [map_sub]; simp [liftZMod]
      have hmem : (liftZMod (PadicInt.toZModPow K (c i.1)) - c i.1) ∈
          Ideal.span {((p : ℤ_[p]) ^ K)} := by
        rw [← PadicInt.ker_toZModPow (p := p) K]; exact hmod
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have h0 : (liftZMod (PadicInt.toZModPow K (c i.1)) - c i.1) • (i : T) = 0 := by
        rw [hq, mul_comm, mul_smul, hKill, smul_zero]
      rw [sub_smul, sub_eq_zero] at h0
      exact h0
    have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
    exact Finite.of_surjective Φ hSurj
  exact ⟨⟨K, hKill⟩, hFin⟩

/-- Public PID decomposition for any finitely generated `ℤ_[p]`-module `M` (used for Lemma 6.1
and Theorem 1.5(3)): `M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) × T` where `T` is finite and killed by `p^K`,
and `d = dim_{ℚ_p}(ℚ_p ⊗_{ℤ_p} M)`. -/
lemma finite_zp_module_decomp {p : ℕ} [Fact p.Prime] (M : Type)
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] :
    ∃ (d K : ℕ) (T : Submodule ℤ_[p] M),
      Finite T ∧
      (∀ t : T, ((p : ℤ_[p]) ^ K) • t = 0) ∧
      d = Module.finrank ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] M) ∧
      Nonempty (M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) × T) := by
  let T : Submodule ℤ_[p] M := Submodule.torsion ℤ_[p] M
  have hTors : ∀ x : T, ∃ c : ℤ_[p], c ≠ 0 ∧ c • x = 0 := fun x => by
    obtain ⟨⟨c, hc⟩, hcx⟩ := x.2
    refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp hc, Subtype.ext ?_⟩
    simpa [Submonoid.smul_def] using hcx
  -- `M` is Noetherian over the PID `ℤ_[p]`, so `T` is finitely generated.
  have : IsNoetherian ℤ_[p] M := isNoetherian_of_isNoetherianRing_of_finite ℤ_[p] M
  have : Module.Finite ℤ_[p] T := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian T)
  obtain ⟨⟨K, hKill⟩, hTFin⟩ := finite_zp_torsion_bounded hTors
  -- `Q = M ⧸ T` is finitely generated and torsion-free over the PID `ℤ_[p]`, hence free!
  let Q := M ⧸ T
  have : Module.Finite ℤ_[p] Q := Module.Finite.of_surjective T.mkQ (Submodule.mkQ_surjective T)
  have hQTF : Module.IsTorsionFree ℤ_[p] Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c q hcq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      by_cases hc : c = 0
      · exact Or.inl hc
      · right
        rw [Submodule.Quotient.mk_eq_zero]
        have hx : c • x ∈ T := by
          rw [← Submodule.Quotient.mk_eq_zero (p := T)]
          exact hcq
        obtain ⟨⟨d, hd⟩, hdx⟩ := hx
        have hcd : d * c ∈ nonZeroDivisors ℤ_[p] :=
          mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hd) hc)
        refine ⟨⟨d * c, hcd⟩, ?_⟩
        change (d * c) • x = 0
        rw [mul_smul]
        simpa [Submonoid.smul_def] using hdx
  have : Module.Free ℤ_[p] Q := Module.free_of_finite_type_torsion_free'
  let d : ℕ := Module.finrank ℤ_[p] Q
  let b : Module.Basis (Fin d) ℤ_[p] Q := Module.finBasis ℤ_[p] Q
  -- Lift basis elements `b i` from `Q = M ⧸ T` to `M`.
  let liftB : Fin d → M := fun i => Classical.choose (Submodule.mkQ_surjective T (b i))
  have hliftB : ∀ i, T.mkQ (liftB i) = b i := fun i =>
    Classical.choose_spec (Submodule.mkQ_surjective T (b i))
  let σ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] M :=
    { toFun := fun v => ∑ i : Fin d, v i • liftB i
      map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul] }
  have hmkQσ : ∀ v : Fin d → ℤ_[p], b.repr (T.mkQ (σ v)) = Finsupp.equivFunOnFinite.symm v := by
    intro v
    refine Finsupp.ext fun j => ?_
    simp only [σ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hliftB,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Finsupp.finsetSum_apply]
    have hsum : (∑ i : Fin d, v i * if i = j then (1 : ℤ_[p]) else 0) = v j := by
      simp
    exact hsum
  let eSplit : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) × T :=
    { toFun := fun x =>
        let v : Fin d → ℤ_[p] := fun i => b.repr (T.mkQ x) i
        (v, ⟨x - σ v, by
          rw [← Submodule.Quotient.mk_eq_zero (p := T)]
          change T.mkQ (x - σ v) = 0
          rw [map_sub, sub_eq_zero]
          apply b.repr.injective
          rw [hmkQσ]
          ext i
          rfl⟩)
      invFun := fun p => σ p.1 + p.2.1
      left_inv := fun x => by dsimp; abel
      right_inv := fun ⟨v, t⟩ => by
        have ht0 : T.mkQ t.1 = 0 := (Submodule.Quotient.mk_eq_zero T).mpr t.2
        have hmk : T.mkQ (σ v + t.1) = T.mkQ (σ v) := by
          rw [map_add, ht0, add_zero]
        have hv : (fun i => b.repr (T.mkQ (σ v + t.1)) i) = v := by
          funext i; rw [hmk, hmkQσ]; rfl
        refine Prod.ext hv ?_
        apply Subtype.ext
        change (σ v + t.1) - σ (fun i => b.repr (T.mkQ (σ v + t.1)) i) = t.1
        rw [hv]
        abel
      map_add' := fun x y => by
        refine Prod.ext (by funext i; simp) ?_
        apply Subtype.ext
        change (x + y) - σ (fun i => b.repr (T.mkQ (x + y)) i) =
          (x - σ (fun i => b.repr (T.mkQ x) i)) + (y - σ (fun i => b.repr (T.mkQ y) i))
        have hfun : (fun i => b.repr (T.mkQ (x + y)) i) =
            (fun i => b.repr (T.mkQ x) i) + (fun i => b.repr (T.mkQ y) i) := by
          funext i; simp
        rw [hfun, map_add]
        abel
      map_smul' := fun r x => by
        refine Prod.ext (by funext i; simp) ?_
        apply Subtype.ext
        change r • x - σ (fun i => b.repr (T.mkQ (r • x)) i) =
          r • (x - σ (fun i => b.repr (T.mkQ x) i))
        have hfun : (fun i => b.repr (T.mkQ (r • x)) i) =
            r • (fun i => b.repr (T.mkQ x) i) := by
          funext i; simp
        rw [hfun, map_smul, smul_sub] }
  -- Compute `d = Module.finrank ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] M)` via explicit `ℚ_[p]`-linear equiv.
  have hp : p.Prime := Fact.out
  have hpKQ : ((p : ℚ_[p]) ^ K) ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero)
  let fwdBil : ℚ_[p] →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] (Fin d → ℚ_[p]) :=
    { toFun := fun q =>
        { toFun := fun x i => q * ((eSplit x).1 i : ℚ_[p])
          map_add' := fun x y => by ext i; simp [mul_add]
          map_smul' := fun r x => by ext i; simp [Algebra.smul_def]; ring }
      map_add' := fun q₁ q₂ => by ext x i; simp [add_mul]
      map_smul' := fun r q => by ext x i; simp [Algebra.smul_def]; ring }
  let fwdZ : TensorProduct ℤ_[p] ℚ_[p] M →ₗ[ℤ_[p]] (Fin d → ℚ_[p]) :=
    TensorProduct.lift fwdBil
  let fwd : TensorProduct ℤ_[p] ℚ_[p] M →ₗ[ℚ_[p]] (Fin d → ℚ_[p]) :=
    { toFun := fwdZ
      map_add' := fwdZ.map_add
      map_smul' := fun c z => by
        induction z using TensorProduct.inductionOn with
        | tmul q x =>
          change fwdZ ((c * q) ⊗ₜ[ℤ_[p]] x) = c • fwdZ (q ⊗ₜ[ℤ_[p]] x)
          ext i
          simp [fwdZ, fwdBil, mul_assoc]
        | add z₁ z₂ ih₁ ih₂ =>
          rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add] }
  let bwd : (Fin d → ℚ_[p]) →ₗ[ℚ_[p]] TensorProduct ℤ_[p] ℚ_[p] M :=
    { toFun := fun v => ∑ i : Fin d, (v i) ⊗ₜ[ℤ_[p]] (eSplit.symm (Pi.single i 1, 0))
      map_add' := fun v₁ v₂ => by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
        rfl }
  have hTorsZero : ∀ t : T, ∀ q : ℚ_[p], q ⊗ₜ[ℤ_[p]] (eSplit.symm (0, t)) = 0 := by
    intro t q
    have hKillM : ((p : ℤ_[p]) ^ K) • eSplit.symm (0, t) = 0 := by
      rw [← map_smul]
      have h0 : ((p : ℤ_[p]) ^ K) • ((0 : Fin d → ℤ_[p]), t) = 0 := by
        ext
        · simp
        · exact congrArg Subtype.val (hKill t)
      rw [h0, map_zero]
    have hqeq : q = (q * ((p : ℚ_[p]) ^ K)⁻¹) * (((p : ℤ_[p]) ^ K : ℤ_[p]) : ℚ_[p]) := by
      push_cast; field_simp [hpKQ]
    calc q ⊗ₜ[ℤ_[p]] eSplit.symm (0, t)
        = ((q * ((p : ℚ_[p]) ^ K)⁻¹) * (((p : ℤ_[p]) ^ K : ℤ_[p]) : ℚ_[p])) ⊗ₜ[ℤ_[p]] eSplit.symm (0, t) := by
            rw [← hqeq]
      _ = (q * ((p : ℚ_[p]) ^ K)⁻¹) ⊗ₜ[ℤ_[p]] (((p : ℤ_[p]) ^ K) • eSplit.symm (0, t)) := by
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
            rfl
      _ = 0 := by rw [hKillM, TensorProduct.tmul_zero]
  have hLeft : Function.LeftInverse bwd fwd := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      change ∑ i : Fin d, (q * ((eSplit x).1 i : ℚ_[p])) ⊗ₜ[ℤ_[p]] eSplit.symm (Pi.single i 1, 0) =
        q ⊗ₜ[ℤ_[p]] x
      have hxDecomp : x = (∑ i : Fin d, (eSplit x).1 i • eSplit.symm (Pi.single i 1, 0)) +
          eSplit.symm (0, (eSplit x).2) := by
        apply eSplit.injective
        rw [map_add, map_sum, eSplit.apply_symm_apply]
        simp_rw [map_smul, eSplit.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · funext j
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, add_zero]
        · simp [Prod.snd_sum]
      conv_rhs => rw [hxDecomp]
      rw [TensorProduct.tmul_add, hTorsZero, add_zero, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul]
      congr 1
      rw [Algebra.smul_def, mul_comm]
      rfl
    | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂]
  have hRight : Function.RightInverse bwd fwd := by
    intro v
    funext j
    simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
    change ∑ i : Fin d, v i * ((eSplit (eSplit.symm (Pi.single i 1, 0))).1 j : ℚ_[p]) = v j
    have hite : ∀ i : Fin d, v i * ((eSplit (eSplit.symm (Pi.single i 1, 0))).1 j : ℚ_[p]) =
        if i = j then v i else 0 := fun i => by
      rw [eSplit.apply_symm_apply]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h']
    rw [Finset.sum_congr rfl fun i _ => hite i]
    simp
  let eQ : TensorProduct ℤ_[p] ℚ_[p] M ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p]) :=
    LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hRight) (LinearMap.ext hLeft)
  have hd : d = Module.finrank ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] M) := by
    rw [eQ.finrank_eq, Module.finrank_fin_fun]
  exact ⟨d, K, T, hTFin, hKill, hd, ⟨eSplit⟩⟩

/-- Hausdorffness (`⋂ p^n M = 0`) for any finitely generated `ℤ_[p]`-module `M`. -/
private lemma padic_krull_zero {p : ℕ} [Fact p.Prime] {M : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    {x : M} (hx : ∀ n : ℕ, ∃ r : M, x = ((p : ℤ_[p]) ^ n) • r) : x = 0 := by
  obtain ⟨d, K, T, _, hKill, _, ⟨eSplit⟩⟩ := finite_zp_module_decomp (p := p) M
  apply eSplit.injective
  rw [map_zero]
  refine Prod.ext ?_ ?_
  · funext i
    change (eSplit x).1 i = 0
    have hnorm0 : ‖(eSplit x).1 i‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
      have htend : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
      refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
      obtain ⟨r, hr⟩ := hx n
      have hcoord : (eSplit x).1 i = (p : ℤ_[p]) ^ n * (eSplit r).1 i := by
        have := congrArg (fun z => (eSplit z).1 i) hr
        simpa [map_smul, smul_eq_mul] using this
      rw [hcoord, norm_mul, norm_pow, PadicInt.norm_p]
      calc ((p : ℝ)⁻¹) ^ n * ‖(eSplit r).1 i‖ ≤ ((p : ℝ)⁻¹) ^ n * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ n := mul_one _
    exact norm_eq_zero.mp hnorm0
  · obtain ⟨r, hr⟩ := hx K
    have ht : (eSplit x).2 = ((p : ℤ_[p]) ^ K) • (eSplit r).2 := by
      have := congrArg (fun z => (eSplit z).2) hr
      simpa [map_smul] using this
    exact ht.trans (hKill _)

/-- `p`-adic completeness of any finitely generated `ℤ_[p]`-module `M`. -/
private lemma padic_limit {p : ℕ} [Fact p.Prime] {M : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (s : ℕ → M) (hs : ∀ n : ℕ, ∃ r : M, s (n + 1) - s n = ((p : ℤ_[p]) ^ n) • r) :
    ∃ x : M, ∀ n : ℕ, ∃ r : M, x - s n = ((p : ℤ_[p]) ^ n) • r := by
  have hp : p.Prime := Fact.out
  obtain ⟨d, K, T, _, hKill, _, ⟨eSplit⟩⟩ := finite_zp_module_decomp (p := p) M
  -- Telescoping helper: for `n ≤ m`, `s m - s n` is divisible by `p^n`.
  have hDiff : ∀ {n m : ℕ}, n ≤ m → ∃ r : M, s m - s n = ((p : ℤ_[p]) ^ n) • r := by
    intro n m hnm
    induction hnm with
    | refl => exact ⟨0, by simp⟩
    | @step m hnm ih =>
      obtain ⟨r₁, hr₁⟩ := ih
      obtain ⟨r₂, hr₂⟩ := hs m
      refine ⟨r₁ + ((p : ℤ_[p]) ^ (m - n)) • r₂, ?_⟩
      calc s (m + 1) - s n
          = (s m - s n) + (s (m + 1) - s m) := by abel
        _ = ((p : ℤ_[p]) ^ n) • r₁ + ((p : ℤ_[p]) ^ m) • r₂ := by rw [hr₁, hr₂]
        _ = ((p : ℤ_[p]) ^ n) • (r₁ + ((p : ℤ_[p]) ^ (m - n)) • r₂) := by
            rw [smul_add, ← mul_smul, ← pow_add, Nat.add_sub_of_le hnm]
  -- Coordinatewise Cauchy sequences in `ℤ_[p]`!
  have hCau : ∀ i : Fin d, CauchySeq (fun n => (eSplit (s n)).1 i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
    have htend : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hmn : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨r, hr⟩ := hDiff hmn
    have hcoord : (eSplit (s m)).1 i - (eSplit (s n)).1 i = (p : ℤ_[p]) ^ n * (eSplit r).1 i := by
      have := congrArg (fun z => (eSplit z).1 i) hr
      simpa [map_sub, map_smul, smul_eq_mul] using this
    rw [dist_eq_norm, hcoord, norm_mul, norm_pow, PadicInt.norm_p]
    have h1 : ((p : ℝ)⁻¹) ^ n * ‖(eSplit r).1 i‖ ≤ ((p : ℝ)⁻¹) ^ n := by
      calc ((p : ℝ)⁻¹) ^ n * ‖(eSplit r).1 i‖ ≤ ((p : ℝ)⁻¹) ^ n * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ n := mul_one _
    have h2 : ((p : ℝ)⁻¹) ^ n < ε := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    exact lt_of_le_of_lt h1 h2
  -- Extract limits in `ℤ_[p]` for each coordinate `i : Fin d`.
  have hLim : ∀ i : Fin d, ∃ L : ℤ_[p], Filter.Tendsto (fun n => (eSplit (s n)).1 i) Filter.atTop (nhds L) :=
    fun i => cauchySeq_tendsto_of_complete (hCau i)
  choose L hL using hLim
  -- Torsion coordinate is constant for `n ≥ K`.
  have hTorsConst : ∀ m : ℕ, K ≤ m → (eSplit (s m)).2 = (eSplit (s K)).2 := by
    intro m hm
    obtain ⟨r, hr⟩ := hDiff hm
    have hsub : (eSplit (s m)).2 - (eSplit (s K)).2 = ((p : ℤ_[p]) ^ K) • (eSplit r).2 := by
      have := congrArg (fun z => (eSplit z).2) hr
      simpa [map_sub, map_smul] using this
    rw [hKill, sub_eq_zero] at hsub
    exact hsub
  let x : M := eSplit.symm (L, (eSplit (s K)).2)
  refine ⟨x, fun n => ?_⟩
  -- For each `i : Fin d`, `(p : ℤ_[p]) ^ n ∣ L i - (eSplit (s n)).1 i`.
  have hFreeDiv : ∀ i : Fin d, ∃ c : ℤ_[p], L i - (eSplit (s n)).1 i = (p : ℤ_[p]) ^ n * c := by
    intro i
    have hNorm : ‖L i - (eSplit (s n)).1 i‖ ≤ ((p : ℝ)⁻¹) ^ n := by
      have ht : Filter.Tendsto (fun m => ‖(eSplit (s m)).1 i - (eSplit (s n)).1 i‖)
          Filter.atTop (nhds ‖L i - (eSplit (s n)).1 i‖) :=
        ((hL i).sub tendsto_const_nhds).norm
      refine le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
      obtain ⟨r, hr⟩ := hDiff hm
      have hcoord : (eSplit (s m)).1 i - (eSplit (s n)).1 i = (p : ℤ_[p]) ^ n * (eSplit r).1 i := by
        have := congrArg (fun z => (eSplit z).1 i) hr
        simpa [map_sub, map_smul, smul_eq_mul] using this
      rw [hcoord, norm_mul, norm_pow, PadicInt.norm_p]
      calc ((p : ℝ)⁻¹) ^ n * ‖(eSplit r).1 i‖ ≤ ((p : ℝ)⁻¹) ^ n * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ n := mul_one _
    -- Convert `‖z‖ ≤ (p⁻¹)^n` to `(p : ℤ_[p]) ^ n ∣ z`.
    by_cases hz : L i - (eSplit (s n)).1 i = 0
    · exact ⟨0, by rw [hz, mul_zero]⟩
    · obtain ⟨k, u, hku⟩ := padicInt_eq_pow_mul_unit hz
      have hkn : n ≤ k := by
        rw [hku, norm_mul, norm_pow, PadicInt.norm_p, PadicInt.norm_units, mul_one] at hNorm
        have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
        by_contra hlt
        push Not at hlt
        have hgt : ((p : ℝ)⁻¹) ^ n < ((p : ℝ)⁻¹) ^ k :=
          pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) hlt
        linarith
      refine ⟨(p : ℤ_[p]) ^ (k - n) * (u : ℤ_[p]), ?_⟩
      rw [hku, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
  choose c hc using hFreeDiv
  -- Torsion coordinate difference `(eSplit (s K)).2 - (eSplit (s n)).2` is divisible by `p^n`:
  have hTorsDiv : ∃ t : T, (eSplit (s K)).2 - (eSplit (s n)).2 = ((p : ℤ_[p]) ^ n) • t := by
    by_cases hnK : n ≤ K
    · obtain ⟨r, hr⟩ := hDiff hnK
      refine ⟨(eSplit r).2, ?_⟩
      have := congrArg (fun z => (eSplit z).2) hr
      simpa [map_sub, map_smul] using this
    · have hKn : K ≤ n := le_of_not_ge hnK
      rw [hTorsConst n hKn, sub_self]
      exact ⟨0, by simp⟩
  obtain ⟨t, ht⟩ := hTorsDiv
  refine ⟨eSplit.symm (c, t), ?_⟩
  apply eSplit.injective
  rw [map_sub, map_smul, eSplit.apply_symm_apply, eSplit.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · funext i; exact hc i
  · exact ht

/-- Helper: in any `ℤ_[p]`-algebra `A`, `((p : ℤ_[p]) ^ n) • a = ((p : A) ^ n) * a`. -/
private lemma zp_pow_smul_eq_mul {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A]
    (n : ℕ) (a : A) : ((p : ℤ_[p]) ^ n) • a = ((p : A) ^ n) * a := by
  rw [Algebra.smul_def, map_pow, map_natCast]

/-! ## Section 2: Eq. (A.1) Hensel/Newton `p`-th Power Inclusion -/

private lemma isUnit_one_add_pq0 {p : ℕ} [Fact p.Prime] {A : Type}
    [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A]
    (y : A) (hy : ∃ a : A, y = (p : A) * a) : IsUnit (1 + y) := by
  obtain ⟨a, rfl⟩ := hy
  let s : ℕ → A := fun N => ∑ k ∈ Finset.range N, (-((p : A) * a)) ^ k
  have hs : ∀ n : ℕ, ∃ r : A, s (n + 1) - s n = ((p : ℤ_[p]) ^ n) • r := by
    intro n
    refine ⟨(-a) ^ n, ?_⟩
    simp only [s, Finset.sum_range_succ, add_sub_cancel_left, zp_pow_smul_eq_mul]
    rw [show -((p : A) * a) = (p : A) * (-a) by ring, mul_pow]
  obtain ⟨x, hx⟩ := padic_limit s hs
  have hgeom : ∀ n : ℕ, (1 + (p : A) * a) * s n = 1 - (-((p : A) * a)) ^ n := by
    intro n
    induction n with
    | zero => simp [s]
    | succ k ih =>
      simp only [s, Finset.sum_range_succ, mul_add, pow_succ]
      rw [ih]
      ring
  have hprod : (1 + (p : A) * a) * x = 1 := by
    rw [← sub_eq_zero]
    refine padic_krull_zero (p := p) fun n => ?_
    obtain ⟨r, hr⟩ := hx n
    refine ⟨(1 + (p : A) * a) * r - (-a) ^ n, ?_⟩
    calc (1 + (p : A) * a) * x - 1
        = (1 + (p : A) * a) * (x - s n) + ((1 + (p : A) * a) * s n - 1) := by ring
      _ = (1 + (p : A) * a) * (((p : ℤ_[p]) ^ n) • r) - (-((p : A) * a)) ^ n := by
          rw [hr, hgeom n]; ring
      _ = ((p : ℤ_[p]) ^ n) • ((1 + (p : A) * a) * r - (-a) ^ n) := by
          rw [zp_pow_smul_eq_mul, zp_pow_smul_eq_mul,
            show -((p : A) * a) = (p : A) * (-a) by ring, mul_pow]
          ring
  exact isUnit_iff_exists_inv.mpr ⟨x, hprod⟩

/-- Newton step for Appendix A.2 Eq. (A.1): given `y = p q_0 a`, `w ∈ A`, and
`(1 + q_0 w)^p = 1 + y + p^{m+1} q_0 z`, setting `w' = w - p^m z` satisfies
`(1 + q_0 w')^p = 1 + y + p^{m+2} q_0 z'` for some `z' ∈ A`. -/
private lemma newton_pth_step {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (y w z : A) (m : ℕ) :
    let q₀ : ℕ := if p = 2 then 4 else p
    (1 + (q₀ : A) * w) ^ p = 1 + y + (p : A) ^ (m + 1) * (q₀ : A) * z →
    ∃ z' : A, (1 + (q₀ : A) * (w - (p : A) ^ m * z)) ^ p =
      1 + y + (p : A) ^ (m + 2) * (q₀ : A) * z' := by
  intro q₀ hStep
  have hp : p.Prime := Fact.out
  set u : A := 1 + (q₀ : A) * w
  set δ : A := -((p : A) ^ m * (q₀ : A) * z)
  have huδ : 1 + (q₀ : A) * (w - (p : A) ^ m * z) = u + δ := by
    simp only [u, δ]; ring
  rw [huδ]
  -- Binomial expansion `(u + δ)^p = u^p + p * u^(p-1) * δ + ∑_{j=2}^p C(p,j) u^(p-j) δ^j`
  have hBin : (u + δ) ^ p =
      u ^ p + (p : A) * u ^ (p - 1) * δ +
        ∑ j ∈ Finset.Icc 2 p, ((p.choose j : ℕ) : A) * u ^ (p - j) * δ ^ j := by
    rw [add_comm u δ, add_pow]
    have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have h1 : 1 ∈ (Finset.range (p + 1)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨by decide, by have := hp.one_lt; omega⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one,
      Nat.choose_one_right, Nat.sub_zero, mul_one]
    have hSet : ((Finset.range (p + 1)).erase 0).erase 1 = Finset.Icc 2 p := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hSet]
    have hSum : ∑ j ∈ Finset.Icc 2 p, δ ^ j * u ^ (p - j) * (p.choose j : A) =
        ∑ j ∈ Finset.Icc 2 p, (p.choose j : A) * u ^ (p - j) * δ ^ j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hSum]
    ring
  -- `u^(p-1) - 1 = q₀ * v` for some `v` (since `u = 1 + q₀ * w`).
  have hu1 : ∃ v : A, u ^ (p - 1) = 1 + (q₀ : A) * v := by
    have hgen : ∀ k : ℕ, ∃ v : A, (1 + (q₀ : A) * w) ^ k = 1 + (q₀ : A) * v := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        refine ⟨v + w + (q₀ : A) * v * w, ?_⟩
        rw [pow_succ, hv]; ring
    exact hgen (p - 1)
  obtain ⟨v, hv⟩ := hu1
  -- Note `p ∣ q₀` so `q₀ = p * q₁`
  have hq0div : ∃ q₁ : ℕ, q₀ = p * q₁ := by
    by_cases hp2 : p = 2
    · exact ⟨2, by simp [q₀, hp2]⟩
    · exact ⟨1, by simp [q₀, hp2]⟩
  obtain ⟨q₁, hq₁⟩ := hq0div
  -- Linear term: `u^p + p * u^(p-1) * δ = 1 + y - p^{m+2} * q₀ * (q₁ * v * z)`
  have hLin : u ^ p + (p : A) * u ^ (p - 1) * δ =
      1 + y + (p : A) ^ (m + 2) * (q₀ : A) * (-(q₁ : A) * v * z) := by
    rw [hStep, hv]
    simp only [δ]
    have hqCast : (q₀ : A) = (p : A) * (q₁ : A) := by rw [hq₁, Nat.cast_mul]
    calc 1 + y + (p : A) ^ (m + 1) * (q₀ : A) * z +
            (p : A) * (1 + (q₀ : A) * v) * -((p : A) ^ m * (q₀ : A) * z)
        = 1 + y - (p : A) ^ (m + 1) * (q₀ : A) * (q₀ : A) * v * z := by
          rw [pow_succ (p : A) m]; ring
      _ = 1 + y - (p : A) ^ (m + 1) * ((p : A) * (q₁ : A)) * (q₀ : A) * v * z := by
          rw [← hqCast]
      _ = 1 + y + (p : A) ^ (m + 2) * (q₀ : A) * (-(q₁ : A) * v * z) := by
          rw [pow_succ (p : A) (m + 1)]; ring
  -- Higher terms `2 ≤ j ≤ p`: each is divisible by `p^{m+2} * q₀`!
  have hHigh : ∀ j ∈ Finset.Icc 2 p,
      ∃ c : A, ((p.choose j : ℕ) : A) * u ^ (p - j) * δ ^ j =
        (p : A) ^ (m + 2) * (q₀ : A) * c := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hqCast : (q₀ : A) = (p : A) * (q₁ : A) := by rw [hq₁, Nat.cast_mul]
    by_cases hjp : j = p
    · -- `j = p`: `δ^p = (-1)^p * p^{m*p} * q₀^p * z^p`
      -- Need `p^{m+2} * q₀ ∣ p^{m*p} * q₀^p`. Since `q₀ = p * q₁`, `q₀^{p-1} = p^{p-1} * q₁^{p-1}`:
      -- For `p ≥ 3`: `p - 1 ≥ 2` and `m * p ≥ m`, so `m * p + (p - 1) ≥ m + 2`!
      -- For `p = 2`: `q₀ = 4`, so `q₀^{2 - 1} = 4 = 2^2`, so `m * 2 + 2 ≥ m + 2`!
      have hqPow : ∃ c₀ : ℕ, q₀ ^ (p - 1) = p ^ 2 * c₀ := by
        by_cases hp2 : p = 2
        · subst hp2; exact ⟨1, by simp [q₀]⟩
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          refine ⟨p ^ (p - 3) * q₁ ^ (p - 1), ?_⟩
          rw [hq₁, mul_pow]
          have : p ^ (p - 1) = p ^ 2 * p ^ (p - 3) := by
            rw [← pow_add]; congr 1; omega
          rw [this]; ring
      obtain ⟨c₀, hc₀⟩ := hqPow
      have hmp : m ≤ m * p := Nat.le_mul_of_pos_right m hp.pos
      refine ⟨(p : A) ^ (m * p - m) * (c₀ : A) * u ^ (p - j) * (-z) ^ p, ?_⟩
      rw [hjp, Nat.choose_self, Nat.cast_one, one_mul]
      have hδp : δ ^ p = (p : A) ^ (m * p) * (q₀ : A) ^ p * (-z) ^ p := by
        simp only [δ]
        have : -((p : A) ^ m * (q₀ : A) * z) = (p : A) ^ m * (q₀ : A) * (-z) := by ring
        rw [this, mul_pow, mul_pow, ← pow_mul]
      have hqsplit : (q₀ : A) ^ p = (q₀ : A) * ((p : A) ^ 2 * (c₀ : A)) := by
        have h1 : q₀ ^ p = q₀ * q₀ ^ (p - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, pow_succ, mul_comm]
        have h2 : (q₀ ^ p : ℕ) = q₀ * (p ^ 2 * c₀) := by rw [h1, hc₀]
        have h3 := congrArg (Nat.cast (R := A)) h2
        simpa [Nat.cast_pow, Nat.cast_mul] using h3
      have hpSplit : (p : A) ^ (m * p) = (p : A) ^ m * (p : A) ^ (m * p - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmp]
      rw [hδp, hqsplit, hpSplit, pow_add (p : A) m 2]
      ring
    · -- `2 ≤ j < p`: `p ∣ p.choose j`, and `δ^j` carries `p^{m*j} * q₀^j = p^{m*j} * q₀ * (p * q₁) * q₀^{j-2}`
      -- Total `p`-power outside `q₀`: `1 + m*j + 1 = m*j + 2 ≥ m + 2`!
      have hjlt : j < p := lt_of_le_of_ne hj.2 hjp
      obtain ⟨b, hb⟩ := hp.dvd_choose_self (by omega) hjlt
      have hmj : m ≤ m * j := Nat.le_mul_of_pos_right m (by omega)
      refine ⟨(b : A) * (p : A) ^ (m * j - m) * (q₁ : A) * (q₀ : A) ^ (j - 2) *
          u ^ (p - j) * (-z) ^ j, ?_⟩
      have hδj : δ ^ j = (p : A) ^ (m * j) * (q₀ : A) ^ j * (-z) ^ j := by
        simp only [δ]
        have : -((p : A) ^ m * (q₀ : A) * z) = (p : A) ^ m * (q₀ : A) * (-z) := by ring
        rw [this, mul_pow, mul_pow, ← pow_mul]
      have hqj : (q₀ : A) ^ j = (q₀ : A) * ((p : A) * (q₁ : A)) * (q₀ : A) ^ (j - 2) := by
        have h1 : q₀ ^ j = q₀ * q₀ * q₀ ^ (j - 2) := by
          calc q₀ ^ j = q₀ ^ (2 + (j - 2)) := by congr 1; omega
            _ = q₀ ^ 2 * q₀ ^ (j - 2) := pow_add _ _ _
            _ = q₀ * q₀ * q₀ ^ (j - 2) := by rw [sq]
        have h2 : (q₀ : A) ^ j = (q₀ : A) * (q₀ : A) * (q₀ : A) ^ (j - 2) := by
          have h3 := congrArg (Nat.cast (R := A)) h1
          simpa [Nat.cast_pow, Nat.cast_mul] using h3
        rw [h2, hqCast]
      have hpSplit : (p : A) ^ (m * j) = (p : A) ^ m * (p : A) ^ (m * j - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmj]
      rw [hb, Nat.cast_mul, hδj, hqj, hpSplit, pow_add (p : A) m 2, sq (p : A)]
      ring
  choose c hc using hHigh
  refine ⟨-(q₁ : A) * v * z + ∑ j ∈ (Finset.Icc 2 p).attach, c j.1 j.2, ?_⟩
  rw [hBin, hLin]
  have hSum : ∑ j ∈ Finset.Icc 2 p, ((p.choose j : ℕ) : A) * u ^ (p - j) * δ ^ j =
      (p : A) ^ (m + 2) * (q₀ : A) * ∑ j ∈ (Finset.Icc 2 p).attach, c j.1 j.2 := by
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 2 p)]
    exact Finset.sum_congr rfl fun j _ => hc j.1 j.2
  rw [hSum]
  ring

/-- Appendix A.2 Eq. (A.1): every `1 + y` (`y ∈ p q_0 A`) is a unit and a `p`-th power in `1 + q_0 A`. -/
private lemma hensel_pth_power_inclusion {p : ℕ} [Fact p.Prime] {A : Type}
    [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] :
    let q₀ : ℕ := if p = 2 then 4 else p
    ∀ y : A, (∃ a : A, y = ((p * q₀ : ℕ) : A) * a) →
      IsUnit (1 + y) ∧ ∃ x : A, (∃ b : A, x = (q₀ : A) * b) ∧ (1 + x) ^ p = 1 + y := by
  intro q₀ y hy
  obtain ⟨a, rfl⟩ := hy
  have hUnit : IsUnit (1 + ((p * q₀ : ℕ) : A) * a) :=
    isUnit_one_add_pq0 _ ⟨(q₀ : A) * a, by push_cast; ring⟩
  refine ⟨hUnit, ?_⟩
  -- Build recursive sequence `(w m, z m)` with `(1 + q₀ * w m)^p = 1 + p q₀ a + p^{m+1} q₀ z m`
  -- and `w (m + 1) = w m - p^m * z m`.
  let P : ℕ → A × A → Prop := fun m wz =>
    (1 + (q₀ : A) * wz.1) ^ p =
      1 + ((p * q₀ : ℕ) : A) * a + (p : A) ^ (m + 1) * (q₀ : A) * wz.2
  have hBase : P 0 (0, -a) := by
    simp only [P, mul_zero, add_zero, one_pow, zero_add, pow_one, Nat.cast_mul]
    ring
  let step : ∀ m : ℕ, { wz : A × A // P m wz } → { wz : A × A // P (m + 1) wz } :=
    fun m ⟨⟨w, z⟩, hwz⟩ =>
      let z' := Classical.choose (newton_pth_step (p := p) (((p * q₀ : ℕ) : A) * a) w z m hwz)
      ⟨(w - (p : A) ^ m * z, z'),
        Classical.choose_spec (newton_pth_step (p := p) (((p * q₀ : ℕ) : A) * a) w z m hwz)⟩
  let seq : ∀ m : ℕ, { wz : A × A // P m wz } :=
    Nat.rec ⟨(0, -a), hBase⟩ step
  let w : ℕ → A := fun m => (seq m).1.1
  have hwCau : ∀ m : ℕ, ∃ r : A, w (m + 1) - w m = ((p : ℤ_[p]) ^ m) • r := fun m => by
    refine ⟨-((seq m).1.2), ?_⟩
    change (w m - (p : A) ^ m * (seq m).1.2) - w m = ((p : ℤ_[p]) ^ m) • (-(seq m).1.2)
    rw [zp_pow_smul_eq_mul]
    ring
  obtain ⟨wLim, hwLim⟩ := padic_limit w hwCau
  refine ⟨(q₀ : A) * wLim, ⟨wLim, rfl⟩, ?_⟩
  rw [← sub_eq_zero]
  refine padic_krull_zero (p := p) fun n => ?_
  obtain ⟨r, hr⟩ := hwLim n
  -- `(1 + q₀ wLim)^p - (1 + q₀ w n)^p` is divisible by `q₀ * (wLim - w n)` hence by `p^n`,
  -- and `(1 + q₀ w n)^p - (1 + p q₀ a) = p^{n+1} q₀ z n` is divisible by `p^n`!
  have hDiffPow : ∃ d : A, (1 + (q₀ : A) * wLim) ^ p - (1 + (q₀ : A) * w n) ^ p =
      ((1 + (q₀ : A) * wLim) - (1 + (q₀ : A) * w n)) * d := by
    have := sub_dvd_pow_sub_pow (1 + (q₀ : A) * wLim) (1 + (q₀ : A) * w n) p
    exact this
  obtain ⟨d, hd⟩ := hDiffPow
  refine ⟨(q₀ : A) * r * d + (p : A) * (q₀ : A) * (seq n).1.2, ?_⟩
  have hP := (seq n).2
  change (1 + (q₀ : A) * w n) ^ p =
    1 + ((p * q₀ : ℕ) : A) * a + (p : A) ^ (n + 1) * (q₀ : A) * (seq n).1.2 at hP
  calc (1 + (q₀ : A) * wLim) ^ p - (1 + ((p * q₀ : ℕ) : A) * a)
      = ((1 + (q₀ : A) * wLim) ^ p - (1 + (q₀ : A) * w n) ^ p) +
        ((1 + (q₀ : A) * w n) ^ p - (1 + ((p * q₀ : ℕ) : A) * a)) := by ring
    _ = (q₀ : A) * (wLim - w n) * d + (p : A) ^ (n + 1) * (q₀ : A) * (seq n).1.2 := by
        rw [hd, hP]; ring
    _ = ((p : ℤ_[p]) ^ n) • ((q₀ : A) * r * d + (p : A) * (q₀ : A) * (seq n).1.2) := by
        rw [hr, zp_pow_smul_eq_mul, zp_pow_smul_eq_mul, pow_succ (p : A) n]
        ring

/-! ## Section 3: Scaled `p`-Adic Exponential on Free Commutative `ℤ_p`-Algebras -/

/-- Legendre valuation bound `(p - 1) * padicValNat p (m!) ≤ m - 1` for `m ≥ 1`. -/
private lemma padicValNat_factorial_mul_le (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, 1 ≤ m → (p - 1) * padicValNat p m.factorial ≤ m - 1 := by
  have hp : p.Prime := Fact.out
  intro m hm
  -- Standard Legendre bound via `padicValNat.factorial` or direct induction on `m` using `padicValNat p k ≤ ...`!
  -- Actually `padicValNat_factorial_mul_sub_one_le`: let's prove cleanly by induction using
  -- `(p - 1) * v_p(n) ≤ n - 1`? No, `v_p(n)` can be large for `n = p^k`, so prove for ALL `m` via
  -- `padicValNat.factorial` (`∑_{i ∈ Ico 1 b} m / p^i`)!
  have hb : Nat.log p m < Nat.log p m + 1 := Nat.lt_succ_self _
  rw [padicValNat_factorial hb]
  suffices hStrict : ∀ b : ℕ, ∀ m : ℕ, 1 ≤ m →
      (p - 1) * ∑ i ∈ Finset.Ico 1 b, m / p ^ i < m by
    have := hStrict (Nat.log p m + 1) m hm
    omega
  intro b
  induction b with
  | zero => intro m hm; simp; omega
  | succ b ih =>
    intro m hm
    by_cases hb0 : b = 0
    · subst hb0; simp; omega
    · have hSplit : Finset.Ico 1 (b + 1) = insert 1 ((Finset.Ico 1 b).image (· + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
      have h1not : 1 ∉ (Finset.Ico 1 b).image (· + 1) := by
        simp only [Finset.mem_image, Finset.mem_Ico]; omega
      rw [hSplit, Finset.sum_insert h1not, Finset.sum_image (fun _ _ _ _ h => by omega)]
      simp only [pow_one]
      have hDivStep : ∀ y ∈ Finset.Ico 1 b, m / p ^ (y + 1) = (m / p) / p ^ y := fun y _ => by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [Finset.sum_congr rfl hDivStep, mul_add]
      by_cases hmp : m / p = 0
      · simp [hmp]; omega
      · have ih1 := ih (m / p) (Nat.pos_of_ne_zero hmp)
        have hdm : p * (m / p) ≤ m := Nat.mul_div_le m p
        have hpm : (p - 1) * (m / p) + (m / p) = p * (m / p) := by
          have := hp.one_le
          zify [this]; ring
        omega

/-- Scaled exponential exponent `v_0 = 3` (`p = 2`) or `v_0 = 2` (`p > 2`). -/
private def expV0 (p : ℕ) : ℕ := if p = 2 then 3 else 2

private lemma expV0_pow_eq (p : ℕ) :
    p ^ expV0 p = p * (if p = 2 then 4 else p) := by
  by_cases hp2 : p = 2
  · subst hp2; decide
  · simp [expV0, hp2, sq]

/-- `p`-adic integer coefficient `c_m = (p^{v_0})^m / m! ∈ ℤ_[p]` with exact valuation lower bound
`v_p(c_m) ≥ v_0 + m - 1` for all `m ≥ 1`. -/
private lemma exists_expCoeff (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ c : ℤ_[p],
      (m.factorial : ℤ_[p]) * c = ((p : ℤ_[p]) ^ expV0 p) ^ m ∧
      (1 ≤ m → ((p : ℤ_[p]) ^ (expV0 p + m - 1)) ∣ c) := by
  have hp : p.Prime := Fact.out
  set v0 := expV0 p
  have hValBound : ∀ hm : 1 ≤ m, expV0 p + m - 1 + padicValNat p m.factorial ≤ m * expV0 p := by
    intro hm
    have hLeg := padicValNat_factorial_mul_le p m hm
    by_cases hp2 : p = 2
    · subst hp2
      simp only [expV0, ↓reduceIte] at hLeg ⊢
      omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      simp only [expV0, hp2, ↓reduceIte] at hLeg ⊢
      have h2leg : 2 * padicValNat p m.factorial ≤ (p - 1) * padicValNat p m.factorial :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  -- Write `m! = p^k * u` where `k = padicValNat p m!` and `¬ p ∣ u`
  set k := padicValNat p m.factorial
  have hkDvd : p ^ k ∣ m.factorial := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hkDvd
  have hm0 : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have huNotDvd : ¬ p ∣ u := by
    intro hpu
    have : p ^ (k + 1) ∣ m.factorial := by
      obtain ⟨u', rfl⟩ := hpu
      exact ⟨u', by rw [hu, pow_succ]; ring⟩
    have hle := padicValNat_dvd_iff_le hm0 |>.mp this
    omega
  have huUnit : IsUnit (u : ℤ_[p]) := by
    by_contra hnu
    have hd : (p : ℤ_[p]) ∣ (u : ℤ_[p]) := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hnu)
    have hmod : PadicInt.toZMod (u : ℤ_[p]) = 0 := by
      obtain ⟨y, hy⟩ := hd
      rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_natCast] at hmod
    exact huNotDvd ((ZMod.natCast_eq_zero_iff u p).mp hmod)
  have hkLe : k ≤ m * expV0 p := by
    by_cases hm : m = 0
    · subst hm; simp [k]
    · have := hValBound (by omega); omega
  let c : ℤ_[p] := (p : ℤ_[p]) ^ (m * expV0 p - k) * ((huUnit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  refine ⟨c, ?_, ?_⟩
  · have hmCast : (m.factorial : ℤ_[p]) = (p : ℤ_[p]) ^ k * (huUnit.unit : ℤ_[p]) := by
      rw [hu, Nat.cast_mul, Nat.cast_pow, IsUnit.unit_spec]
    rw [hmCast]
    dsimp only [c]
    calc ((p : ℤ_[p]) ^ k * (huUnit.unit : ℤ_[p])) *
            ((p : ℤ_[p]) ^ (m * expV0 p - k) * ((huUnit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
        = ((p : ℤ_[p]) ^ k * (p : ℤ_[p]) ^ (m * expV0 p - k)) *
            ((huUnit.unit : ℤ_[p]) * ((huUnit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
      _ = (p : ℤ_[p]) ^ (m * expV0 p) * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hkLe, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = ((p : ℤ_[p]) ^ expV0 p) ^ m := by rw [mul_one, ← pow_mul, mul_comm (expV0 p) m]
  · intro hm
    have hle := hValBound hm
    refine ⟨(p : ℤ_[p]) ^ (m * expV0 p - k - (expV0 p + m - 1)) * ((huUnit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_⟩
    dsimp only [c]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]

private noncomputable def expCoeff (p : ℕ) [Fact p.Prime] (m : ℕ) : ℤ_[p] :=
  Classical.choose (exists_expCoeff p m)

private lemma expCoeff_spec (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (m.factorial : ℤ_[p]) * expCoeff p m = ((p : ℤ_[p]) ^ expV0 p) ^ m :=
  (Classical.choose_spec (exists_expCoeff p m)).1

private lemma expCoeff_dvd (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    ((p : ℤ_[p]) ^ (expV0 p + m - 1)) ∣ expCoeff p m :=
  (Classical.choose_spec (exists_expCoeff p m)).2 hm

private lemma expCoeff_zero (p : ℕ) [Fact p.Prime] : expCoeff p 0 = 1 := by
  have h := expCoeff_spec p 0
  simpa using h

private lemma expCoeff_one (p : ℕ) [Fact p.Prime] : expCoeff p 1 = (p : ℤ_[p]) ^ expV0 p := by
  have h := expCoeff_spec p 1
  simpa using h

private lemma expCoeff_mul (p : ℕ) [Fact p.Prime] (i j : ℕ) :
    expCoeff p i * expCoeff p j = ((i + j).choose i : ℤ_[p]) * expCoeff p (i + j) := by
  have hne : (i.factorial * j.factorial : ℤ_[p]) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  apply mul_left_cancel₀ hne
  have hCh : ((i + j).choose i * (i.factorial * j.factorial) : ℕ) = (i + j).factorial := by
    simpa [mul_assoc, Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  calc (i.factorial * j.factorial : ℤ_[p]) * (expCoeff p i * expCoeff p j)
      = ((i.factorial : ℤ_[p]) * expCoeff p i) * ((j.factorial : ℤ_[p]) * expCoeff p j) := by ring
    _ = ((p : ℤ_[p]) ^ expV0 p) ^ i * ((p : ℤ_[p]) ^ expV0 p) ^ j := by
        rw [expCoeff_spec, expCoeff_spec]
    _ = ((p : ℤ_[p]) ^ expV0 p) ^ (i + j) := by rw [← pow_add]
    _ = ((i + j).factorial : ℤ_[p]) * expCoeff p (i + j) := (expCoeff_spec p (i + j)).symm
    _ = ((i + j).choose i : ℤ_[p]) * (i.factorial * j.factorial : ℤ_[p]) * expCoeff p (i + j) := by
        have hCast : ((i + j).factorial : ℤ_[p]) =
            ((i + j).choose i : ℤ_[p]) * (i.factorial * j.factorial : ℤ_[p]) := by
          exact_mod_cast hCh.symm
        rw [hCast]
    _ = (i.factorial * j.factorial : ℤ_[p]) * (((i + j).choose i : ℤ_[p]) * expCoeff p (i + j)) := by
        ring

private lemma expScaled_exists {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (a : B) :
    ∃ x : B, ∀ N : ℕ, ∃ r : B, x - ∑ m ∈ Finset.range N, expCoeff p m • a ^ m = ((p : ℤ_[p]) ^ N) • r :=
  padic_limit (p := p) (M := B) (fun N => ∑ m ∈ Finset.range N, expCoeff p m • a ^ m) fun n => by
    simp only [Finset.sum_range_succ, add_sub_cancel_left]
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨expCoeff p 0 • 1, by simp⟩
    · obtain ⟨q, hq⟩ := expCoeff_dvd p (show 1 ≤ n by omega)
      have hv : n ≤ expV0 p + n - 1 := by simp [expV0]; split_ifs <;> omega
      refine ⟨((p : ℤ_[p]) ^ (expV0 p + n - 1 - n) * q) • a ^ n, ?_⟩
      rw [hq, ← mul_smul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hv]

/-- Scaled exponential `expScaled a = ∑_{m=0}^∞ expCoeff p m • a^m` on any finite `ℤ_[p]`-algebra `B`. -/
private noncomputable def expScaled {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (a : B) : B :=
  Classical.choose (expScaled_exists (p := p) a)

private lemma expScaled_approx {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (a : B) (N : ℕ) :
    ∃ r : B, expScaled (p := p) a - ∑ m ∈ Finset.range N, expCoeff p m • a ^ m = ((p : ℤ_[p]) ^ N) • r :=
  Classical.choose_spec (expScaled_exists (p := p) a) N

private lemma expScaled_zero {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] :
    expScaled (p := p) (0 : B) = 1 := by
  rw [← sub_eq_zero]
  refine padic_krull_zero (p := p) fun n => ?_
  obtain ⟨r, hr⟩ := expScaled_approx (p := p) (0 : B) (n + 1)
  have hsum : ∑ m ∈ Finset.range (n + 1), expCoeff p m • (0 : B) ^ m = 1 := by
    rw [Finset.sum_range_succ']
    simp [expCoeff_zero]
  rw [hsum] at hr
  refine ⟨(p : ℤ_[p]) • r, ?_⟩
  rw [hr, ← mul_smul, ← pow_succ]

private lemma expScaled_add {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (a b : B) :
    expScaled (p := p) (a + b) = expScaled (p := p) a * expScaled (p := p) b := by
  rw [← sub_eq_zero]
  refine padic_krull_zero (p := p) fun N => ?_
  let sA := ∑ i ∈ Finset.range N, expCoeff p i • a ^ i
  let sB := ∑ j ∈ Finset.range N, expCoeff p j • b ^ j
  let sAB := ∑ k ∈ Finset.range N, expCoeff p k • (a + b) ^ k
  obtain ⟨rA, hrA⟩ := expScaled_approx (p := p) a N
  obtain ⟨rB, hrB⟩ := expScaled_approx (p := p) b N
  obtain ⟨rAB, hrAB⟩ := expScaled_approx (p := p) (a + b) N
  -- Compare `sA * sB` and `sAB`: their difference is `∑_{i < N, j < N, i + j ≥ N} expCoeff i * expCoeff j • a^i b^j`.
  have hProd : ∃ t : B, sA * sB - sAB = ((p : ℤ_[p]) ^ N) • t := by
    let term : ℕ × ℕ → B := fun ij => (expCoeff p ij.1 * expCoeff p ij.2) • (a ^ ij.1 * b ^ ij.2)
    have hsAsB : sA * sB = ∑ ij ∈ Finset.range N ×ˢ Finset.range N, term ij := by
      simp only [sA, sB, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun ij _ => ?_
      simp only [term, Algebra.smul_def, map_mul]
      ring
    have hsAB : sAB = ∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => ij.1 + ij.2 < N),
        term ij := by
      have h1 : sAB = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1), term (i, k - i) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_pow, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hEq : i + (k - i) = k := Nat.add_sub_of_le hik
        have hcoeff := expCoeff_mul p i (k - i)
        rw [hEq] at hcoeff
        simp only [term]
        rw [hcoeff]
        simp only [Algebra.smul_def, map_mul, map_natCast]
        ring
      rw [h1]
      have hSig : (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1), term (i, k - i)) =
          ∑ p ∈ (Finset.range N).sigma (fun k => Finset.range (k + 1)), term (p.2, p.1 - p.2) :=
        (Finset.sum_sigma (Finset.range N) (fun k => Finset.range (k + 1))
          (fun p => term (p.2, p.1 - p.2))).symm
      rw [hSig]
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro ⟨k, i⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ hEq
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        have h1' : i₁ = i₂ := congrArg Prod.fst hEq
        have h2' : k₁ - i₁ = k₂ - i₂ := congrArg Prod.snd hEq
        have hk : k₁ = k₂ := by omega
        subst hk; subst h1'; rfl
      · intro ⟨i, j⟩ hij
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
        refine ⟨⟨i + j, i⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · exact Prod.ext rfl (by dsimp; omega)
      · intro _ _; rfl
    have hSub : sA * sB - sAB =
        ∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => ¬ (ij.1 + ij.2 < N)), term ij := by
      rw [hsAsB, hsAB]
      have hSplit := Finset.sum_filter_add_sum_filter_not
        (s := Finset.range N ×ˢ Finset.range N) (p := fun ij : ℕ × ℕ => ij.1 + ij.2 < N) term
      rw [← hSplit]
      abel
    have hEach : ∀ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => ¬ (ij.1 + ij.2 < N)),
        ∃ c : B, term ij = ((p : ℤ_[p]) ^ N) • c := by
      intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_lt] at hij
      have hge : N ≤ i + j := hij.2
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          have hN0 : N = 0 := by omega
          subst hN0
          exact ⟨term (0, 0), by simp⟩
        · obtain ⟨q, hq⟩ := expCoeff_dvd p (show 1 ≤ j by omega)
          have hexp : N ≤ expV0 p + j - 1 := by simp [expV0]; split_ifs <;> omega
          refine ⟨((p : ℤ_[p]) ^ (expV0 p + j - 1 - N) * q) • (1 * b ^ j), ?_⟩
          simp only [term, expCoeff_zero, one_mul, pow_zero, hq, ← mul_smul, ← mul_assoc,
            ← pow_add, Nat.add_sub_of_le hexp]
      · by_cases hj : j = 0
        · subst hj
          obtain ⟨q, hq⟩ := expCoeff_dvd p (show 1 ≤ i by omega)
          have hexp : N ≤ expV0 p + i - 1 := by simp [expV0]; split_ifs <;> omega
          refine ⟨((p : ℤ_[p]) ^ (expV0 p + i - 1 - N) * q) • (a ^ i * 1), ?_⟩
          simp only [term, expCoeff_zero, mul_one, pow_zero, hq, ← mul_smul, ← mul_assoc,
            ← pow_add, Nat.add_sub_of_le hexp]
        · obtain ⟨q₁, hq₁⟩ := expCoeff_dvd p (show 1 ≤ i by omega)
          obtain ⟨q₂, hq₂⟩ := expCoeff_dvd p (show 1 ≤ j by omega)
          have hexp : N ≤ (expV0 p + i - 1) + (expV0 p + j - 1) := by
            simp [expV0]; split_ifs <;> omega
          refine ⟨((p : ℤ_[p]) ^ ((expV0 p + i - 1) + (expV0 p + j - 1) - N) * (q₁ * q₂)) •
              (a ^ i * b ^ j), ?_⟩
          simp only [term, hq₁, hq₂, ← mul_smul]
          congr 1
          calc ((p : ℤ_[p]) ^ (expV0 p + i - 1) * q₁) * ((p : ℤ_[p]) ^ (expV0 p + j - 1) * q₂)
              = (p : ℤ_[p]) ^ ((expV0 p + i - 1) + (expV0 p + j - 1)) * (q₁ * q₂) := by
                  rw [pow_add]; ring
            _ = (p : ℤ_[p]) ^ N * ((p : ℤ_[p]) ^ ((expV0 p + i - 1) + (expV0 p + j - 1) - N) * (q₁ * q₂)) := by
                  rw [← mul_assoc ((p : ℤ_[p]) ^ N), ← pow_add, Nat.add_sub_of_le hexp]
    choose c hc using hEach
    refine ⟨∑ ij ∈ ((Finset.range N ×ˢ Finset.range N).filter (fun ij => ¬ (ij.1 + ij.2 < N))).attach,
      c ij.1 ij.2, ?_⟩
    rw [hSub, Finset.smul_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun ij _ => hc ij.1 ij.2
  obtain ⟨t, ht⟩ := hProd
  refine ⟨rAB - rA * expScaled (p := p) b - sA * rB - t, ?_⟩
  have hAlg : expScaled (p := p) (a + b) - expScaled (p := p) a * expScaled (p := p) b =
      (expScaled (p := p) (a + b) - sAB) - (expScaled (p := p) a - sA) * expScaled (p := p) b -
      sA * (expScaled (p := p) b - sB) - (sA * sB - sAB) := by ring
  rw [hAlg, hrAB, hrA, hrB, ht]
  simp only [zp_pow_smul_eq_mul]
  ring

/-- Higher-order congruence: `expScaled (p^k • b) = 1 + p^{v_0 + k} • b + p^{v_0 + k + 1} • r`. -/
private lemma expScaled_mod {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (k : ℕ) (b : B) :
    ∃ r : B, expScaled (p := p) (((p : ℤ_[p]) ^ k) • b) -
      (1 + ((p : ℤ_[p]) ^ (expV0 p + k)) • b) =
      ((p : ℤ_[p]) ^ (expV0 p + k + 1)) • r := by
  set N := expV0 p + k + 1
  obtain ⟨r₀, hr₀⟩ := expScaled_approx (p := p) (((p : ℤ_[p]) ^ k) • b) N
  have hN2 : 2 ≤ N := by simp [N, expV0]; split_ifs <;> omega
  have hSplit : ∑ m ∈ Finset.range N, expCoeff p m • (((p : ℤ_[p]) ^ k) • b) ^ m =
      1 + ((p : ℤ_[p]) ^ (expV0 p + k)) • b +
      ∑ m ∈ Finset.Ico 2 N, expCoeff p m • (((p : ℤ_[p]) ^ k) • b) ^ m := by
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ (Finset.range N).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]; exact ⟨by decide, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
    have hSet : ((Finset.range N).erase 0).erase 1 = Finset.Ico 2 N := by
      ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hSet, pow_zero, expCoeff_zero, one_smul, pow_one, expCoeff_one, ← mul_smul, ← pow_add]
    abel
  have hTail : ∀ m ∈ Finset.Ico 2 N,
      ∃ c : B, expCoeff p m • (((p : ℤ_[p]) ^ k) • b) ^ m = ((p : ℤ_[p]) ^ N) • c := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    obtain ⟨q, hq⟩ := expCoeff_dvd p (show 1 ≤ m by omega)
    have hExp : N ≤ (expV0 p + m - 1) + m * k := by
      have hmk : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm.1
      omega
    refine ⟨((p : ℤ_[p]) ^ ((expV0 p + m - 1) + m * k - N) * q) • b ^ m, ?_⟩
    rw [smul_pow, ← pow_mul, smul_smul, hq, ← mul_smul]
    congr 1
    calc ((p : ℤ_[p]) ^ (expV0 p + m - 1) * q) * (p : ℤ_[p]) ^ (k * m)
        = (p : ℤ_[p]) ^ ((expV0 p + m - 1) + m * k) * q := by
            rw [pow_add, mul_comm k m]; ring
      _ = (p : ℤ_[p]) ^ N * ((p : ℤ_[p]) ^ ((expV0 p + m - 1) + m * k - N) * q) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hExp]
  choose c hc using hTail
  refine ⟨r₀ + ∑ m ∈ (Finset.Ico 2 N).attach, c m.1 m.2, ?_⟩
  rw [smul_add, Finset.smul_sum]
  have hSumEq : ∑ m ∈ Finset.Ico 2 N, expCoeff p m • (((p : ℤ_[p]) ^ k) • b) ^ m =
      ∑ m ∈ (Finset.Ico 2 N).attach, ((p : ℤ_[p]) ^ N) • c m.1 m.2 := by
    rw [← Finset.sum_attach (Finset.Ico 2 N)]
    exact Finset.sum_congr rfl fun m _ => hc m.1 m.2
  rw [← hSumEq, ← hr₀, hSplit]
  abel

/-- `expScaled a` always lies in `1 + p^{v_0} B`. -/
private lemma expScaled_mem_one_add {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (a : B) :
    ∃ y : B, expScaled (p := p) a = 1 + ((p : ℤ_[p]) ^ expV0 p) • y := by
  obtain ⟨r, hr⟩ := expScaled_mod (p := p) 0 a
  simp only [pow_zero, one_smul, add_zero] at hr
  refine ⟨a + (p : ℤ_[p]) • r, ?_⟩
  rw [smul_add, ← mul_smul, ← pow_succ]
  calc expScaled a = (expScaled a - (1 + ((p : ℤ_[p]) ^ expV0 p) • a)) +
        (1 + ((p : ℤ_[p]) ^ expV0 p) • a) := by abel
    _ = 1 + (((p : ℤ_[p]) ^ expV0 p) • a + ((p : ℤ_[p]) ^ (expV0 p + 1)) • r) := by
        rw [hr]; abel

/-- Injectivity of `expScaled` on any torsion-free finite commutative `ℤ_[p]`-algebra `B`. -/
private lemma expScaled_inj {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] B] :
    Function.Injective (expScaled (p := p) (B := B)) := by
  have hp : p.Prime := Fact.out
  intro a b hab
  set c := a - b
  have hc1 : expScaled (p := p) c = 1 := by
    have hmul : expScaled (p := p) c * expScaled (p := p) b = expScaled (p := p) b := by
      rw [← expScaled_add, sub_add_cancel, hab]
    have h1 := congrArg (· * expScaled (p := p) (-b)) hmul
    rw [mul_assoc, ← expScaled_add, add_neg_cancel, expScaled_zero, mul_one] at h1
    exact h1
  by_contra hne
  have hcne : c ≠ 0 := sub_ne_zero.mpr hne
  -- Find minimal `n` such that `p^n` does NOT divide `c`
  have hNotAll : ∃ n : ℕ, ¬ (∃ b' : B, c = ((p : ℤ_[p]) ^ n) • b') := by
    by_contra hall
    push Not at hall
    exact hcne (padic_krull_zero (p := p) hall)
  classical
  set n0 := Nat.find hNotAll
  have hn0_pos : 0 < n0 := by
    by_contra h0
    have hn0 : n0 = 0 := by omega
    exact Nat.find_spec hNotAll ⟨c, by change c = ((p : ℤ_[p]) ^ n0) • c; rw [hn0, pow_zero, one_smul]⟩
  set k := n0 - 1
  have hk_div : ∃ b' : B, c = ((p : ℤ_[p]) ^ k) • b' := by
    have hlt : k < n0 := by omega
    by_contra hnot
    exact Nat.find_min hNotAll hlt hnot
  obtain ⟨b', hb'⟩ := hk_div
  obtain ⟨r, hr⟩ := expScaled_mod (p := p) k b'
  rw [← hb', hc1] at hr
  have hzero : ((p : ℤ_[p]) ^ (expV0 p + k)) • (b' + (p : ℤ_[p]) • r) = 0 := by
    rw [smul_add, ← mul_smul, ← pow_succ]
    calc ((p : ℤ_[p]) ^ (expV0 p + k)) • b' + ((p : ℤ_[p]) ^ (expV0 p + k + 1)) • r
        = ((p : ℤ_[p]) ^ (expV0 p + k)) • b' + (1 - (1 + ((p : ℤ_[p]) ^ (expV0 p + k)) • b')) := by
            rw [← hr]
      _ = 0 := by abel
  have hpne : ((p : ℤ_[p]) ^ (expV0 p + k)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hbr : b' + (p : ℤ_[p]) • r = 0 :=
    (Module.isTorsionFree_iff_smul_eq_zero.mp (inferInstance : Module.IsTorsionFree ℤ_[p] B) _ _ hzero).resolve_left hpne
  have hb'p : b' = (p : ℤ_[p]) • (-r) := by
    rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hbr
  have hcNext : ∃ b'' : B, c = ((p : ℤ_[p]) ^ n0) • b'' := by
    refine ⟨-r, ?_⟩
    rw [hb', hb'p, ← mul_smul, ← pow_succ, show k + 1 = n0 by omega]
  exact Nat.find_spec hNotAll hcNext

/-- Surjectivity of `expScaled` onto `1 + p^{v_0} B` via Newton-exponential iteration. -/
private lemma expScaled_surj {p : ℕ} [Fact p.Prime] {B : Type}
    [CommRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (y : B) :
    ∃ a : B, expScaled (p := p) a = 1 + ((p : ℤ_[p]) ^ expV0 p) • y := by
  -- Inductively build `(a_n, z_n)` with `expScaled (-a_n) * (1 + p^{v_0} • y) = 1 + p^{v_0 + n} • z_n`
  -- and `a_{n+1} = a_n + p^n • z_n`.
  let P : ℕ → B × B → Prop := fun n az =>
    expScaled (p := p) (-az.1) * (1 + ((p : ℤ_[p]) ^ expV0 p) • y) =
      1 + ((p : ℤ_[p]) ^ (expV0 p + n)) • az.2
  have hBase : P 0 (0, y) := by
    simp [P, expScaled_zero]
  have hStep : ∀ (n : ℕ) (a z : B), P n (a, z) →
      ∃ z' : B, P (n + 1) (a + ((p : ℤ_[p]) ^ n) • z, z') := by
    intro n a z hP
    obtain ⟨r, hr⟩ := expScaled_mod (p := p) n (-z)
    have hExpNeg : expScaled (p := p) (-(((p : ℤ_[p]) ^ n) • z)) =
        1 - ((p : ℤ_[p]) ^ (expV0 p + n)) • z + ((p : ℤ_[p]) ^ (expV0 p + n + 1)) • r := by
      rw [← smul_neg]
      have h1 : 1 + ((p : ℤ_[p]) ^ (expV0 p + n)) • (-z) = 1 - ((p : ℤ_[p]) ^ (expV0 p + n)) • z := by
        rw [smul_neg, sub_eq_add_neg]
      calc expScaled (((p : ℤ_[p]) ^ n) • (-z))
          = (expScaled (((p : ℤ_[p]) ^ n) • (-z)) - (1 + ((p : ℤ_[p]) ^ (expV0 p + n)) • (-z))) +
              (1 + ((p : ℤ_[p]) ^ (expV0 p + n)) • (-z)) := by abel
        _ = 1 - ((p : ℤ_[p]) ^ (expV0 p + n)) • z + ((p : ℤ_[p]) ^ (expV0 p + n + 1)) • r := by
            rw [hr, h1]; abel
    have hv1 : 1 ≤ expV0 p + n := by simp [expV0]; split_ifs <;> omega
    refine ⟨r - ((p : ℤ_[p]) ^ (expV0 p + n - 1)) • (z * z) +
        ((p : ℤ_[p]) ^ (expV0 p + n)) • (r * z), ?_⟩
    change expScaled (-(a + ((p : ℤ_[p]) ^ n) • z)) * (1 + ((p : ℤ_[p]) ^ expV0 p) • y) =
      1 + ((p : ℤ_[p]) ^ (expV0 p + (n + 1))) •
        (r - ((p : ℤ_[p]) ^ (expV0 p + n - 1)) • (z * z) +
          ((p : ℤ_[p]) ^ (expV0 p + n)) • (r * z))
    rw [neg_add, add_comm (-a), expScaled_add, mul_assoc, hP, hExpNeg]
    simp only [zp_pow_smul_eq_mul]
    have hpow2 : (p : B) ^ (expV0 p + n) * (p : B) ^ (expV0 p + n) =
        (p : B) ^ (expV0 p + (n + 1)) * (p : B) ^ (expV0 p + n - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (1 - (p : B) ^ (expV0 p + n) * z + (p : B) ^ (expV0 p + (n + 1)) * r) *
            (1 + (p : B) ^ (expV0 p + n) * z)
        = 1 + (p : B) ^ (expV0 p + (n + 1)) * r -
            ((p : B) ^ (expV0 p + n) * (p : B) ^ (expV0 p + n)) * (z * z) +
            (p : B) ^ (expV0 p + (n + 1)) * ((p : B) ^ (expV0 p + n) * (r * z)) := by ring
      _ = 1 + (p : B) ^ (expV0 p + (n + 1)) *
            (r - (p : B) ^ (expV0 p + n - 1) * (z * z) +
              (p : B) ^ (expV0 p + n) * (r * z)) := by rw [hpow2]; ring
  let step : ∀ n : ℕ, { az : B × B // P n az } → { az : B × B // P (n + 1) az } :=
    fun n ⟨⟨a, z⟩, haz⟩ =>
      ⟨(a + ((p : ℤ_[p]) ^ n) • z, Classical.choose (hStep n a z haz)),
        Classical.choose_spec (hStep n a z haz)⟩
  let seq : ∀ n : ℕ, { az : B × B // P n az } := Nat.rec ⟨(0, y), hBase⟩ step
  let aSeq : ℕ → B := fun n => (seq n).1.1
  have haCau : ∀ n : ℕ, ∃ r : B, aSeq (n + 1) - aSeq n = ((p : ℤ_[p]) ^ n) • r := fun n =>
    ⟨(seq n).1.2, by change (aSeq n + ((p : ℤ_[p]) ^ n) • (seq n).1.2) - aSeq n = _; abel⟩
  obtain ⟨aLim, haLim⟩ := padic_limit aSeq haCau
  refine ⟨aLim, ?_⟩
  -- Show `expScaled (-aLim) * (1 + p^{v_0} • y) = 1`, then multiply by `expScaled aLim`.
  have hInv : expScaled (p := p) (-aLim) * (1 + ((p : ℤ_[p]) ^ expV0 p) • y) = 1 := by
    rw [← sub_eq_zero]
    refine padic_krull_zero (p := p) fun n => ?_
    obtain ⟨r, hr⟩ := haLim n
    have hDiff : -aLim = -(aSeq n) + ((p : ℤ_[p]) ^ n) • (-r) := by
      rw [smul_neg, ← hr]; abel
    obtain ⟨r₂, hr₂⟩ := expScaled_mod (p := p) n (-r)
    have hExpDiff : ∃ u : B, expScaled (p := p) (((p : ℤ_[p]) ^ n) • (-r)) =
        1 + ((p : ℤ_[p]) ^ n) • u := by
      refine ⟨((p : ℤ_[p]) ^ expV0 p) • (-r) + ((p : ℤ_[p]) ^ (expV0 p + 1)) • r₂, ?_⟩
      rw [smul_add, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add, add_comm n (expV0 p),
        show n + (expV0 p + 1) = expV0 p + n + 1 by omega]
      calc expScaled (((p : ℤ_[p]) ^ n) • (-r))
          = (expScaled (((p : ℤ_[p]) ^ n) • (-r)) - (1 + ((p : ℤ_[p]) ^ (expV0 p + n)) • (-r))) +
              (1 + ((p : ℤ_[p]) ^ (expV0 p + n)) • (-r)) := by abel
        _ = 1 + (((p : ℤ_[p]) ^ (expV0 p + n)) • (-r) + ((p : ℤ_[p]) ^ (expV0 p + n + 1)) • r₂) := by
            rw [hr₂]; abel
    obtain ⟨u, hu⟩ := hExpDiff
    have hPn := (seq n).2
    change expScaled (-(aSeq n)) * (1 + ((p : ℤ_[p]) ^ expV0 p) • y) =
      1 + ((p : ℤ_[p]) ^ (expV0 p + n)) • (seq n).1.2 at hPn
    rw [hDiff, expScaled_add, mul_comm (expScaled (-(aSeq n))), mul_assoc, hPn, hu]
    refine ⟨u * (1 + ((p : ℤ_[p]) ^ (expV0 p + n)) • (seq n).1.2) +
        ((p : ℤ_[p]) ^ expV0 p) • (seq n).1.2, ?_⟩
    simp only [zp_pow_smul_eq_mul]
    rw [pow_add (p : B)]
    ring
  have h1 := congrArg (expScaled (p := p) aLim * ·) hInv
  rw [← mul_assoc, ← expScaled_add, add_neg_cancel, expScaled_zero, one_mul, mul_one] at h1
  exact h1.symm

/-! ## Section 4: `p`-Adic Exponentiation on `G_p` and Full Unit-Group Theorem (Lemma 6.1) -/

/-- For any `s ≥ 1` (`s ≥ 2` for `p = 2`), `(1 + p^s • y)^p ≡ 1 (mod p^{s+1})`. -/
private lemma one_add_pow_p_step {p : ℕ} [Fact p.Prime] {A : Type}
    [CommRing A] [Algebra ℤ_[p] A] (s : ℕ) (hs : 1 ≤ s) (hs2 : p = 2 → 2 ≤ s) (y : A) :
    ∃ y' : A, (1 + ((p : ℤ_[p]) ^ s) • y) ^ p = 1 + ((p : ℤ_[p]) ^ (s + 1)) • y' := by
  have hp : p.Prime := Fact.out
  rw [zp_pow_smul_eq_mul]
  -- Reuse binomial expansion directly!
  have hBin : (1 + (p : A) ^ s * y) ^ p =
      1 + (p : A) * ((p : A) ^ s * y) +
        ∑ j ∈ Finset.Icc 2 p, ((p.choose j : ℕ) : A) * ((p : A) ^ s * y) ^ j := by
    rw [add_comm, add_pow]
    have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have h1 : 1 ∈ (Finset.range (p + 1)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]; exact ⟨by decide, by have := hp.one_lt; omega⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Nat.choose_one_right, one_pow, mul_one]
    have hSet : ((Finset.range (p + 1)).erase 0).erase 1 = Finset.Icc 2 p := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hSet]
    have hSum : ∑ j ∈ Finset.Icc 2 p, ((p : A) ^ s * y) ^ j * (p.choose j : A) =
        ∑ j ∈ Finset.Icc 2 p, (p.choose j : A) * ((p : A) ^ s * y) ^ j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hSum]
    ring
  have hDiv : ∀ j ∈ Finset.Icc 2 p,
      ∃ c : A, ((p.choose j : ℕ) : A) * ((p : A) ^ s * y) ^ j = (p : A) ^ (s + 1) * c := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hexp : s + 1 ≤ s * j := by
      by_cases hp2 : p = 2
      · have := hs2 hp2; nlinarith
      · nlinarith
    refine ⟨((p.choose j : ℕ) : A) * (p : A) ^ (s * j - (s + 1)) * y ^ j, ?_⟩
    rw [mul_pow, ← pow_mul]
    have hpow : (p : A) ^ (s * j) = (p : A) ^ (s + 1) * (p : A) ^ (s * j - (s + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hexp]
    rw [hpow]; ring
  choose c hc using hDiv
  refine ⟨y + ∑ j ∈ (Finset.Icc 2 p).attach, c j.1 j.2, ?_⟩
  rw [hBin, zp_pow_smul_eq_mul]
  have hSum : ∑ j ∈ Finset.Icc 2 p, ((p.choose j : ℕ) : A) * ((p : A) ^ s * y) ^ j =
      (p : A) ^ (s + 1) * ∑ j ∈ (Finset.Icc 2 p).attach, c j.1 j.2 := by
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 2 p)]
    exact Finset.sum_congr rfl fun j _ => hc j.1 j.2
  rw [hSum, pow_succ (p : A) s]
  ring

/-- Induction: for `u = 1 + p^{v_0} • y`, `u ^ (p ^ r) = 1 + p^{v_0 + r} • y'`. -/
private lemma one_add_pow_p_pow {p : ℕ} [Fact p.Prime] {A : Type}
    [CommRing A] [Algebra ℤ_[p] A] (r : ℕ) (u : A)
    (hu : ∃ y : A, u = 1 + ((p : ℤ_[p]) ^ expV0 p) • y) :
    ∃ y' : A, u ^ (p ^ r) = 1 + ((p : ℤ_[p]) ^ (expV0 p + r)) • y' := by
  induction r with
  | zero => simpa using hu
  | succ r ih =>
    obtain ⟨y, hy⟩ := ih
    rw [pow_succ, pow_mul, hy]
    have hs1 : 1 ≤ expV0 p + r := by simp [expV0]; split_ifs <;> omega
    have hs2 : p = 2 → 2 ≤ expV0 p + r := by intro h2; simp [expV0, h2]; omega
    simpa [Nat.add_assoc] using one_add_pow_p_step (p := p) (expV0 p + r) hs1 hs2 y

/-- Helper: `A ⧸ Ideal.span {((p : A) ^ k)}` is finite for any `Module.Finite ℤ_[p] A`. -/
private lemma finite_quotient_pow_p {p : ℕ} [Fact p.Prime] {A : Type}
    [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] (k : ℕ) :
    Finite (A ⧸ Ideal.span {((p : A) ^ k)}) := by
  have hp : p.Prime := Fact.out
  let I : Ideal A := Ideal.span {((p : A) ^ k)}
  have : Module.Finite ℤ_[p] (A ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ_[p] I).toLinearMap Ideal.Quotient.mk_surjective
  have hTors : ∀ x : A ⧸ I, ∃ c : ℤ_[p], c ≠ 0 ∧ c • x = 0 := fun x => by
    refine ⟨(p : ℤ_[p]) ^ k, pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero), ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (((p : ℤ_[p]) ^ k) • a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, zp_pow_smul_eq_mul]
    exact Ideal.mul_mem_right a I (Ideal.subset_span (Set.mem_singleton _))
  exact (finite_zp_torsion_bounded hTors).2

/-- Lemma 6.1 & Appendix A.2 (Unit Group of a Finite Commutative `ℤ_p`-Algebra). -/
theorem unit_group_finite_zp_algebra :
    ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A],
      (let q₀ : ℕ := if p = 2 then 4 else p
       ∀ y : A, (∃ a : A, y = ((p * q₀ : ℕ) : A) * a) →
         IsUnit (1 + y) ∧ ∃ x : A, (∃ b : A, x = (q₀ : A) * b) ∧ (1 + x) ^ p = 1 + y) ∧
      ∃ (T : Type) (_ : AddCommGroup T), Finite T ∧
        Nonempty (Additive Aˣ ≃+
          (Fin (Module.finrank ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] A)) → ℤ_[p]) × T) := by
  intro p _ A _ _ _
  have hp : p.Prime := Fact.out
  refine ⟨hensel_pth_power_inclusion (p := p) (A := A), ?_⟩
  -- Step 1: Torsion ideal `torsI : Ideal A` and free quotient `Abar = A ⧸ torsI ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p])`
  obtain ⟨d, K, T_A, hTAFin, hTAKill, hdRank, ⟨eSplitA⟩⟩ := finite_zp_module_decomp (p := p) A
  let torsI : Ideal A :=
    { carrier := { x : A | ∃ c : ℤ_[p], c ≠ 0 ∧ c • x = 0 }
      add_mem' := by
        rintro x y ⟨c₁, hc₁, hx⟩ ⟨c₂, hc₂, hy⟩
        refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
        rw [smul_add, mul_comm c₁ c₂, mul_smul, hx, smul_zero, zero_add, mul_comm c₂ c₁, mul_smul, hy, smul_zero]
      zero_mem' := ⟨1, one_ne_zero, smul_zero 1⟩
      smul_mem' := by
        rintro a x ⟨c, hc, hx⟩
        refine ⟨c, hc, ?_⟩
        change c • (a * x) = 0
        rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, hx, mul_zero] }
  have hTorsI_iff : ∀ x : A, x ∈ torsI ↔ (eSplitA x).1 = 0 := by
    intro x
    constructor
    · rintro ⟨c, hc, hcx⟩
      funext i
      have hi := congrArg (fun z => (eSplitA z).1 i) hcx
      rw [map_smul, map_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hc
    · intro h1
      refine ⟨(p : ℤ_[p]) ^ K, pow_ne_zero K (Nat.cast_ne_zero.mpr hp.ne_zero), ?_⟩
      apply eSplitA.injective
      rw [map_smul, map_zero]
      ext i
      · simp [h1]
      · exact congrArg Subtype.val (hTAKill (eSplitA x).2)
  have hTorsFin : Finite torsI := by
    have hinj : Function.Injective (fun x : torsI => (eSplitA x.1).2) := by
      intro x₁ x₂ h
      apply Subtype.ext
      apply eSplitA.injective
      exact Prod.ext (((hTorsI_iff x₁.1).mp x₁.2).trans ((hTorsI_iff x₂.1).mp x₂.2).symm) h
    have : Finite T_A := hTAFin
    exact Finite.of_injective _ hinj
  -- Quotient `Abar = A ⧸ torsI` is a finite free torsion-free `ℤ_[p]`-algebra of rank `d`.
  let Abar := A ⧸ torsI
  let mkBar : A →+* Abar := Ideal.Quotient.mk torsI
  have : Module.Finite ℤ_[p] Abar :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ_[p] torsI).toLinearMap Ideal.Quotient.mk_surjective
  have hAbarTF : Module.IsTorsionFree ℤ_[p] Abar := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c x hcx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      change mkBar a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hmem : c • a ∈ torsI := (Ideal.Quotient.eq_zero_iff_mem).mp hcx
      obtain ⟨c', hc', hcc'⟩ := hmem
      exact ⟨c' * c, mul_ne_zero hc' hc, by rw [mul_smul]; exact hcc'⟩
  let eAbarMap : Abar →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
    Submodule.liftQ (torsI.restrictScalars ℤ_[p]) ((LinearMap.fst ℤ_[p] _ _).comp eSplitA.toLinearMap)
      (fun x hx => (hTorsI_iff x).mp hx)
  have heAbarBij : Function.Bijective eAbarMap := by
    constructor
    · intro x₁ x₂ h
      obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      change mkBar a₁ = mkBar a₂
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hTorsI_iff, map_sub]
      exact sub_eq_zero.mpr h
    · intro v
      exact ⟨mkBar (eSplitA.symm (v, 0)), by change (eSplitA (eSplitA.symm (v, 0))).1 = v; simp⟩
  let eAbar : Abar ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := LinearEquiv.ofBijective eAbarMap heAbarBij
  -- Step 2: Principal congruence subgroup `V = 1 + p^{v_0} A ≤ Aˣ` of finite index `m = p^a * m'`
  let I0 : Ideal A := Ideal.span {((p : A) ^ expV0 p)}
  let q0Hom : Aˣ →* (A ⧸ I0)ˣ := Units.map (Ideal.Quotient.mk I0).toMonoidHom
  let V : Subgroup Aˣ := q0Hom.ker
  have hV_mem : ∀ u : Aˣ, u ∈ V ↔ ∃ y : A, (u : A) = 1 + ((p : ℤ_[p]) ^ expV0 p) • y := by
    intro u
    have hiff : u ∈ V ↔ Ideal.Quotient.mk I0 (u : A) = 1 := by
      change q0Hom u = 1 ↔ _
      exact Units.ext_iff
    rw [hiff, ← map_one (Ideal.Quotient.mk I0), ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [zp_pow_smul_eq_mul]; linear_combination hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [hy, zp_pow_smul_eq_mul]; ring⟩
  have hQuotVFin : Finite (Aˣ ⧸ V) := by
    have : Finite (A ⧸ I0) := finite_quotient_pow_p (p := p) (expV0 p)
    have : Finite (A ⧸ I0)ˣ := Finite.of_injective Units.val Units.val_injective
    have hinj : Function.Injective (QuotientGroup.kerLift q0Hom) := QuotientGroup.kerLift_injective q0Hom
    exact Finite.of_injective _ hinj
  set m : ℕ := Nat.card (Aˣ ⧸ V)
  have hmPos : 0 < m := Nat.card_pos
  set a : ℕ := padicValNat p m
  set m' : ℕ := m / p ^ a
  have hmDecomp : p ^ a * m' = m := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hm'Pos : 0 < m' := Nat.pos_of_ne_zero fun hzero => by
    rw [hzero, mul_zero] at hmDecomp
    omega
  have hCop : Nat.Coprime p m' := by
    rw [hp.coprime_iff_not_dvd]
    intro hpm'
    have hdvd : p ^ (a + 1) ∣ m := by
      obtain ⟨k, hk⟩ := hpm'
      exact ⟨k, by rw [← hmDecomp, hk, pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le (by omega)).mp hdvd
    omega
  -- Step 3: `Gp = {u ∈ Aˣ | u^(p^a) ∈ V}` and `Gnp = {u ∈ Aˣ | u^m' = 1}`, with `ℤ_[p]`-action on `Gp`!
  let Gp : Subgroup Aˣ :=
    { carrier := { u : Aˣ | u ^ (p ^ a) ∈ V }
      mul_mem' := fun hu hv => by change (_ * _) ^ (p ^ a) ∈ V; rw [mul_pow]; exact V.mul_mem hu hv
      one_mem' := by simp [V.one_mem]
      inv_mem' := fun hu => by change _⁻¹ ^ (p ^ a) ∈ V; rw [inv_pow]; exact V.inv_mem hu }
  let Gnp : Subgroup Aˣ :=
    { carrier := { u : Aˣ | u ^ m' = 1 }
      mul_mem' := fun hu hv => by change (_ * _) ^ m' = 1; rw [mul_pow, hu, hv, mul_one]
      one_mem' := by simp
      inv_mem' := fun hu => by change _⁻¹ ^ m' = 1; rw [inv_pow, hu, inv_one] }
  have hGp_pow_step : ∀ (u : Gp) (r : ℕ),
      ∃ y : A, ((u.1 ^ (p ^ (a + r)) : Aˣ) : A) = 1 + ((p : ℤ_[p]) ^ (expV0 p + r)) • y := by
    intro u r
    have h1 : ∃ y : A, ((u.1 ^ (p ^ a) : Aˣ) : A) = 1 + ((p : ℤ_[p]) ^ expV0 p) • y :=
      (hV_mem (u.1 ^ (p ^ a))).mp u.2
    have h2 := one_add_pow_p_pow (p := p) r ((u.1 ^ (p ^ a) : Aˣ) : A) h1
    simpa only [← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add] using h2
  -- Auxiliary: for `u : Gp` and `n₁ ≡ n₂ (mod p^(a + r))`, `(u^n₁ : A) - (u^n₂ : A)` is divisible by `p^r`!
  have hGp_congr : ∀ (u : Gp) (r n₁ n₂ : ℕ), p ^ (a + r) ∣ (n₁ - n₂) → n₂ ≤ n₁ →
      ∃ y : A, ((u.1 ^ n₁ : Aˣ) : A) - ((u.1 ^ n₂ : Aˣ) : A) = ((p : ℤ_[p]) ^ r) • y := by
    intro u r n₁ n₂ hdvd hle
    obtain ⟨k, hk⟩ := hdvd
    obtain ⟨y, hy⟩ := hGp_pow_step u r
    have hn1 : n₁ = n₂ + p ^ (a + r) * k := by omega
    -- `(1 + p^{v_0 + r} • y)^k = 1 + p^{v_0 + r} • y'`
    have hpowk : ∀ t : ℕ, ∃ y' : A, (1 + ((p : ℤ_[p]) ^ (expV0 p + r)) • y) ^ t =
        1 + ((p : ℤ_[p]) ^ (expV0 p + r)) • y' := by
      intro t
      induction t with
      | zero => exact ⟨0, by simp⟩
      | succ t ih =>
        obtain ⟨y', hy'⟩ := ih
        refine ⟨y' + y + ((p : ℤ_[p]) ^ (expV0 p + r)) • (y' * y), ?_⟩
        rw [pow_succ, hy']
        simp only [zp_pow_smul_eq_mul]
        ring
    obtain ⟨y', hy'⟩ := hpowk k
    refine ⟨((u.1 ^ n₂ : Aˣ) : A) * (((p : ℤ_[p]) ^ expV0 p) • y'), ?_⟩
    rw [hn1, pow_add, pow_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, hy, hy']
    simp only [zp_pow_smul_eq_mul]
    rw [pow_add (p : A)]
    ring
  -- `p`-adic power limit `zpowVal c u : A` for `c : ℤ_[p]` and `u : Gp`.
  have hZpowExists : ∀ (c : ℤ_[p]) (u : Gp),
      ∃ x : A, ∀ r : ℕ, ∃ y : A, x - ((u.1 ^ (c.appr (a + r)) : Aˣ) : A) = ((p : ℤ_[p]) ^ r) • y := by
    intro c u
    refine padic_limit (p := p) (fun r => ((u.1 ^ (c.appr (a + r)) : Aˣ) : A)) fun r => ?_
    have hle : c.appr (a + r) ≤ c.appr (a + (r + 1)) :=
      PadicInt.appr_mono c (show a + r ≤ a + (r + 1) by omega)
    have hdvd : p ^ (a + r) ∣ (c.appr (a + (r + 1)) - c.appr (a + r)) :=
      PadicInt.dvd_appr_sub_appr c (a + r) (a + (r + 1)) (by omega)
    exact hGp_congr u r _ _ hdvd hle
  let zpowVal : ℤ_[p] → Gp → A := fun c u => Classical.choose (hZpowExists c u)
  have hzpowVal_spec : ∀ (c : ℤ_[p]) (u : Gp) (r : ℕ),
      ∃ y : A, zpowVal c u - ((u.1 ^ (c.appr (a + r)) : Aˣ) : A) = ((p : ℤ_[p]) ^ r) • y :=
    fun c u => Classical.choose_spec (hZpowExists c u)
  have hToZModPow_appr : ∀ (c : ℤ_[p]) (n : ℕ),
      PadicInt.toZModPow n c = ((c.appr n : ℕ) : ZMod (p ^ n)) := by
    intro c n
    have hsub : PadicInt.toZModPow n (c - (c.appr n : ℤ_[p])) = 0 := by
      change (c - (c.appr n : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow n)
      rw [PadicInt.ker_toZModPow]
      exact PadicInt.appr_spec n c
    rw [map_sub, map_natCast, sub_eq_zero] at hsub
    exact hsub
  -- Helper: congruence `c.appr (a + r) ≡ k (mod p^(a + r))` implies `zpowVal c u ≡ u^k (mod p^r)`
  have hzpowVal_mod_nat : ∀ (c : ℤ_[p]) (u : Gp) (r k : ℕ),
      PadicInt.toZModPow (a + r) c = (k : ZMod (p ^ (a + r))) →
      ∃ y : A, zpowVal c u - ((u.1 ^ k : Aˣ) : A) = ((p : ℤ_[p]) ^ r) • y := by
    intro c u r k hmod
    have hApprMod : ((c.appr (a + r) : ℕ) : ZMod (p ^ (a + r))) = (k : ZMod (p ^ (a + r))) :=
      (hToZModPow_appr c (a + r)).symm.trans hmod
    have hCong : c.appr (a + r) ≡ k [MOD p ^ (a + r)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hApprMod
    obtain ⟨y₁, hy₁⟩ := hzpowVal_spec c u r
    have hdiff : ∃ y₂ : A, ((u.1 ^ (c.appr (a + r)) : Aˣ) : A) - ((u.1 ^ k : Aˣ) : A) =
        ((p : ℤ_[p]) ^ r) • y₂ := by
      by_cases hle : k ≤ c.appr (a + r)
      · exact hGp_congr u r _ _ ((Nat.modEq_iff_dvd' hle).mp hCong.symm) hle
      · have hle' : c.appr (a + r) ≤ k := le_of_not_ge hle
        obtain ⟨y₂, hy₂⟩ := hGp_congr u r _ _ ((Nat.modEq_iff_dvd' hle').mp hCong) hle'
        exact ⟨-y₂, by rw [smul_neg, ← hy₂]; abel⟩
    obtain ⟨y₂, hy₂⟩ := hdiff
    exact ⟨y₁ + y₂, by rw [smul_add, ← hy₁, ← hy₂]; abel⟩
  have hzpowVal_nat : ∀ (k : ℕ) (u : Gp), zpowVal (k : ℤ_[p]) u = ((u.1 ^ k : Aˣ) : A) := by
    intro k u
    rw [← sub_eq_zero]
    refine padic_krull_zero (p := p) fun r => hzpowVal_mod_nat (k : ℤ_[p]) u r k (by simp)
  have hzpowVal_add : ∀ (c₁ c₂ : ℤ_[p]) (u : Gp),
      zpowVal (c₁ + c₂) u = zpowVal c₁ u * zpowVal c₂ u := by
    intro c₁ c₂ u
    rw [← sub_eq_zero]
    refine padic_krull_zero (p := p) fun r => ?_
    obtain ⟨y₁, hy₁⟩ := hzpowVal_spec c₁ u r
    obtain ⟨y₂, hy₂⟩ := hzpowVal_spec c₂ u r
    have hMod : PadicInt.toZModPow (a + r) (c₁ + c₂) =
        ((c₁.appr (a + r) + c₂.appr (a + r) : ℕ) : ZMod (p ^ (a + r))) := by
      rw [map_add, Nat.cast_add, hToZModPow_appr, hToZModPow_appr]
    obtain ⟨y₃, hy₃⟩ := hzpowVal_mod_nat (c₁ + c₂) u r (c₁.appr (a + r) + c₂.appr (a + r)) hMod
    refine ⟨y₃ - y₁ * zpowVal c₂ u - ((u.1 ^ (c₁.appr (a + r)) : Aˣ) : A) * y₂, ?_⟩
    have hpow : ((u.1 ^ (c₁.appr (a + r) + c₂.appr (a + r)) : Aˣ) : A) =
        ((u.1 ^ (c₁.appr (a + r)) : Aˣ) : A) * ((u.1 ^ (c₂.appr (a + r)) : Aˣ) : A) := by
      rw [pow_add, Units.val_mul]
    rw [hpow] at hy₃
    have hAlg : zpowVal (c₁ + c₂) u - zpowVal c₁ u * zpowVal c₂ u =
        (zpowVal (c₁ + c₂) u - ((u.1 ^ (c₁.appr (a + r)) : Aˣ) : A) * ((u.1 ^ (c₂.appr (a + r)) : Aˣ) : A)) -
        (zpowVal c₁ u - ((u.1 ^ (c₁.appr (a + r)) : Aˣ) : A)) * zpowVal c₂ u -
        ((u.1 ^ (c₁.appr (a + r)) : Aˣ) : A) * (zpowVal c₂ u - ((u.1 ^ (c₂.appr (a + r)) : Aˣ) : A)) := by
      ring
    rw [hAlg, hy₃, hy₁, hy₂]
    simp only [zp_pow_smul_eq_mul]
    ring
  have hzpowVal_mul_arg : ∀ (c : ℤ_[p]) (u v : Gp),
      zpowVal c (u * v) = zpowVal c u * zpowVal c v := by
    intro c u v
    rw [← sub_eq_zero]
    refine padic_krull_zero (p := p) fun r => ?_
    obtain ⟨y₁, hy₁⟩ := hzpowVal_spec c u r
    obtain ⟨y₂, hy₂⟩ := hzpowVal_spec c v r
    obtain ⟨y₃, hy₃⟩ := hzpowVal_spec c (u * v) r
    have hpow : (((u * v).1 ^ (c.appr (a + r)) : Aˣ) : A) =
        ((u.1 ^ (c.appr (a + r)) : Aˣ) : A) * ((v.1 ^ (c.appr (a + r)) : Aˣ) : A) := by
      change (((u.1 * v.1) ^ (c.appr (a + r)) : Aˣ) : A) = _
      rw [mul_pow, Units.val_mul]
    rw [hpow] at hy₃
    refine ⟨y₃ - y₁ * zpowVal c v - ((u.1 ^ (c.appr (a + r)) : Aˣ) : A) * y₂, ?_⟩
    have hAlg : zpowVal c (u * v) - zpowVal c u * zpowVal c v =
        (zpowVal c (u * v) - ((u.1 ^ (c.appr (a + r)) : Aˣ) : A) * ((v.1 ^ (c.appr (a + r)) : Aˣ) : A)) -
        (zpowVal c u - ((u.1 ^ (c.appr (a + r)) : Aˣ) : A)) * zpowVal c v -
        ((u.1 ^ (c.appr (a + r)) : Aˣ) : A) * (zpowVal c v - ((v.1 ^ (c.appr (a + r)) : Aˣ) : A)) := by
      ring
    rw [hAlg, hy₃, hy₁, hy₂]
    simp only [zp_pow_smul_eq_mul]
    ring
  -- `zpowVal c u` is a unit AND lies in `Gp` (and if `u ∈ V`, lies in `V`)!
  have hzpowVal_zero : ∀ u : Gp, zpowVal 0 u = 1 := fun u => by
    rw [← Nat.cast_zero, hzpowVal_nat]; simp
  let zpowUnit : ℤ_[p] → Gp → Aˣ := fun c u =>
    { val := zpowVal c u
      inv := zpowVal (-c) u
      val_inv := by rw [← hzpowVal_add, add_neg_cancel, hzpowVal_zero]
      inv_val := by rw [← hzpowVal_add, neg_add_cancel, hzpowVal_zero] }
  have hzpowUnit_mem_V : ∀ (c : ℤ_[p]) (u : Gp), u.1 ∈ V → zpowUnit c u ∈ V := by
    intro c u huV
    rw [hV_mem]
    obtain ⟨y₁, hy₁⟩ := hzpowVal_spec c u (expV0 p)
    have hPowV : u.1 ^ (c.appr (a + expV0 p)) ∈ V := V.pow_mem huV _
    obtain ⟨y₂, hy₂⟩ := (hV_mem _).mp hPowV
    refine ⟨y₁ + y₂, ?_⟩
    change zpowVal c u = _
    rw [smul_add, ← hy₁]
    calc zpowVal c u = (zpowVal c u - ((u.1 ^ (c.appr (a + expV0 p)) : Aˣ) : A)) +
          ((u.1 ^ (c.appr (a + expV0 p)) : Aˣ) : A) := by abel
      _ = 1 + ((zpowVal c u - ((u.1 ^ (c.appr (a + expV0 p)) : Aˣ) : A)) +
            ((p : ℤ_[p]) ^ expV0 p) • y₂) := by rw [hy₂]; abel
  have hzpowUnit_pow_nat : ∀ (c : ℤ_[p]) (u : Gp) (k : ℕ),
      (zpowUnit c u) ^ k = zpowUnit ((k : ℤ_[p]) * c) u := by
    intro c u k
    induction k with
    | zero =>
      apply Units.ext
      simp only [pow_zero, Units.val_one, Nat.cast_zero, zero_mul]
      exact (hzpowVal_zero u).symm
    | succ k ih =>
      apply Units.ext
      rw [pow_succ, Units.val_mul, ih]
      change zpowVal ((k : ℤ_[p]) * c) u * zpowVal c u = zpowVal (((k + 1 : ℕ) : ℤ_[p]) * c) u
      rw [← hzpowVal_add, Nat.cast_succ, add_mul, one_mul]
  let zpowP : ℤ_[p] → Gp → Gp := fun c u =>
    ⟨zpowUnit c u, by
      change (zpowUnit c u) ^ (p ^ a) ∈ V
      rw [hzpowUnit_pow_nat]
      have hpa : zpowUnit (((p ^ a : ℕ) : ℤ_[p]) * c) u = zpowUnit c ⟨u.1 ^ (p ^ a), V.pow_mem u.2 _⟩ := by
        -- Compare via `padic_krull_zero`!
        apply Units.ext
        change zpowVal (((p ^ a : ℕ) : ℤ_[p]) * c) u = zpowVal c ⟨u.1 ^ (p ^ a), V.pow_mem u.2 _⟩
        rw [← sub_eq_zero]
        refine padic_krull_zero (p := p) fun r => ?_
        obtain ⟨y₂, hy₂⟩ := hzpowVal_spec c ⟨u.1 ^ (p ^ a), V.pow_mem u.2 _⟩ r
        have hMod : PadicInt.toZModPow (a + r) (((p ^ a : ℕ) : ℤ_[p]) * c) =
            ((p ^ a * c.appr (a + r) : ℕ) : ZMod (p ^ (a + r))) := by
          rw [map_mul, map_natCast, Nat.cast_mul, hToZModPow_appr]
        obtain ⟨y₁, hy₁⟩ := hzpowVal_mod_nat (((p ^ a : ℕ) : ℤ_[p]) * c) u r (p ^ a * c.appr (a + r)) hMod
        have hEqPow : ((u.1 ^ (p ^ a * c.appr (a + r)) : Aˣ) : A) =
            ((((u.1 ^ (p ^ a)) ^ (c.appr (a + r)) : Aˣ)) : A) := by rw [pow_mul]
        rw [hEqPow] at hy₁
        exact ⟨y₁ - y₂, by rw [smul_sub, ← hy₁, ← hy₂]; abel⟩
      rw [hpa]
      exact hzpowUnit_mem_V c ⟨u.1 ^ (p ^ a), V.pow_mem u.2 _⟩ u.2⟩
  have hzpowP_mul_scalar : ∀ (c₁ c₂ : ℤ_[p]) (u : Gp), zpowP (c₁ * c₂) u = zpowP c₁ (zpowP c₂ u) := by
    intro c₁ c₂ u
    apply Subtype.ext; apply Units.ext
    change zpowVal (c₁ * c₂) u = zpowVal c₁ (zpowP c₂ u)
    rw [← sub_eq_zero]
    refine padic_krull_zero (p := p) fun r => ?_
    obtain ⟨y₂, hy₂⟩ := hzpowVal_spec c₁ (zpowP c₂ u) r
    have hPowEq : (((zpowP c₂ u).1 ^ (c₁.appr (a + r)) : Aˣ) : A) =
        zpowVal (((c₁.appr (a + r) : ℕ) : ℤ_[p]) * c₂) u :=
      congrArg Units.val (hzpowUnit_pow_nat c₂ u (c₁.appr (a + r)))
    rw [hPowEq] at hy₂
    have hMod1 : PadicInt.toZModPow (a + r) (c₁ * c₂) =
        ((c₁.appr (a + r) * c₂.appr (a + r) : ℕ) : ZMod (p ^ (a + r))) := by
      rw [map_mul, Nat.cast_mul, hToZModPow_appr, hToZModPow_appr]
    have hMod2 : PadicInt.toZModPow (a + r) (((c₁.appr (a + r) : ℕ) : ℤ_[p]) * c₂) =
        ((c₁.appr (a + r) * c₂.appr (a + r) : ℕ) : ZMod (p ^ (a + r))) := by
      rw [map_mul, map_natCast, Nat.cast_mul, hToZModPow_appr]
    obtain ⟨y₁, hy₁⟩ := hzpowVal_mod_nat (c₁ * c₂) u r (c₁.appr (a + r) * c₂.appr (a + r)) hMod1
    obtain ⟨y₃, hy₃⟩ := hzpowVal_mod_nat (((c₁.appr (a + r) : ℕ) : ℤ_[p]) * c₂) u r
      (c₁.appr (a + r) * c₂.appr (a + r)) hMod2
    exact ⟨y₁ - y₂ - y₃, by rw [smul_sub, smul_sub, ← hy₁, ← hy₂, ← hy₃]; abel⟩
  -- Equip `Additive Gp` with `Module ℤ_[p]`!
  let instModGp : Module ℤ_[p] (Additive Gp) :=
    { smul := fun c x => Additive.ofMul (zpowP c (Additive.toMul x))
      one_smul := fun x => by
        change Additive.ofMul (zpowP 1 (Additive.toMul x)) = x
        apply Additive.toMul.injective
        apply Subtype.ext; apply Units.ext
        change zpowVal ((1 : ℕ) : ℤ_[p]) (Additive.toMul x) = ((Additive.toMul x).1 : A)
        rw [hzpowVal_nat, pow_one]
      mul_smul := fun c₁ c₂ x => by
        change Additive.ofMul (zpowP (c₁ * c₂) (Additive.toMul x)) =
          Additive.ofMul (zpowP c₁ (zpowP c₂ (Additive.toMul x)))
        rw [hzpowP_mul_scalar]
      smul_zero := fun c => by
        change Additive.ofMul (zpowP c 1) = Additive.ofMul 1
        congr 1; apply Subtype.ext; apply Units.ext
        change zpowVal c 1 = 1
        rw [← sub_eq_zero]
        refine padic_krull_zero (p := p) fun r => ?_
        obtain ⟨y, hy⟩ := hzpowVal_spec c 1 r
        exact ⟨y, by simpa using hy⟩
      smul_add := fun c x y => by
        change Additive.ofMul (zpowP c (Additive.toMul x * Additive.toMul y)) =
          Additive.ofMul (zpowP c (Additive.toMul x) * zpowP c (Additive.toMul y))
        congr 1; apply Subtype.ext; apply Units.ext
        exact hzpowVal_mul_arg c (Additive.toMul x) (Additive.toMul y)
      add_smul := fun c₁ c₂ x => by
        change Additive.ofMul (zpowP (c₁ + c₂) (Additive.toMul x)) =
          Additive.ofMul (zpowP c₁ (Additive.toMul x) * zpowP c₂ (Additive.toMul x))
        congr 1; apply Subtype.ext; apply Units.ext
        exact hzpowVal_add c₁ c₂ (Additive.toMul x)
      zero_smul := fun x => by
        change Additive.ofMul (zpowP 0 (Additive.toMul x)) = Additive.ofMul 1
        congr 1; apply Subtype.ext; apply Units.ext
        change zpowVal ((0 : ℕ) : ℤ_[p]) (Additive.toMul x) = 1
        rw [hzpowVal_nat]; simp }
  let _ : Module ℤ_[p] (Additive Gp) := instModGp
  -- Step 4: Sylow decomposition `Aˣ ≃* Gp × Gnp` with `Finite Gnp`!
  have hm'Unit : IsUnit (m' : ℤ_[p]) := by
    by_contra hnu
    have hd : (p : ℤ_[p]) ∣ (m' : ℤ_[p]) :=
      (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hnu)
    have hmod : PadicInt.toZMod (m' : ℤ_[p]) = 0 := by
      obtain ⟨y, hy⟩ := hd; rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_natCast] at hmod
    exact (hp.coprime_iff_not_dvd.mp hCop) ((ZMod.natCast_eq_zero_iff m' p).mp hmod)
  have hV_m'_bij : ∀ v : Aˣ, v ∈ V → ∃! w : Aˣ, w ∈ V ∧ w ^ m' = v := by
    intro v hv
    let vGp : Gp := ⟨v, V.pow_mem hv _⟩
    let wGp : Gp := zpowP ((hm'Unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) vGp
    have hwV : wGp.1 ∈ V := hzpowUnit_mem_V _ vGp hv
    have hwPow : wGp.1 ^ m' = v := by
      have h1 : wGp ^ m' = zpowP ((m' : ℤ_[p]) * ((hm'Unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) vGp := by
        apply Subtype.ext; exact hzpowUnit_pow_nat _ vGp m'
      have hmul : (m' : ℤ_[p]) * ((hm'Unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
        simp
      rw [hmul] at h1
      have h1' : zpowP 1 vGp = vGp := by
        apply Subtype.ext; apply Units.ext
        change zpowVal ((1 : ℕ) : ℤ_[p]) vGp = (v : A)
        rw [hzpowVal_nat, pow_one]
      exact congrArg Subtype.val (h1.trans h1')
    refine ⟨wGp.1, ⟨hwV, hwPow⟩, ?_⟩
    rintro w' ⟨hw'V, hw'Pow⟩
    let w'Gp : Gp := ⟨w', V.pow_mem hw'V _⟩
    have hEq : zpowP (m' : ℤ_[p]) w'Gp = vGp := by
      apply Subtype.ext; apply Units.ext
      change zpowVal (m' : ℤ_[p]) w'Gp = (v : A)
      rw [hzpowVal_nat]; exact congrArg Units.val hw'Pow
    have h2 := congrArg (zpowP ((hm'Unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) hEq
    rw [← hzpowP_mul_scalar] at h2
    have hmul : ((hm'Unit.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (m' : ℤ_[p]) = 1 := by
      simp
    rw [hmul] at h2
    have h1' : zpowP 1 w'Gp = w'Gp := by
      apply Subtype.ext; apply Units.ext
      change zpowVal ((1 : ℕ) : ℤ_[p]) w'Gp = (w' : A)
      rw [hzpowVal_nat, pow_one]
    exact congrArg Subtype.val (h1'.symm.trans h2)
  have hCopPow : Nat.Coprime (p ^ a) m' := hCop.pow_left a
  have hBez : (1 : ℤ) = ((p ^ a : ℕ) : ℤ) * Nat.gcdA (p ^ a) m' + (m' : ℤ) * Nat.gcdB (p ^ a) m' := by
    have := Nat.gcd_eq_gcd_ab (p ^ a) m'
    rw [hCopPow.gcd_eq_one, Nat.cast_one] at this
    exact this
  set sB : ℤ := Nat.gcdA (p ^ a) m'
  set tB : ℤ := Nat.gcdB (p ^ a) m'
  have hLagrange : ∀ u : Aˣ, u ^ m ∈ V := fun u => by
    have hq : (QuotientGroup.mk u : Aˣ ⧸ V) ^ m = 1 := by
      let _ : Fintype (Aˣ ⧸ V) := Fintype.ofFinite (Aˣ ⧸ V)
      change (QuotientGroup.mk u : Aˣ ⧸ V) ^ Nat.card (Aˣ ⧸ V) = 1
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    exact hq
  let mulSplit : Gp × Gnp →* Aˣ :=
    { toFun := fun uv => uv.1.1 * uv.2.1
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        ac_rfl }
  have hMulSplitBij : Function.Bijective mulSplit := by
    constructor
    · intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      have hEq : (u₁.1 * u₂.1⁻¹) = (v₂.1 * v₁.1⁻¹) := by
        change u₁.1 * v₁.1 = u₂.1 * v₂.1 at h
        calc u₁.1 * u₂.1⁻¹ = (u₁.1 * v₁.1) * v₁.1⁻¹ * u₂.1⁻¹ := by group
          _ = (u₂.1 * v₂.1) * v₁.1⁻¹ * u₂.1⁻¹ := by rw [h]
          _ = (u₂.1 * u₂.1⁻¹) * (v₂.1 * v₁.1⁻¹) := by ac_rfl
          _ = v₂.1 * v₁.1⁻¹ := by rw [mul_inv_cancel, one_mul]
      set w := u₁.1 * u₂.1⁻¹
      have hwGp : w ∈ Gp := Gp.mul_mem u₁.2 (Gp.inv_mem u₂.2)
      have hwGnp : w ∈ Gnp := hEq ▸ Gnp.mul_mem v₂.2 (Gnp.inv_mem v₁.2)
      have hwpa : w ^ (p ^ a) = 1 :=
        (hV_m'_bij 1 V.one_mem).unique
          ⟨hwGp, by rw [← pow_mul, mul_comm, pow_mul, hwGnp, one_pow]⟩
          ⟨V.one_mem, one_pow _⟩
      have hw1 : w = 1 := by
        have h1 : w ^ (1 : ℤ) = (w ^ (p ^ a)) ^ sB * (w ^ m') ^ tB := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hBez]
        rw [zpow_one, hwpa, hwGnp, one_zpow, one_zpow, mul_one] at h1
        exact h1
      have huEq : u₁ = u₂ := Subtype.ext (mul_inv_eq_one.mp hw1)
      have hvEq : v₁ = v₂ := Subtype.ext (mul_inv_eq_one.mp (hEq.symm.trans hw1)).symm
      exact Prod.ext huEq hvEq
    · intro u
      have hum : (u ^ (p ^ a)) ^ m' ∈ V := by rw [← pow_mul, hmDecomp]; exact hLagrange u
      obtain ⟨v, ⟨hvV, hvPow⟩, _⟩ := hV_m'_bij ((u ^ (p ^ a)) ^ m') hum
      refine ⟨(⟨u ^ (tB * m') * v ^ sB, ?_⟩, ⟨u ^ (sB * ((p ^ a : ℕ) : ℤ)) * v ^ (-sB), ?_⟩), ?_⟩
      · change (u ^ (tB * m') * v ^ sB) ^ (p ^ a) ∈ V
        rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        refine V.mul_mem ?_ (V.zpow_mem hvV _)
        have h1 : u ^ (tB * (m' : ℤ) * ((p ^ a : ℕ) : ℤ)) = (u ^ m) ^ tB := by
          rw [← zpow_natCast, ← zpow_mul, ← hmDecomp, Nat.cast_mul]; congr 1; ring
        rw [h1]
        exact V.zpow_mem (hLagrange u) tB
      · change (u ^ (sB * ((p ^ a : ℕ) : ℤ)) * v ^ (-sB)) ^ m' = 1
        rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
        have h1 : u ^ (sB * ((p ^ a : ℕ) : ℤ) * (m' : ℤ)) = ((u ^ (p ^ a)) ^ m') ^ sB := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 1; ring
        have h2 : v ^ (-sB * (m' : ℤ)) = (v ^ m') ^ (-sB) := by
          rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
        rw [h1, h2, hvPow, ← zpow_add, add_neg_cancel, zpow_zero]
      · change u ^ (tB * m') * v ^ sB * (u ^ (sB * ((p ^ a : ℕ) : ℤ)) * v ^ (-sB)) = u
        calc u ^ (tB * m') * v ^ sB * (u ^ (sB * ((p ^ a : ℕ) : ℤ)) * v ^ (-sB))
            = (u ^ (sB * ((p ^ a : ℕ) : ℤ)) * u ^ (tB * m')) * (v ^ sB * v ^ (-sB)) := by ac_rfl
          _ = u ^ (sB * ((p ^ a : ℕ) : ℤ) + tB * m') * v ^ (sB + -sB) := by
                rw [← zpow_add, ← zpow_add]
          _ = u ^ (1 : ℤ) * 1 := by
                rw [add_neg_cancel, zpow_zero]; congr 2; linear_combination -hBez
          _ = u := by rw [zpow_one, mul_one]
  let eSylow : Aˣ ≃* Gp × Gnp := (MulEquiv.ofBijective mulSplit hMulSplitBij).symm
  have hGnpFin : Finite Gnp := by
    have hinj : Function.Injective (fun v : Gnp => (QuotientGroup.mk v.1 : Aˣ ⧸ V)) := by
      intro v₁ v₂ h
      rw [QuotientGroup.eq] at h
      have hmemV : v₁.1⁻¹ * v₂.1 ∈ V := h
      have hpow1 : (v₁.1⁻¹ * v₂.1) ^ m' = 1 := by
        rw [mul_pow, inv_pow, v₁.2, v₂.2, inv_one, mul_one]
      have h1 := (hV_m'_bij 1 V.one_mem).unique ⟨hmemV, hpow1⟩ ⟨V.one_mem, one_pow _⟩
      exact Subtype.ext (inv_mul_eq_one.mp h1)
    exact Finite.of_injective _ hinj
  -- Step 5: `ℤ_[p]`-linear surjection `πV : VSub →ₗ[ℤ_[p]] (Fin d → ℤ_[p])` with finite kernel!
  let VSub : Submodule ℤ_[p] (Additive Gp) :=
    { carrier := { x : Additive Gp | (Additive.toMul x).1 ∈ V }
      add_mem' := fun hx hy => V.mul_mem hx hy
      zero_mem' := V.one_mem
      smul_mem' := fun c x hx => hzpowUnit_mem_V c (Additive.toMul x) hx }
  have hExpUnique : ∀ x : VSub, ∃! b : Abar, expScaled (p := p) b = mkBar ((Additive.toMul x.1).1 : A) := by
    intro x
    obtain ⟨y, hy⟩ := (hV_mem (Additive.toMul x.1).1).mp x.2
    obtain ⟨b, hb⟩ := expScaled_surj (p := p) (mkBar y)
    have hEqBar : expScaled (p := p) b = mkBar ((Additive.toMul x.1).1 : A) := by
      rw [hb, hy, map_add, map_one, zp_pow_smul_eq_mul, zp_pow_smul_eq_mul, map_mul, map_pow, map_natCast]
    exact ⟨b, hEqBar, fun b' hb' => expScaled_inj (hb'.trans hEqBar.symm)⟩
  let logV : VSub → Abar := fun x => Classical.choose (hExpUnique x)
  have hlogV_spec : ∀ x : VSub, expScaled (p := p) (logV x) = mkBar ((Additive.toMul x.1).1 : A) :=
    fun x => (Classical.choose_spec (hExpUnique x)).1
  have hlogV_add : ∀ x y : VSub, logV (x + y) = logV x + logV y := by
    intro x y
    apply expScaled_inj (p := p)
    rw [expScaled_add, hlogV_spec, hlogV_spec, hlogV_spec, ← map_mul]
    rfl
  have hlogV_nat : ∀ (k : ℕ) (x : VSub), logV (k • x) = (k : ℤ_[p]) • logV x := by
    intro k x
    induction k with
    | zero =>
      apply expScaled_inj (p := p)
      rw [zero_nsmul, Nat.cast_zero, zero_smul, expScaled_zero, hlogV_spec]
      change mkBar 1 = 1
      exact map_one _
    | succ k ih =>
      rw [succ_nsmul, hlogV_add, ih, Nat.cast_succ, add_smul, one_smul]
  have hlogV_smul : ∀ (c : ℤ_[p]) (x : VSub), logV (c • x) = c • logV x := by
    intro c x
    rw [← sub_eq_zero]
    refine padic_krull_zero (p := p) fun r => ?_
    have hdvd : ((p : ℤ_[p]) ^ (a + r)) ∣ (c - ((c.appr (a + r) : ℕ) : ℤ_[p])) :=
      Ideal.mem_span_singleton.mp (PadicInt.appr_spec (a + r) c)
    obtain ⟨q, hq⟩ := hdvd
    have hcEq : c = ((c.appr (a + r) : ℕ) : ℤ_[p]) + ((p : ℤ_[p]) ^ r) * (((p : ℤ_[p]) ^ a) * q) := by
      rw [← mul_assoc, ← pow_add, add_comm r a]; linear_combination hq
    have hlogPow : ∀ (k : ℕ) (z : VSub), logV (((p : ℤ_[p]) ^ k) • z) = ((p : ℤ_[p]) ^ k) • logV z := by
      intro k z
      have h1 : ((p : ℤ_[p]) ^ k) • z = (p ^ k : ℕ) • z := by
        rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      rw [h1, hlogV_nat, Nat.cast_pow]
    have hlogAppr : logV (((c.appr (a + r) : ℕ) : ℤ_[p]) • x) =
        ((c.appr (a + r) : ℕ) : ℤ_[p]) • logV x := by
      rw [Nat.cast_smul_eq_nsmul]; exact hlogV_nat _ x
    refine ⟨logV ((((p : ℤ_[p]) ^ a) * q) • x) - (((p : ℤ_[p]) ^ a) * q) • logV x, ?_⟩
    conv_lhs => rw [hcEq]
    rw [add_smul, add_smul, hlogV_add, hlogAppr, mul_smul ((p : ℤ_[p]) ^ r), hlogPow,
      mul_smul ((p : ℤ_[p]) ^ r), smul_sub]
    abel
  let logVLin : VSub →ₗ[ℤ_[p]] Abar :=
    { toFun := logV
      map_add' := hlogV_add
      map_smul' := hlogV_smul }
  let πV : VSub →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
    eAbar.toLinearMap.comp logVLin
  have hπV_surj : Function.Surjective πV := by
    intro v
    set b : Abar := eAbar.symm v
    obtain ⟨ybar, hybar⟩ := expScaled_mem_one_add (p := p) b
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
    have hUnit : IsUnit (1 + ((p : ℤ_[p]) ^ expV0 p) • y) :=
      isUnit_one_add_pq0 _ ⟨((p : A) ^ (expV0 p - 1)) * y, by
        rw [zp_pow_smul_eq_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by simp [expV0]; split_ifs <;> omega)]⟩
    have huV : hUnit.unit ∈ V := (hV_mem hUnit.unit).mpr ⟨y, by simp⟩
    let uGp : Gp := ⟨hUnit.unit, V.pow_mem huV _⟩
    let xV : VSub := ⟨Additive.ofMul uGp, huV⟩
    refine ⟨xV, ?_⟩
    change eAbar (logV xV) = v
    have hlogEq : logV xV = b := by
      apply expScaled_inj (p := p)
      rw [hlogV_spec, hybar]
      change mkBar (1 + ((p : ℤ_[p]) ^ expV0 p) • y) = 1 + ((p : ℤ_[p]) ^ expV0 p) • mkBar y
      rw [map_add, map_one, zp_pow_smul_eq_mul, zp_pow_smul_eq_mul, map_mul, map_pow, map_natCast]
    rw [hlogEq, eAbar.apply_symm_apply]
  have hKerVFin : Finite πV.ker := by
    have hinj : Function.Injective (fun x : πV.ker =>
        (⟨((Additive.toMul x.1.1).1 : A) - 1, by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
          have h0 : logV x.1 = 0 := eAbar.injective (by
            have hx : πV x.1 = 0 := x.2
            exact hx.trans (map_zero eAbar).symm)
          have h1 := hlogV_spec x.1
          rw [h0, expScaled_zero] at h1
          exact sub_eq_zero.mpr h1.symm⟩ : torsI)) := by
      intro x₁ x₂ h
      have hval : ((Additive.toMul x₁.1.1).1 : A) = ((Additive.toMul x₂.1.1).1 : A) :=
        sub_left_inj.mp (congrArg Subtype.val h)
      exact Subtype.ext (Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext hval))))
    exact Finite.of_injective _ hinj
  -- Step 6: Split `Additive Gp ≃+ (Fin d → ℤ_[p]) × Tp` with `Finite Tp`!
  let Tp : Submodule ℤ_[p] (Additive Gp) := Submodule.torsion ℤ_[p] (Additive Gp)
  -- Define `fPow : Additive Gp →ₗ[ℤ_[p]] VSub` sending `x ↦ (p^a) • x`!
  have hpa_mem_V : ∀ x : Additive Gp, ((p : ℤ_[p]) ^ a) • x ∈ VSub := by
    intro x
    change (zpowP ((p : ℤ_[p]) ^ a) (Additive.toMul x)).1 ∈ V
    have hEq : (zpowP ((p : ℤ_[p]) ^ a) (Additive.toMul x)).1 = (Additive.toMul x).1 ^ (p ^ a) := by
      apply Units.ext
      change zpowVal ((p : ℤ_[p]) ^ a) (Additive.toMul x) = ((Additive.toMul x).1 ^ (p ^ a) : A)
      rw [← Nat.cast_pow, hzpowVal_nat, Units.val_pow_eq_pow_val]
    rw [hEq]
    exact (Additive.toMul x).2
  let fPow : Additive Gp →ₗ[ℤ_[p]] VSub :=
    { toFun := fun x => ⟨((p : ℤ_[p]) ^ a) • x, hpa_mem_V x⟩
      map_add' := fun x y => Subtype.ext (smul_add ((p : ℤ_[p]) ^ a) x y)
      map_smul' := fun r x => Subtype.ext (smul_comm ((p : ℤ_[p]) ^ a) r x) }
  let gMap : Additive Gp →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := πV.comp fPow
  have hKerG_eq_Tp : gMap.ker = Tp := by
    ext x
    constructor
    · intro hx
      have hmemK : fPow x ∈ πV.ker := hx
      have : Finite πV.ker := hKerVFin
      -- Pigeonhole on `n ↦ n • (fPow x)` in finite `πV.ker` gives `k > 0` with `k • (fPow x) = 0`!
      obtain ⟨n₁, n₂, hne, hEq⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun n : ℕ => (⟨n • fPow x, πV.ker.nsmul_mem hmemK n⟩ : πV.ker))
      have hExK : ∃ k : ℕ, 0 < k ∧ k • fPow x = 0 := by
        have h1 : n₁ • fPow x = n₂ • fPow x := congrArg Subtype.val hEq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨n₂ - n₁, by omega, ?_⟩
          have hadd : (n₂ - n₁) • fPow x + n₁ • fPow x = n₂ • fPow x := by
            rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
          rw [← h1] at hadd
          exact add_right_cancel (hadd.trans (zero_add _).symm)
        · refine ⟨n₁ - n₂, by omega, ?_⟩
          have hadd : (n₁ - n₂) • fPow x + n₂ • fPow x = n₁ • fPow x := by
            rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt)]
          rw [h1] at hadd
          exact add_right_cancel (hadd.trans (zero_add _).symm)
      obtain ⟨k, hkPos, hk0⟩ := hExK
      have h0Gp : ((k : ℤ_[p]) * (p : ℤ_[p]) ^ a) • x = 0 := by
        have h1 : k • (((p : ℤ_[p]) ^ a) • x) = 0 := congrArg Subtype.val hk0
        rw [mul_smul, Nat.cast_smul_eq_nsmul]
        exact h1
      refine ⟨⟨(k : ℤ_[p]) * (p : ℤ_[p]) ^ a,
        mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (pow_ne_zero a (Nat.cast_ne_zero.mpr hp.ne_zero)))⟩, h0Gp⟩
    · rintro ⟨⟨c, hc⟩, hcx⟩
      have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
      change gMap x = 0
      funext i
      have h1 : c * gMap x i = 0 := by
        have hsm := congrArg (fun v : Fin d → ℤ_[p] => v i) (gMap.map_smul c x)
        have hcx0 : c • x = 0 := hcx
        rw [hcx0, map_zero] at hsm
        exact hsm.symm
      exact (mul_eq_zero.mp h1).resolve_left hc0
  -- `Tp` is finite via the homomorphism `toQ : Tp → Aˣ ⧸ V` with kernel `≤ πV.ker`!
  have hTpFin : Finite Tp := by
    let toQ : Tp → Aˣ ⧸ V := fun x => QuotientGroup.mk (Additive.toMul x.1).1
    let kerQ : Set Tp := { x : Tp | toQ x = 1 }
    have hKerToQ : Finite kerQ := by
      have hinj : Function.Injective (fun x : kerQ =>
          (⟨⟨x.1.1, (QuotientGroup.eq_one_iff _).mp x.2⟩, by
            obtain ⟨⟨c, hc⟩, hcx⟩ := x.1.2
            have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
            have hxV : x.1.1 ∈ VSub := (QuotientGroup.eq_one_iff _).mp x.2
            change πV ⟨x.1.1, hxV⟩ = 0
            funext i
            change (πV ⟨x.1.1, hxV⟩) i = 0
            have h1 : c * (πV ⟨x.1.1, hxV⟩) i = 0 := by
              have hsm := congrArg (fun v : Fin d → ℤ_[p] => v i) (πV.map_smul c ⟨x.1.1, hxV⟩)
              have hcx' : c • x.1.1 = 0 := hcx
              have hzero : c • (⟨x.1.1, hxV⟩ : VSub) = 0 := Subtype.ext hcx'
              rw [hzero, map_zero] at hsm
              exact hsm.symm
            exact (mul_eq_zero.mp h1).resolve_left hc0⟩ : πV.ker)) := by
        intro x₁ x₂ h
        exact Subtype.ext (Subtype.ext (congrArg (fun z : πV.ker => z.1.1) h))
      exact Finite.of_injective _ hinj
    let imgQ : Set (Aˣ ⧸ V) := Set.range toQ
    have hRangeFin : Finite imgQ := inferInstance
    let s : imgQ → Tp := fun y => Classical.choose y.2
    have hs : ∀ y : imgQ, toQ (s y) = y.1 := fun y => Classical.choose_spec y.2
    let eTp : kerQ × imgQ → Tp := fun p => p.1.1 + s p.2
    have heTpSurj : Function.Surjective eTp := fun x => by
      let y : imgQ := ⟨toQ x, x, rfl⟩
      refine ⟨(⟨x - s y, by
        change QuotientGroup.mk (Additive.toMul (x - s y).1).1 = 1
        have hmul : (Additive.toMul (x - s y).1).1 =
            (Additive.toMul x.1).1 * ((Additive.toMul (s y).1).1)⁻¹ := rfl
        rw [hmul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        change toQ x * (toQ (s y))⁻¹ = 1
        rw [hs y]
        exact mul_inv_cancel (toQ x)⟩, y), ?_⟩
      change (x - s y) + s y = x; abel
    have : Finite kerQ := hKerToQ
    have : Finite imgQ := hRangeFin
    exact Finite.of_surjective eTp heTpSurj
  -- Image `W := LinearMap.range gMap ≤ (Fin d → ℤ_[p])` is free of exact rank `d`!
  let W : Submodule ℤ_[p] (Fin d → ℤ_[p]) := LinearMap.range gMap
  have : IsNoetherian ℤ_[p] (Fin d → ℤ_[p]) := isNoetherian_of_isNoetherianRing_of_finite ℤ_[p] _
  have : Module.Finite ℤ_[p] W := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)
  have : Module.Free ℤ_[p] W := Module.free_of_finite_type_torsion_free'
  have hW_finrank : Module.finrank ℤ_[p] W = d := by
    refine le_antisymm ?_ ?_
    · calc Module.finrank ℤ_[p] W ≤ Module.finrank ℤ_[p] (Fin d → ℤ_[p]) := Submodule.finrank_le W
        _ = d := Module.finrank_fin_fun ℤ_[p]
    · have hpa_mem_W : ∀ v : Fin d → ℤ_[p], ((p : ℤ_[p]) ^ a) • v ∈ W := fun v => by
        obtain ⟨xV, hxV⟩ := hπV_surj v
        refine ⟨xV.1, ?_⟩
        change πV (fPow xV.1) = ((p : ℤ_[p]) ^ a) • v
        have hEq : fPow xV.1 = ((p : ℤ_[p]) ^ a) • xV := Subtype.ext rfl
        rw [hEq, map_smul, hxV]
      let ι : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] W :=
        { toFun := fun v => ⟨((p : ℤ_[p]) ^ a) • v, hpa_mem_W v⟩
          map_add' := fun v₁ v₂ => Subtype.ext (smul_add _ v₁ v₂)
          map_smul' := fun r v => Subtype.ext (smul_comm _ r v) }
      have hιInj : Function.Injective ι := by
        intro v₁ v₂ h
        funext i
        have hi : (p : ℤ_[p]) ^ a * v₁ i = (p : ℤ_[p]) ^ a * v₂ i :=
          congrArg (fun w : W => w.1 i) h
        exact mul_left_cancel₀ (pow_ne_zero a (Nat.cast_ne_zero.mpr hp.ne_zero)) hi
      calc d = Module.finrank ℤ_[p] (Fin d → ℤ_[p]) := (Module.finrank_fin_fun ℤ_[p]).symm
        _ ≤ Module.finrank ℤ_[p] W := LinearMap.finrank_le_finrank_of_injective hιInj
  -- `W ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p])` via `Module.finBasis`!
  let bW : Module.Basis (Fin d) ℤ_[p] W := (Module.finBasis ℤ_[p] W).reindex (finCongr hW_finrank)
  let eW : W ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
    bW.repr.trans (Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] (Fin d))
  let gSurj : Additive Gp →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) := eW.toLinearMap.comp gMap.rangeRestrict
  have hgSurj_surj : Function.Surjective gSurj :=
    eW.surjective.comp gMap.surjective_rangeRestrict
  have hgSurj_ker : gSurj.ker = Tp := by
    rw [← hKerG_eq_Tp]
    ext x
    change eW (gMap.rangeRestrict x) = 0 ↔ gMap x = 0
    rw [map_eq_zero_iff eW eW.injective]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  -- Split `gSurj : Additive Gp ↠ (Fin d → ℤ_[p])`!
  let liftG : Fin d → Additive Gp := fun i => Classical.choose (hgSurj_surj (Pi.single i 1))
  have hliftG : ∀ i, gSurj (liftG i) = Pi.single i 1 := fun i =>
    Classical.choose_spec (hgSurj_surj (Pi.single i 1))
  let σG : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] Additive Gp :=
    { toFun := fun v => ∑ i : Fin d, v i • liftG i
      map_add' := fun v₁ v₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
  have hgσ : ∀ v : Fin d → ℤ_[p], gSurj (σG v) = v := fun v => by
    simp only [σG, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hliftG]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let eGp : Additive Gp ≃+ (Fin d → ℤ_[p]) × Tp :=
    { toFun := fun x =>
        (gSurj x, ⟨x - σG (gSurj x), by
          rw [← hgSurj_ker]
          change gSurj (x - σG (gSurj x)) = 0
          rw [map_sub, hgσ, sub_self]⟩)
      invFun := fun p => σG p.1 + p.2.1
      left_inv := fun x => by change σG (gSurj x) + (x - σG (gSurj x)) = x; abel
      right_inv := fun ⟨v, t⟩ => by
        have ht0 : gSurj t.1 = 0 := LinearMap.mem_ker.mp (hgSurj_ker.symm ▸ t.2)
        have hv : gSurj (σG v + t.1) = v := by rw [map_add, hgσ, ht0, add_zero]
        refine Prod.ext hv ?_
        apply Subtype.ext
        change (σG v + t.1) - σG (gSurj (σG v + t.1)) = t.1
        rw [hv]
        abel
      map_add' := fun x y => by
        refine Prod.ext (map_add gSurj x y) ?_
        apply Subtype.ext
        change (x + y) - σG (gSurj (x + y)) = (x - σG (gSurj x)) + (y - σG (gSurj y))
        rw [map_add gSurj, map_add σG]
        abel }
  -- Combine `Additive Aˣ ≃+ Additive (Gp × Gnp) ≃+ Additive Gp × Additive Gnp ≃+ (Fin d → ℤ_[p]) × (Tp × Additive Gnp)`!
  let eAddProd : Additive (Gp × Gnp) ≃+ Additive Gp × Additive Gnp :=
    { toFun := fun x => (Additive.ofMul (Additive.toMul x).1, Additive.ofMul (Additive.toMul x).2)
      invFun := fun p => Additive.ofMul (Additive.toMul p.1, Additive.toMul p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eFinal : Additive Aˣ ≃+ (Fin d → ℤ_[p]) × (Tp × Additive Gnp) :=
    (MulEquiv.toAdditive eSylow).trans <|
    eAddProd.trans <|
    (AddEquiv.prodCongr eGp (AddEquiv.refl (Additive Gnp))).trans <|
    AddEquiv.prodAssoc (M := Fin d → ℤ_[p]) (N := Tp) (P := Additive Gnp)
  have : Finite Tp := hTpFin
  have : Finite (Additive Gnp) := Finite.of_equiv Gnp Additive.ofMul
  refine ⟨Tp × Additive Gnp, inferInstance, inferInstance, ?_⟩
  rw [← hdRank]
  exact ⟨eFinal⟩

end HopkinsExoticPicard

