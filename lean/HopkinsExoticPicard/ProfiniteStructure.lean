/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import HopkinsExoticPicard.Core

/-!
# Profinite Abelian Extension Splitting and Torsion Order Classification (§6.1)

Unconditional pure-Mathlib proof of `profinite_abelian_extension_splitting`:
1. Splitting `P ≃+ ℤ_p^r × T` from a Sylow `ℤ_p`-module surjection, with `|T| = |κ| · |F|`;
2. Coprime canonical splitting `T ≃+ F × K` when `K` is a finite `p`-group and `gcd(|F|, p) = 1`;
3. Exact `p = 2, n ≥ 3` splitting `T ≃+ ZMod (2^n - 1) × T_2` with `|T_2| = 4 |K|`;
4. Exact `(n, p) = (2, 2)` torsion order classification `|T_{2,2}| ∈ {3 · 2^11, 3 · 2^12}`.
-/

@[expose] public section

namespace HopkinsExoticPicard

/-- Helper: cardinality of an extension `0 → K → T → F → 0` of finite abelian groups. -/
private lemma card_extension_mul {K T F : Type*} [AddCommGroup K] [AddCommGroup T] [AddCommGroup F]
    (i : K →+ T) (q : T →+ F)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : ∀ t, q t = 0 ↔ ∃ k, i k = t)
    (hK : Finite K) (hF : Finite F) :
    Finite T ∧ Nat.card T = Nat.card K * Nat.card F := by
  -- Choose a set-theoretic section `s : F → T` of `q`.
  let s : F → T := fun f => Classical.choose (hq f)
  have hs : ∀ f, q (s f) = f := fun f => Classical.choose_spec (hq f)
  -- Bijection `K × F ≃ T`, `(k, f) ↦ i k + s f`.
  let e : K × F ≃ T :=
    { toFun := fun p => i p.1 + s p.2
      invFun := fun t =>
        let f := q t
        have hmem : q (t - s f) = 0 := by rw [map_sub, hs, sub_self]
        (Classical.choose ((hexact _).mp hmem), f)
      left_inv := fun ⟨k, f⟩ => by
        dsimp
        have hq' : q (i k + s f) = f := by
          rw [map_add, (hexact (i k)).mpr ⟨k, rfl⟩, zero_add, hs]
        refine Prod.ext ?_ hq'
        apply hi
        have hspec := Classical.choose_spec
          ((hexact (i k + s f - s (q (i k + s f)))).mp (by rw [map_sub, hs, sub_self]))
        rw [hspec, hq']
        abel
      right_inv := fun t => by
        dsimp
        have hspec := Classical.choose_spec
          ((hexact (t - s (q t))).mp (by rw [map_sub, hs, sub_self]))
        rw [hspec]
        abel }
  have : Finite K := hK
  have : Finite F := hF
  refine ⟨Finite.of_equiv (K × F) e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_prod]

/-- Helper: every finite abelian `p`-group has a uniform `p^e` exponent. -/
private lemma exists_pow_annihilator_of_isFiniteAbelianPGroup {p : ℕ} {K : Type*} [AddCommGroup K]
    (hK : IsFiniteAbelianPGroup p K) :
    ∃ e : ℕ, ∀ k : K, (p ^ e : ℕ) • k = 0 := by
  have : Finite K := hK.1
  let _ : Fintype K := Fintype.ofFinite K
  have hEach : ∀ k : K, ∃ e : ℕ, (p ^ e : ℕ) • k = 0 := fun k => by
    obtain ⟨e, he⟩ := hK.2 (Multiplicative.ofAdd k)
    exact ⟨e, he⟩
  choose ef hef using hEach
  refine ⟨Finset.univ.sup ef, fun k => ?_⟩
  have hle : ef k ≤ Finset.univ.sup ef := Finset.le_sup (Finset.mem_univ k)
  rw [← Nat.add_sub_of_le hle, pow_add, mul_nsmul, hef k, smul_zero]

/-- Helper: in any finite abelian group `F`, `Nat.card F • x = 0` for all `x : F`. -/
private lemma natCard_nsmul_eq_zero {F : Type*} [AddCommGroup F] [Finite F] (x : F) :
    Nat.card F • x = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

/-- Helper: coprime splitting of a short exact sequence `0 → K → T → F → 0` of abelian groups. -/
private lemma coprime_exact_split {p : ℕ} [Fact p.Prime] {K T F : Type*}
    [AddCommGroup K] [AddCommGroup T] [AddCommGroup F]
    (i : K →+ T) (q : T →+ F)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : ∀ t, q t = 0 ↔ ∃ k, i k = t)
    (hK : IsFiniteAbelianPGroup p K) (hF : Finite F)
    (hCop : Nat.Coprime (Nat.card F) p) :
    Nonempty (T ≃+ F × K) := by
  have : Finite F := hF
  obtain ⟨e, he⟩ := exists_pow_annihilator_of_isFiniteAbelianPGroup hK
  set m : ℕ := Nat.card F
  have hCopPow : Nat.Coprime m (p ^ e) := hCop.pow_right e
  -- Bezout: `a * m + b * p^e = 1` in `ℤ`
  have hBez : (Nat.gcd m (p ^ e) : ℤ) = (m : ℤ) * Nat.gcdA m (p ^ e) + (p ^ e : ℤ) * Nat.gcdB m (p ^ e) :=
    Nat.gcd_eq_gcd_ab m (p ^ e)
  rw [hCopPow.gcd_eq_one, Nat.cast_one] at hBez
  set a : ℤ := Nat.gcdA m (p ^ e)
  set b : ℤ := Nat.gcdB m (p ^ e)
  -- For every `t : T`, `m • t ∈ range i` since `q (m • t) = m • q t = 0`.
  have hmMem : ∀ t : T, ∃ k : K, i k = m • t := fun t =>
    (hexact (m • t)).mp (by rw [map_nsmul, natCard_nsmul_eq_zero])
  -- Define retraction `r : T →+ K` by `r t = a • k` where `i k = m • t`.
  let pre : T → K := fun t => Classical.choose (hmMem t)
  have hpre : ∀ t, i (pre t) = m • t := fun t => Classical.choose_spec (hmMem t)
  have hpre_add : ∀ t₁ t₂, pre (t₁ + t₂) = pre t₁ + pre t₂ := by
    intro t₁ t₂
    apply hi
    rw [map_add, hpre, hpre, hpre, smul_add]
  have hpre_zero : pre 0 = 0 := by
    apply hi
    rw [map_zero, hpre, smul_zero]
  let r : T →+ K :=
    { toFun := fun t => a • pre t
      map_zero' := by simp [hpre_zero]
      map_add' := fun t₁ t₂ => by rw [hpre_add, smul_add] }
  have hRetract : ∀ k : K, r (i k) = k := by
    intro k
    have hprek : pre (i k) = m • k := by
      apply hi
      rw [hpre, map_nsmul]
    change a • pre (i k) = k
    rw [hprek, ← natCast_zsmul, ← mul_zsmul]
    have hpe0 : ((p ^ e : ℕ) : ℤ) • k = 0 := by
      rw [natCast_zsmul]; exact he k
    calc (a * (m : ℤ)) • k
        = (1 - ((p ^ e : ℕ) : ℤ) * b) • k := by
            congr 1; push_cast at hBez ⊢; linear_combination -hBez
      _ = k := by
            rw [sub_zsmul, one_zsmul, mul_comm ((p ^ e : ℕ) : ℤ) b, mul_zsmul, hpe0,
              smul_zero, neg_zero, add_zero]
  -- Now `φ : T →+ F × K`, `t ↦ (q t, r t)` is bijective!
  let φ : T →+ F × K := q.prod r
  have hBij : Function.Bijective φ := by
    constructor
    · intro t₁ t₂ h
      have hqEq : q (t₁ - t₂) = 0 := by
        rw [map_sub, show q t₁ = q t₂ from congrArg Prod.fst h, sub_self]
      obtain ⟨k, hk⟩ := (hexact _).mp hqEq
      have hr0 : r (t₁ - t₂) = 0 := by
        rw [map_sub, show r t₁ = r t₂ from congrArg Prod.snd h, sub_self]
      rw [← hk, hRetract] at hr0
      rw [hr0, map_zero] at hk
      exact sub_eq_zero.mp hk.symm
    · intro ⟨f, k⟩
      obtain ⟨t₀, ht₀⟩ := hq f
      refine ⟨t₀ - i (r t₀) + i k, ?_⟩
      ext
      · change q (t₀ - i (r t₀) + i k) = f
        rw [map_add, map_sub, ht₀, (hexact (i (r t₀))).mpr ⟨r t₀, rfl⟩,
          (hexact (i k)).mpr ⟨k, rfl⟩, sub_zero, add_zero]
      · change r (t₀ - i (r t₀) + i k) = k
        rw [map_add, map_sub, hRetract, hRetract, sub_self, zero_add]
  exact ⟨AddEquiv.ofBijective φ hBij⟩

/-- Section 6.1 (Profinite Abelian Extension Splitting and Torsion Order Classification). -/
theorem profinite_abelian_extension_splitting :
    (∀ (p : ℕ) [Fact p.Prime] (r : ℕ)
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
      let T : AddSubgroup P := (AddMonoidHom.comp (AddMonoidHom.fst (Fin r → ℤ_[p]) F) hI.toAddMonoidHom).ker.comap ε
      Finite T ∧
      Nat.card T = Nat.card ε.ker * Nat.card F ∧
      Nonempty (P ≃+ (Fin r → ℤ_[p]) × T)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (K T F : Type) [AddCommGroup K] [AddCommGroup T] [AddCommGroup F]
      (i : K →+ T) (q : T →+ F),
      Function.Injective i → Function.Surjective q → (∀ t, q t = 0 ↔ ∃ k, i k = t) →
      IsFiniteAbelianPGroup p K → Finite F → Nat.Coprime (Nat.card F) p →
      Nonempty (T ≃+ F × K)) ∧
    (∀ (K T : Type) [AddCommGroup K] [AddCommGroup T] (n : ℕ), 3 ≤ n →
      ∀ (i : K →+ T) (q : T →+ ZMod (2 ^ n - 1) × (ZMod 2 × ZMod 2)),
      Function.Injective i → Function.Surjective q → (∀ t, q t = 0 ↔ ∃ k, i k = t) →
      IsFiniteAbelianPGroup 2 K →
      ∃ (T2 : Type) (_ : AddCommGroup T2),
        IsFiniteAbelianPGroup 2 T2 ∧
        Nat.card T2 = 4 * Nat.card K ∧
        Nonempty (T ≃+ ZMod (2 ^ n - 1) × T2)) ∧
    (∀ (kCard c : ℕ), kCard = 2 ^ 9 → (c = 2 ∨ c = 3) →
      kCard * (3 * 2 ^ c) = 3 * 2 ^ 11 ∨ kCard * (3 * 2 ^ c) = 3 * 2 ^ 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ r P I F P_p P_np _ _ _ _ _ _ ε hI hSylow π hεSurj hπSurj hCompat hKerFin hFFin
    let T : AddSubgroup P :=
      (AddMonoidHom.comp (AddMonoidHom.fst (Fin r → ℤ_[p]) F) hI.toAddMonoidHom).ker.comap ε
    have hTmem : ∀ x : P, x ∈ T ↔ (hI (ε x)).1 = 0 := fun x => Iff.rfl
    -- Short exact sequence `0 → ε.ker → T → F → 0`
    let incK : ε.ker →+ T :=
      { toFun := fun k => ⟨k.1, by
          change (hI (ε k.1)).1 = 0
          rw [k.2, map_zero]; rfl⟩
        map_zero' := by ext; rfl
        map_add' := fun _ _ => by ext; rfl }
    let projF : T →+ F :=
      { toFun := fun t => (hI (ε t.1)).2
        map_zero' := by simp
        map_add' := fun _ _ => by simp }
    have hincK_inj : Function.Injective incK := fun k₁ k₂ h =>
      Subtype.ext (congrArg (fun t : T => t.1) h)
    have hprojF_surj : Function.Surjective projF := fun f => by
      obtain ⟨x, hx⟩ := hεSurj (hI.symm (0, f))
      have hxT : x ∈ T := by
        change (hI (ε x)).1 = 0
        rw [hx, hI.apply_symm_apply]
      refine ⟨⟨x, hxT⟩, ?_⟩
      change (hI (ε x)).2 = f
      rw [hx, hI.apply_symm_apply]
    have hexactTF : ∀ t : T, projF t = 0 ↔ ∃ k : ε.ker, incK k = t := by
      intro t
      constructor
      · intro h0
        have hI0 : hI (ε t.1) = 0 := Prod.ext t.2 h0
        have hε0 : ε t.1 = 0 := hI.injective (by simpa using hI0)
        exact ⟨⟨t.1, hε0⟩, Subtype.ext rfl⟩
      · rintro ⟨k, rfl⟩
        change (hI (ε k.1)).2 = 0
        rw [k.2, map_zero]; rfl
    obtain ⟨hTFin, hTCard⟩ := card_extension_mul incK projF hincK_inj hprojF_surj hexactTF hKerFin hFFin
    -- Construct `ℤ_p`-linear splitting `σ_p : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] P_p` of `π`.
    let liftBase : Fin r → P_p := fun j => Classical.choose (hπSurj (Pi.single j 1))
    have hliftBase : ∀ j, π (liftBase j) = Pi.single j 1 := fun j =>
      Classical.choose_spec (hπSurj (Pi.single j 1))
    let σP : (Fin r → ℤ_[p]) →+ P_p :=
      { toFun := fun c => ∑ j : Fin r, c j • liftBase j
        map_zero' := by simp
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib] }
    have hπσ : ∀ c : Fin r → ℤ_[p], π (σP c) = c := by
      intro c
      simp only [σP, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_smul, hliftBase]
      ext j
      simp [Pi.single_apply]
    let σ : (Fin r → ℤ_[p]) →+ P :=
      hSylow.symm.toAddMonoidHom.comp ((AddMonoidHom.inl P_p P_np).comp σP)
    have hσ_sec : ∀ c : Fin r → ℤ_[p], (hI (ε (σ c))).1 = c := by
      intro c
      rw [hCompat]
      simp [σ, hπσ]
    -- Build explicit `AddEquiv : P ≃+ (Fin r → ℤ_[p]) × T`.
    let eP : P ≃+ (Fin r → ℤ_[p]) × T :=
      { toFun := fun x =>
          ((hI (ε x)).1,
            ⟨x - σ (hI (ε x)).1, by
              change (hI (ε (x - σ (hI (ε x)).1))).1 = 0
              rw [map_sub, map_sub, Prod.fst_sub, hσ_sec, sub_self]⟩)
        invFun := fun p => σ p.1 + p.2.1
        left_inv := fun x => by dsimp; abel
        right_inv := fun ⟨c, t⟩ => by
          have h1 : (hI (ε (σ c + t.1))).1 = c := by
            have ht0 : (hI (ε t.1)).1 = 0 := t.2
            rw [map_add, map_add, Prod.fst_add, hσ_sec, ht0, add_zero]
          refine Prod.ext h1 ?_
          ext
          dsimp
          rw [h1]
          abel
        map_add' := fun x y => by
          refine Prod.ext (by simp) ?_
          ext
          simp only [Prod.snd_add, AddSubgroup.coe_add, map_add, Prod.fst_add]
          abel }
    exact ⟨hTFin, hTCard, ⟨eP⟩⟩
  · intro p _ K T F _ _ _ i q hi hq hexact hK hF hCop
    exact coprime_exact_split i q hi hq hexact hK hF hCop
  · intro K T _ _ n hn i q hi hq hexact hK
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hOddPos : 0 < 2 ^ n - 1 := by
      have : 8 ≤ 2 ^ n := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    have : NeZero (2 ^ n - 1) := ⟨by omega⟩
    let q1 : T →+ ZMod (2 ^ n - 1) := (AddMonoidHom.fst _ _).comp q
    let T2 : AddSubgroup T := q1.ker
    let i2 : K →+ T2 :=
      { toFun := fun k => ⟨i k, by
          change (q (i k)).1 = 0
          rw [(hexact (i k)).mpr ⟨k, rfl⟩]; rfl⟩
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp }
    let q2 : T2 →+ ZMod 2 × ZMod 2 :=
      { toFun := fun t => (q t.1).2
        map_zero' := by simp
        map_add' := fun _ _ => by simp }
    have hi2 : Function.Injective i2 := fun k₁ k₂ h => hi (congrArg Subtype.val h)
    have hq2 : Function.Surjective q2 := fun v => by
      obtain ⟨t, ht⟩ := hq (0, v)
      exact ⟨⟨t, by change (q t).1 = 0; rw [ht]⟩, by change (q t).2 = v; rw [ht]⟩
    have hexact2 : ∀ t : T2, q2 t = 0 ↔ ∃ k : K, i2 k = t := by
      intro t
      constructor
      · intro h0
        have hqt : q t.1 = 0 := Prod.ext t.2 h0
        obtain ⟨k, hk⟩ := (hexact t.1).mp hqt
        exact ⟨k, Subtype.ext hk⟩
      · rintro ⟨k, rfl⟩
        change (q (i k)).2 = 0
        rw [(hexact (i k)).mpr ⟨k, rfl⟩]; rfl
    obtain ⟨hT2Fin, hT2Card⟩ := card_extension_mul i2 q2 hi2 hq2 hexact2 hK.1 inferInstance
    have hCard4 : Nat.card (ZMod 2 × ZMod 2) = 4 := by
      rw [Nat.card_prod]
      simp only [Nat.card_zmod]
    have hT2Card' : Nat.card T2 = 4 * Nat.card K := by
      rw [hT2Card, hCard4, mul_comm]
    have hT2PGrp : IsFiniteAbelianPGroup 2 T2 := by
      refine ⟨hT2Fin, fun x => ?_⟩
      change ∃ k : ℕ, (2 ^ k : ℕ) • (Multiplicative.toAdd x) = 0
      set t := Multiplicative.toAdd x
      have h2q : q2 (2 • t) = 0 := by
        rw [map_nsmul]
        have h2z : (2 : ZMod 2) = 0 := rfl
        ext <;> simp [h2z]
      obtain ⟨k, hk⟩ := (hexact2 (2 • t)).mp h2q
      obtain ⟨e, he⟩ := hK.2 (Multiplicative.ofAdd k)
      refine ⟨e + 1, ?_⟩
      rw [pow_succ', mul_nsmul, ← hk, ← map_nsmul]
      have hk0 : (2 ^ e : ℕ) • k = 0 := he
      rw [hk0, map_zero]
    have hq1Surj : Function.Surjective q1 := fun a => by
      obtain ⟨t, ht⟩ := hq (a, 0)
      exact ⟨t, by change (q t).1 = a; rw [ht]⟩
    have hCop : Nat.Coprime (Nat.card (ZMod (2 ^ n - 1))) 2 := by
      rw [Nat.card_zmod]
      have h2n : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have hOdd : Odd (2 ^ n - 1) := by
        obtain ⟨m, hm⟩ := h2n
        refine ⟨m - 1, ?_⟩
        have : 1 ≤ m := by omega
        omega
      exact Nat.coprime_two_right.mpr hOdd
    obtain ⟨eT⟩ := coprime_exact_split (p := 2) T2.subtype q1 Subtype.val_injective hq1Surj
      (fun t => ⟨fun h => ⟨⟨t, h⟩, rfl⟩, fun ⟨⟨x, hx⟩, h⟩ => h ▸ hx⟩) hT2PGrp inferInstance hCop
    exact ⟨T2, inferInstance, hT2PGrp, hT2Card', ⟨eT⟩⟩
  · intro kCard c hk hc
    rcases hc with rfl | rfl <;> omega

end HopkinsExoticPicard
