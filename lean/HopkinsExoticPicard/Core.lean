/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Core Mathematical Definitions for `HopkinsExoticPicard`

Shared pure-Mathlib definitions used across all unconditional engines, typed external-input
interfaces, and Theorems 1.1--1.5 of *Hopkins's (1994) Exotic Picard Conjecture Is True
at All Primes and Heights* (`v1.02`):

- Explicit parameters `cumulativeDrift` (`Δ_r`), `causalThreshold` (`T_0(k, r_0)`),
  `filtrationCutoff` (`S_0(k)`), `centralAnnihilatorExp` (`e_p(t)`),
  `filtrationLengthBound` (`L_{n,p}(k)`), and `exponentBound` (`M_{n,p}(k)`) (§1.2, §4.2, §5.1);
- Inhomogeneous group cochain complex and explicit central cochain homotopy `h^a` (§3.2, App. A.1);
- Inverse systems of abelian groups, Mittag--Leffler condition, `invLim`, and `LimOneVanishes` (§3.1, §3.3, §5.2);
- Bigraded spectral sequences and morphisms for truncation comparison (§4.2);
- Exact-couple Postnikov tower interface for uniform Mittag--Leffler collapse (§5.2);
- Descending filtrations on abelian groups and graded quotients (§5.3).
-/

@[expose] public section

namespace HopkinsExoticPicard

/-! ## 1. Explicit Numerical Parameters (§1.2, §4.2, §5.1) -/

/-- Cumulative differential drift `Δ_r = r(r - 1)/2` for `r ≥ 2`, `Δ_1 = 0` (§4.2). -/
def cumulativeDrift (r : ℕ) : ℕ :=
  if r ≤ 1 then 0 else r * (r - 1) / 2

/-- Causal-cone internal-degree threshold `T_0(k, r_0) = k + 3 Δ_{r_0 - 1} + 1` (Theorem 4.4). -/
def causalThreshold (k r₀ : ℕ) : ℕ :=
  k + 3 * cumulativeDrift (r₀ - 1) + 1

/-- Stem-`m` filtration cutoff `S_0(k, m) = max(N_0, T_0(k, r_0) - m)` (Corollary 5.1). -/
def filtrationCutoffStem (N₀ k r₀ : ℕ) (m : ℤ) : ℤ :=
  max (N₀ : ℤ) ((causalThreshold k r₀ : ℤ) - m)

/-- Stem-`0` filtration cutoff `S_0(k) = max(N_0, k + 3(r_0 - 1)(r_0 - 2)/2 + 1)` (Eq. (1.1)). -/
def filtrationCutoff (N₀ k r₀ : ℕ) : ℕ :=
  max N₀ (causalThreshold k r₀)

/-- Optimal central-annihilator `p`-adic exponent `e_p(t)` for nonzero `t ∈ ℤ` (Eq. (1.2)). -/
def centralAnnihilatorExp (p : ℕ) (t : ℤ) : ℕ :=
  if p = 2 then
    if (2 : ℤ) ∣ t then 2 + padicValInt 2 t else 1
  else
    if ((p - 1 : ℕ) : ℤ) ∣ t then 1 + padicValInt p t else 0

/-- Upper bound `L_{n,p}(k)` on nonzero filtration quotients of `κ_n^{[k]}` (Theorem 1.2(2)). -/
def filtrationLengthBound (p S₀ k : ℕ) : ℕ :=
  if p = 2 then (S₀ - k - 1) / 2 else (S₀ - k - 1) / (2 * (p - 1))

/-- Weight index set `{1 ≤ t < (S_0 - k)/2 | (p - 1) ∣ t if p > 2}` (Theorem 1.2(2)). -/
def exponentIndexSet (p S₀ k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((S₀ - k - 1) / 2)).filter fun t => p = 2 ∨ (p - 1) ∣ t

/-- Exponent bound `M_{n,p}(k) = ∏_{t ∈ I} p^{e_p(t)}` dividing the exponent of `κ_n^{[k]}` (Theorem 1.2(2)). -/
def exponentBound (p S₀ k : ℕ) : ℕ :=
  ∏ t ∈ exponentIndexSet p S₀ k, p ^ centralAnnihilatorExp p (t : ℤ)

/-! ## 2. Inhomogeneous Group Cochains and Central Cochain Homotopy (§3.2, App. A.1) -/

/-- Degree-`a` inhomogeneous cochains `C^a(G; M) = Map(G^a, M)`. -/
abbrev Cochain (G M : Type*) (a : ℕ) : Type _ :=
  (Fin a → G) → M

/-- Drop the first entry of an `(a + 1)`-tuple: `(g_1, ..., g_{a+1}) ↦ (g_2, ..., g_{a+1})`. -/
def tailTuple {G : Type*} {a : ℕ} (g : Fin (a + 1) → G) : Fin a → G :=
  fun i => g i.succ

/-- Drop the last entry of an `(a + 1)`-tuple: `(g_1, ..., g_{a+1}) ↦ (g_1, ..., g_a)`. -/
def initTuple {G : Type*} {a : ℕ} (g : Fin (a + 1) → G) : Fin a → G :=
  fun i => g i.castSucc

/-- Multiply adjacent entries at 0-based index `j : Fin a`:
`(g_0, ..., g_a) ↦ (g_0, ..., g_j * g_{j+1}, ..., g_a)`. -/
def mulFace {G : Type*} [Mul G] {a : ℕ} (j : Fin a) (g : Fin (a + 1) → G) : Fin a → G :=
  fun i =>
    if i.val < j.val then g i.castSucc
    else if i.val = j.val then g j.castSucc * g j.succ
    else g i.succ

/-- Standard inhomogeneous coboundary `d^a : C^a(G; M) → C^{a+1}(G; M)` (Appendix A.1). -/
def inhomCoboundary {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (a : ℕ) (f : Cochain G M a) : Cochain G M (a + 1) :=
  fun g =>
    g 0 • f (tailTuple g)
    + ∑ j : Fin a, ((-1 : ℤ) ^ (j.val + 1)) • f (mulFace j g)
    + ((-1 : ℤ) ^ (a + 1)) • f (initTuple g)

/-- Central contracting homotopy `h^a : C^{a+1}(G; M) → C^a(G; M)` for `z ∈ G` (Eq. (3.5)). -/
def centralHomotopy {G M : Type*} [AddCommGroup M]
    (z : G) (a : ℕ) (f : Cochain G M (a + 1)) : Cochain G M a :=
  fun g => ∑ i : Fin (a + 1), ((-1 : ℤ) ^ i.val) • f (i.insertNth z g)

/-- Degree-`a` continuous inhomogeneous cochains `C^a_{cts}(G; M)`. -/
abbrev ContCochain (G M : Type*) [TopologicalSpace G] [TopologicalSpace M] (a : ℕ) : Type _ :=
  C(Fin a → G, M)

/-- Pointwise scalar action of `z ∈ G` on a cochain `f : C^a(G; M)`. -/
def cochainAct {G M : Type*} [SMul G M] {a : ℕ} (z : G) (f : Cochain G M a) : Cochain G M a :=
  fun g => z • f g

/-! ## 3. Inverse Systems, Mittag--Leffler, and `lim^1` (§3.1, §3.3, §5.2) -/

/-- A sequential inverse system `⋯ → A_{n+1} → A_n → ⋯ → A_0` of abelian groups. -/
structure InverseSystem where
  A : ℕ → Type
  [instGrp : ∀ n, AddCommGroup (A n)]
  trans : ∀ n, A (n + 1) →+ A n

attribute [instance] InverseSystem.instGrp

/-- Iterated transition homomorphism `A_n →+ A_m` for `m ≤ n`. -/
def InverseSystem.transLE (S : InverseSystem) : ∀ {m n : ℕ}, m ≤ n → S.A n →+ S.A m
  | m, n, h =>
    if hEq : m = n then
      hEq ▸ AddMonoidHom.id (S.A m)
    else
      match n, h, hEq with
      | 0, h, hEq => absurd (Nat.le_zero.mp h) hEq
      | k + 1, h, hEq =>
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (lt_of_le_of_ne h hEq)
        (S.transLE hmk).comp (S.trans k)

/-- The Mittag--Leffler image-stabilization condition on an inverse system. -/
def InverseSystem.IsMittagLeffler (S : InverseSystem) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∃ hN : n ≤ N,
    ∀ k : ℕ, ∀ hk : N ≤ k,
      (S.transLE (le_trans hN hk)).range = (S.transLE hN).range

/-- The Milnor shift map `δ : ∏_n A_n →+ ∏_n A_n`, `(x_n) ↦ (x_n - f_n(x_{n+1}))`. -/
def InverseSystem.milnorShift (S : InverseSystem) : (∀ n, S.A n) →+ (∀ n, S.A n) where
  toFun x n := x n - S.trans n (x (n + 1))
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp [sub_eq_add_neg]; abel

/-- Vanishing of `lim^1 S`, expressed as surjectivity of the Milnor shift map `δ`. -/
def InverseSystem.LimOneVanishes (S : InverseSystem) : Prop :=
  Function.Surjective S.milnorShift

/-- The inverse limit `lim_n A_n = ker(δ) ≤ ∏_n A_n`. -/
def InverseSystem.InvLim (S : InverseSystem) : AddSubgroup (∀ n, S.A n) :=
  S.milnorShift.ker

/-- A morphism of sequential inverse systems. -/
structure InverseSystemHom (S T : InverseSystem) where
  map : ∀ n, S.A n →+ T.A n
  comm : ∀ n x, map n (S.trans n x) = T.trans n (map (n + 1) x)

/-! ## 4. Bigraded Spectral Sequences (§4.2, §5.1) -/

/-- A first-quadrant-in-`s` bigraded spectral sequence with Adams-type differentials
`d_r^{s,t} : E_r^{s,t} → E_r^{s+r, t+r-1}`. -/
structure BigradedSS where
  E : ℕ → ℤ → ℤ → Type
  [instGrp : ∀ r s t, AddCommGroup (E r s t)]
  d : ∀ (r : ℕ) (s t s' t' : ℤ), s' = s + r → t' = t + r - 1 → E r s t →+ E r s' t'
  dd_zero : ∀ r s t s' t' s'' t'' hs₁ ht₁ hs₂ ht₂ x,
    d r s' t' s'' t'' hs₂ ht₂ (d r s t s' t' hs₁ ht₁ x) = 0
  vanish_neg : ∀ r s t, s < 0 → Subsingleton (E r s t)
  proj : ∀ (r : ℕ) (s t : ℤ),
    (d r s t (s + r) (t + r - 1) rfl rfl).ker →+ E (r + 1) s t
  proj_surj : ∀ r s t, Function.Surjective (proj r s t)
  proj_ker : ∀ r s t (x : (d r s t (s + r) (t + r - 1) rfl rfl).ker),
    proj r s t x = 0 ↔
      ∃ y : E r (s - r) (t - r + 1),
        d r (s - r) (t - r + 1) s t (by omega) (by omega) y = x.1

attribute [instance] BigradedSS.instGrp

/-- A morphism of bigraded spectral sequences commuting with differentials and page projections. -/
structure BigradedSSHom (F G : BigradedSS) where
  map : ∀ r s t, F.E r s t →+ G.E r s t
  comm_d : ∀ r s t s' t' hs ht x,
    map r s' t' (F.d r s t s' t' hs ht x) = G.d r s t s' t' hs ht (map r s t x)
  comm_proj : ∀ r s t (x : (F.d r s t (s + r) (t + r - 1) rfl rfl).ker),
    map (r + 1) s t (F.proj r s t x) =
      G.proj r s t ⟨map r s t x.1, by
        change G.d r s t (s + r) (t + r - 1) rfl rfl (map r s t x.1) = 0
        rw [← comm_d]
        exact congrArg (map r (s + r) (t + r - 1)) x.2 |>.trans (map_zero _)⟩

/-- A truncation span `F ← F_{\ge A} → F_{[A,B]}` between bigraded spectral sequences. -/
structure TruncationSpan (F G : BigradedSS) (A B : ℤ) where
  mid : BigradedSS
  trunc : BigradedSS
  left : BigradedSSHom mid F
  right : BigradedSSHom mid trunc
  targetMid : BigradedSS
  targetLeft : BigradedSSHom targetMid G
  targetRight : BigradedSSHom targetMid trunc
  left_iso_E2 : ∀ s' t', 0 ≤ s' → A ≤ t' → t' ≤ B → Function.Bijective (left.map 2 s' t')
  right_iso_E2 : ∀ s' t', 0 ≤ s' → A ≤ t' → t' ≤ B → Function.Bijective (right.map 2 s' t')
  targetLeft_iso_E2 : ∀ s' t', 0 ≤ s' → A ≤ t' → t' ≤ B → Function.Bijective (targetLeft.map 2 s' t')
  targetRight_iso_E2 : ∀ s' t', 0 ≤ s' → A ≤ t' → t' ≤ B → Function.Bijective (targetRight.map 2 s' t')

/-! ## 5. Exact-Couple Postnikov Tower (§5.2, Theorem 5.2) -/

/-- Exact-couple data in stems `m` and `m + 1` for a Postnikov tower `{X_q}_{q ∈ ℤ}`
with fibers `F_t = fib(X_t → X_{t-1})` and relative fibers `F_{b,a} = fib(X_b → X_a)` (§5.2). -/
structure ExactCoupleTower (m : ℤ) where
  /-- Homotopy groups `π_m(X_q)` and `π_{m+1}(X_q)`. -/
  piM : ℤ → Type
  piM1 : ℤ → Type
  [instM : ∀ q, AddCommGroup (piM q)]
  [instM1 : ∀ q, AddCommGroup (piM1 q)]
  /-- Transition maps `X_b → X_a` (`a ≤ b`) on `π_m` and `π_{m+1}`. -/
  projM : ∀ {b a : ℤ}, a ≤ b → piM b →+ piM a
  projM1 : ∀ {b a : ℤ}, a ≤ b → piM1 b →+ piM1 a
  projM_refl : ∀ q x, projM (le_refl q) x = x
  projM_comp : ∀ {c b a : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) x,
    projM h1 (projM h2 x) = projM (le_trans h1 h2) x
  projM1_refl : ∀ q x, projM1 (le_refl q) x = x
  projM1_comp : ∀ {c b a : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) x,
    projM1 h1 (projM1 h2 x) = projM1 (le_trans h1 h2) x
  /-- Single-layer fibers `π_m(F_t) = E_2^{t-m, t}` and relative fibers `π_m(F_{b,a})`, `π_{m+1}(F_{b,a})`. -/
  fibM : ℤ → Type
  relM : ∀ {b a : ℤ}, a ≤ b → Type
  relM1 : ∀ {b a : ℤ}, a ≤ b → Type
  [instFib : ∀ t, AddCommGroup (fibM t)]
  [instRelM : ∀ {b a : ℤ} (h : a ≤ b), AddCommGroup (relM h)]
  [instRelM1 : ∀ {b a : ℤ} (h : a ≤ b), AddCommGroup (relM1 h)]
  /-- Exact sequence `π_{m+1}(X_t) → π_{m+1}(X_{t-1}) → π_m(F_t) → π_m(X_t) → π_m(X_{t-1})`. -/
  bdry : ∀ t : ℤ, piM1 (t - 1) →+ fibM t
  incFib : ∀ t : ℤ, fibM t →+ piM t
  exact_lift_piM1 : ∀ t (z : piM1 (t - 1)),
    bdry t z = 0 ↔ ∃ z' : piM1 t, projM1 (by omega : t - 1 ≤ t) z' = z
  exact_incFib_ker : ∀ t (y : fibM t),
    incFib t y = 0 ↔ ∃ z : piM1 (t - 1), bdry t z = y
  exact_step_ker : ∀ t (x : piM t),
    projM (by omega : t - 1 ≤ t) x = 0 ↔ ∃ y : fibM t, incFib t y = x
  /-- Relative fiber inclusions `F_{b,a} → X_b → X_a`. -/
  incRelM : ∀ {b a : ℤ} (h : a ≤ b), relM h →+ piM b
  incRelM1 : ∀ {b a : ℤ} (h : a ≤ b), relM1 h →+ piM1 b
  exact_relM_ker : ∀ {b a : ℤ} (h : a ≤ b) (x : piM b),
    projM h x = 0 ↔ ∃ y : relM h, incRelM h y = x
  exact_relM1_ker : ∀ {b a : ℤ} (h : a ≤ b) (x : piM1 b),
    projM1 h x = 0 ↔ ∃ y : relM1 h, incRelM1 h y = x
  /-- Exact-couple numerator map `π_m(F_{t+r-2, t-1}) → π_m(F_t)` and denominator map
  `π_{m+1}(F_{t-1, t-r+1}) → π_m(F_t)` (Eq. (5.2)). -/
  numMap : ∀ (t : ℤ) (r : ℕ) (hr : 2 ≤ r), relM (by omega : t - 1 ≤ t + (r : ℤ) - 2) →+ fibM t
  numMap_compat : ∀ (t : ℤ) (r : ℕ) (hr : 2 ≤ r) (w : relM (by omega : t - 1 ≤ t + (r : ℤ) - 2)),
    incFib t (numMap t r hr w) = projM (by omega : t ≤ t + (r : ℤ) - 2) (incRelM _ w)
  bdry_in_num : ∀ (t : ℤ) (r : ℕ) (hr : 2 ≤ r) (z : piM1 (t - 1)),
    ∃ w : relM (by omega : t - 1 ≤ t + (r : ℤ) - 2), numMap t r hr w = bdry t z
  denMap : ∀ (t : ℤ) (r : ℕ) (hr : 2 ≤ r), relM1 (by omega : t - (r : ℤ) + 1 ≤ t - 1) →+ fibM t
  denMap_octahedral : ∀ (t : ℤ) (r : ℕ) (hr : 2 ≤ r)
    (w : relM1 (by omega : t - (r : ℤ) + 1 ≤ t - 1)),
    denMap t r hr w = bdry t (incRelM1 _ w)
  /-- Truncation vanishing: `π_{m+1}(X_q) = 0` for `q ≤ m`. -/
  trunc_vanish : ∀ q : ℤ, q ≤ m → Subsingleton (piM1 q)
  /-- Global sections group `π_m(Γ)` and compatible projections `π_m(Γ) → π_m(X_q)`. -/
  piMGamma : Type
  [instGamma : AddCommGroup piMGamma]
  toTower : ∀ q : ℤ, piMGamma →+ piM q
  toTower_compat : ∀ {b a : ℤ} (h : a ≤ b) x, projM h (toTower b x) = toTower a x

attribute [instance] ExactCoupleTower.instM ExactCoupleTower.instM1 ExactCoupleTower.instFib
  ExactCoupleTower.instRelM ExactCoupleTower.instRelM1 ExactCoupleTower.instGamma

/-- Exact-couple `E_r^{t-m, t}` vanishing condition `(numMap t r).range ≤ (denMap t r).range` (Eq. (5.2)). -/
def ExactCoupleTower.PageVanishes {m : ℤ} (T : ExactCoupleTower m) (r : ℕ) (hr : 2 ≤ r) (t : ℤ) : Prop :=
  (T.numMap t r hr).range ≤ (T.denMap t r hr).range

/-- The tail inverse system `{π_{m+1}(X_{Q_0 + k})}_{k : ℕ}` starting at `Q_0`. -/
def ExactCoupleTower.tailPiM1 {m : ℤ} (T : ExactCoupleTower m) (Q₀ : ℤ) : InverseSystem where
  A k := T.piM1 (Q₀ + (k : ℤ))
  trans k := T.projM1 (by omega : Q₀ + (k : ℤ) ≤ Q₀ + ((k + 1 : ℕ) : ℤ))

/-- The tail inverse system `{π_m(X_{Q_0 + k})}_{k : ℕ}` starting at `Q_0`. -/
def ExactCoupleTower.tailPiM {m : ℤ} (T : ExactCoupleTower m) (Q₀ : ℤ) : InverseSystem where
  A k := T.piM (Q₀ + (k : ℤ))
  trans k := T.projM (by omega : Q₀ + (k : ℤ) ≤ Q₀ + ((k + 1 : ℕ) : ℤ))

/-- Filtration subgroup `F^s π_m(Γ) = ker(π_m(Γ) → π_m(X_{s + m - 1}))` (§4.1). -/
def ExactCoupleTower.filt {m : ℤ} (T : ExactCoupleTower m) (s : ℤ) : AddSubgroup T.piMGamma :=
  (T.toTower (s + m - 1)).ker

/-- Exact-couple page quotient `E_r^{t-m, t} = im(numMap) / (im(numMap) ∩ im(denMap))` (Eq. (5.2)). -/
abbrev ExactCoupleTower.pageQuot {m : ℤ} (T : ExactCoupleTower m) (r : ℕ) (hr : 2 ≤ r) (t : ℤ) :
    Type _ :=
  (T.numMap t r hr).range ⧸ ((T.denMap t r hr).range.comap (T.numMap t r hr).range.subtype)

/-! ## 6. Descending Filtrations on Abelian Groups (§5.3) -/

/-- A descending filtration `F^0 ≥ F^1 ≥ ⋯` on an abelian group `K`. -/
structure DescendingFiltration (K : Type*) [AddCommGroup K] where
  F : ℕ → AddSubgroup K
  antitone : ∀ s, F (s + 1) ≤ F s

/-- The `s`-th graded piece `F^s / F^{s+1}` of a descending filtration. -/
abbrev DescendingFiltration.gr {K : Type*} [AddCommGroup K]
    (Φ : DescendingFiltration K) (s : ℕ) : Type _ :=
  Φ.F s ⧸ (Φ.F (s + 1)).comap (Φ.F s).subtype

/-- An abelian group `H` is a finite abelian `p`-group. -/
def IsFiniteAbelianPGroup (p : ℕ) (H : Type*) [AddCommGroup H] : Prop :=
  Finite H ∧ IsPGroup p (Multiplicative H)

/-! ## 7. Shared Term-Mode Arithmetic Helpers for Statement Signatures -/

/-- `q ≤ q + r₀ - 2` for `2 ≤ r₀`. -/
lemma le_add_sub_two_of_two_le (q : ℤ) {r₀ : ℕ} (hr₀ : 2 ≤ r₀) :
    q ≤ q + (r₀ : ℤ) - 2 := by omega

/-- `q - 1 ≤ q + r₀ - 2` for `2 ≤ r₀`. -/
lemma sub_one_le_add_sub_two_of_two_le (q : ℤ) {r₀ : ℕ} (hr₀ : 2 ≤ r₀) :
    q - 1 ≤ q + (r₀ : ℤ) - 2 := by omega

/-- `q ≤ N` from `2 ≤ r₀` and `q + r₀ - 2 ≤ N`. -/
lemma le_of_add_sub_two_le {q N : ℤ} {r₀ : ℕ} (hr₀ : 2 ≤ r₀)
    (hN : q + (r₀ : ℤ) - 2 ≤ N) : q ≤ N := by omega

end HopkinsExoticPicard
