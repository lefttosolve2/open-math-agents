import OMAStatements.S_mo_235173
import Mathlib

/-!
Disproof of MO 235173 (refined question)

Counterexample over `K = F_2(t)`: the curve `y^2 + xy + ty = x^3 + tx^2 + t^2x + t^3 + 1` (the model
`y^2 + xy = x^3 + 1` with `x` shifted by `t`), the point `P = (1 + t, 0)`, and `P_1 = (w + t, 0)` with
`w^2 + w + 1 = 0`. Then `2 P_1 = P`, `P` is not in `2 E(K)`, `1 + t` is not a square in `K`, the curve is
ordinary (`(t, 1)` has order 2), and `K(P_1) = K(w)` is separable, so its inseparable degree is `1 < 2`.
-/

namespace OMA.H_mo235173
open Polynomial WeierstrassCurve

abbrev K := RatFunc (ZMod 2)
abbrev L := AlgebraicClosure K
noncomputable def t : K := RatFunc.X
noncomputable def W : WeierstrassCurve K := ⟨1, t, t, t ^ 2, t ^ 3 + 1⟩
noncomputable def τ : L := algebraMap K L t

lemma h2K : (2 : K) = 0 := CharTwo.two_eq_zero
lemma h2L : (2 : L) = 0 := CharTwo.two_eq_zero

lemma W_Δ : W.Δ = 1 := by
  have h2 := h2K
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, W]
  linear_combination (-128*t^6 - 32*t^5 + 2*t^4 - 320*t^3 - 24*t^2 + 12*t - 217) * h2

instance : W.IsElliptic := ⟨by rw [W_Δ]; exact isUnit_one⟩

noncomputable abbrev WL := W.baseChange L

instance : WL.IsElliptic := by
  unfold WL WeierstrassCurve.baseChange; infer_instance

instance : WL.toAffine.IsElliptic := inferInstanceAs WL.IsElliptic

lemma a₁L : WL.a₁ = 1 := by simp [WL, W, WeierstrassCurve.baseChange, WeierstrassCurve.map]
lemma a₂L : WL.a₂ = τ := by simp [WL, W, τ, WeierstrassCurve.baseChange, WeierstrassCurve.map]
lemma a₃L : WL.a₃ = τ := by simp [WL, W, τ, WeierstrassCurve.baseChange, WeierstrassCurve.map]
lemma a₄L : WL.a₄ = τ ^ 2 := by simp [WL, W, τ, WeierstrassCurve.baseChange, WeierstrassCurve.map]
lemma a₆L : WL.a₆ = τ ^ 3 + 1 := by
  simp [WL, W, τ, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma eqn (x y : L) : WL.toAffine.Equation x y ↔
    y ^ 2 + x * y + τ * y = x ^ 3 + τ * x ^ 2 + τ ^ 2 * x + (τ ^ 3 + 1) := by
  rw [Affine.equation_iff]
  simp only [a₁L, a₂L, a₃L, a₄L, a₆L, one_mul]

lemma nonsing (x y : L) (h : y ^ 2 + x * y + τ * y = x ^ 3 + τ * x ^ 2 + τ ^ 2 * x + (τ ^ 3 + 1)) :
    WL.toAffine.Nonsingular x y :=
  Affine.equation_iff_nonsingular.mp ((eqn x y).mpr h)

lemma negY_eq (x y : L) : WL.toAffine.negY x y = -y - x - τ := by
  simp only [Affine.negY, a₁L, a₃L, one_mul]

open scoped Classical

lemma isPoly (c : K) (n : ℕ) (hn : 1 ≤ n) (q : (ZMod 2)[X])
    (h : c ^ n = algebraMap (ZMod 2)[X] K q) : ∃ r : (ZMod 2)[X], c = algebraMap _ K r := by
  have hc := RatFunc.num_div_denom c
  have hcop := RatFunc.isCoprime_num_denom c
  have hmon := c.monic_denom
  have hD0 := c.denom_ne_zero
  generalize c.num = N at hc hcop
  generalize c.denom = D at hc hcop hmon hD0
  subst hc
  have hD : algebraMap (ZMod 2)[X] K D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] K)).mpr hD0
  have key : N ^ n = q * D ^ n := by
    apply IsFractionRing.injective (ZMod 2)[X] K
    rw [map_pow, map_mul, map_pow, ← h, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hD)]
  have hdvd : D ∣ N ^ n := key ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) q
  have hu : IsUnit D := IsCoprime.isUnit_of_dvd' hcop.pow_left hdvd dvd_rfl
  refine ⟨N, ?_⟩
  rw [hmon.eq_one_of_isUnit hu, map_one, div_one]

lemma not_sq (q : (ZMod 2)[X]) (hq : q.natDegree = 1) :
    ¬ ∃ c : K, c ^ 2 = algebraMap (ZMod 2)[X] K q := by
  rintro ⟨c, hc⟩
  obtain ⟨r, rfl⟩ := isPoly c 2 (by norm_num) q hc
  rw [← map_pow] at hc
  have := congrArg Polynomial.natDegree (IsFractionRing.injective (ZMod 2)[X] K hc)
  rw [Polynomial.natDegree_pow, hq] at this
  omega

lemma t_eq : t = algebraMap (ZMod 2)[X] K Polynomial.X := (RatFunc.algebraMap_X).symm

lemma one_add_t_eq : 1 + t = algebraMap (ZMod 2)[X] K (1 + Polynomial.X) := by
  rw [map_add, map_one, t_eq]

lemma no_root (u : K) : u ^ 2 + u + 1 ≠ 0 := by
  intro hu
  have h3 : u ^ 3 = algebraMap (ZMod 2)[X] K 1 := by
    rw [map_one]; linear_combination (u - 1) * hu
  obtain ⟨r, rfl⟩ := isPoly u 3 (by norm_num) 1 h3
  rw [← map_pow] at h3
  have h3' := IsFractionRing.injective (ZMod 2)[X] K h3
  have hdeg := congrArg Polynomial.natDegree h3'
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_one] at hdeg
  have hr : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hp : r ^ 2 + r + 1 = 0 := IsFractionRing.injective (ZMod 2)[X] K
    (by rw [map_add, map_add, map_pow, map_one, map_zero]; exact hu)
  rw [hr] at hp
  have hC : Polynomial.C (r.coeff 0 ^ 2 + r.coeff 0 + 1) = 0 := by
    rw [← hp, map_add, map_add, map_pow, map_one]
  rw [Polynomial.C_eq_zero] at hC
  generalize r.coeff 0 = a at hC
  fin_cases a <;> exact absurd hC (by decide)

lemma not_perfect : ¬ PerfectField K := by
  intro hK
  have := hK
  have : PerfectRing K 2 := PerfectField.toPerfectRing 2
  obtain ⟨c, hc⟩ := surjective_frobenius K 2 t
  exact not_sq Polynomial.X Polynomial.natDegree_X ⟨c, by rw [← t_eq, ← frobenius_def]; exact hc⟩

lemma τ_def : algebraMap K L t = τ := rfl

lemma hT : WL.toAffine.Nonsingular τ 1 := nonsing τ 1 (by
  have h2 := h2L; linear_combination (-2*τ^3 + τ) * h2)

lemma ordinary : ∃ T : OMA.S_mo_235173.PointBar W, T ≠ 0 ∧ 2 • T = 0 := by
  refine ⟨Affine.Point.some τ 1 hT, (fun h => by cases h), ?_⟩
  rw [two_nsmul]
  exact Affine.Point.add_of_Y_eq rfl (by rw [negY_eq]; have h2 := h2L; linear_combination (1 + τ) * h2)

lemma hP : WL.toAffine.Nonsingular (algebraMap K L (1 + t)) (algebraMap K L 0) := by
  rw [map_add, map_one, map_zero, τ_def]
  exact nonsing _ _ (by have h2 := h2L; linear_combination (-2*τ^3 - 3*τ^2 - 2*τ - 1) * h2)

lemma hP1 (ω : L) (hω : ω ^ 2 + ω + 1 = 0) : WL.toAffine.Nonsingular (ω + τ) 0 :=
  nonsing _ _ (by
    have h2 := h2L
    linear_combination (-4*τ - ω + 1) * hω + (-2*τ^3 - 3*τ^2*ω + 2*τ*ω + 2*τ - 1) * h2)

lemma double_P1 (ω : L) (hω : ω ^ 2 + ω + 1 = 0) :
    2 ^ 1 • (Affine.Point.some (ω + τ) 0 (hP1 ω hω) : OMA.S_mo_235173.PointBar W) =
      .some _ _ hP := by
  have h2 := h2L
  have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω
  have hne : (0 : L) ≠ WL.toAffine.negY (ω + τ) 0 := by
    rw [negY_eq]; intro h; apply hω0; linear_combination h - τ * h2
  have hl : WL.toAffine.slope (ω + τ) (ω + τ) 0 0 = ω := by
    rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), negY_eq, a₁L, a₂L, a₄L]
    linear_combination 2 * hω - (-3*τ^2 - 3*τ*ω + ω + 1) * h2
  have hX : WL.toAffine.addX (ω + τ) (ω + τ) ω = 1 + τ := by
    simp only [Affine.addX, a₁L, a₂L]
    linear_combination hω + (-2*τ - ω - 1) * h2
  rw [pow_one, two_nsmul, Affine.Point.add_some (fun h => hne h.2)]
  simp only [Affine.Point.some.injEq, hl, map_add, map_one, map_zero, τ_def]
  refine ⟨hX, ?_⟩
  simp only [Affine.addY, Affine.negAddY, hX, negY_eq]
  linear_combination hω + (-τ - ω - 1) * h2

lemma not_div : ¬ ∃ R : OMA.S_mo_235173.PointBar W, OMA.S_mo_235173.IsRational W R ∧
    2 • R = .some _ _ hP := by
  have h2 := h2L
  rintro ⟨R, hR, h2R⟩
  rcases hR with rfl | ⟨X0, Y0, hR, rfl⟩
  · rw [nsmul_zero] at h2R; cases h2R
  rw [two_nsmul] at h2R
  by_cases hY : algebraMap K L Y0 = WL.toAffine.negY (algebraMap K L X0) (algebraMap K L Y0)
  · rw [Affine.Point.add_of_Y_eq rfl hY] at h2R; cases h2R
  rw [Affine.Point.add_some (fun h => hY h.2)] at h2R
  have hx := ((Affine.Point.some.injEq _ _ _ _ _ _).mp h2R).1
  have hE := (eqn _ _).mp (Affine.equation_iff_nonsingular.mpr hR)
  have hd : algebraMap K L Y0 - WL.toAffine.negY (algebraMap K L X0) (algebraMap K L Y0) ≠ 0 :=
    sub_ne_zero.mpr hY
  have hl := Affine.slope_of_Y_ne (W := WL.toAffine) (rfl : algebraMap K L X0 = _) hY
  rw [eq_div_iff hd] at hl
  simp only [Affine.addX, a₁L, a₂L, map_add, map_one, τ_def] at hx
  rw [negY_eq, a₁L, a₂L, a₄L] at hl
  generalize WL.toAffine.slope _ _ _ _ = l at hx hl
  set X := algebraMap K L X0 with hXdef
  set Y := algebraMap K L Y0 with hYdef
  have key : ((X + τ) ^ 2 + (X + τ) + 1) ^ 2 = 0 := by
    linear_combination (2*Y + X + τ)^2 * hx - (l*(2*Y + X + τ) + (3*X^2 + 2*τ*X + τ^2 - 1*Y) + (2*Y + X + τ)) * hl - hE + (-4*X^4 - 4*X^3*τ + 4*X^2*Y - 2*X^2*τ^2 + 3*X^2*τ + 2*X^2 + 4*X*Y^2 + 8*X*Y*τ + 3*X*Y + 4*X*τ^2 + 4*X*τ + X + 4*Y^2*τ + 3*Y^2 + 4*Y*τ^2 + 3*Y*τ + τ^3 + 2*τ^2 + τ) * h2
  have key2 := (pow_eq_zero_iff two_ne_zero).mp key
  apply no_root (X0 + t)
  apply (algebraMap K L).injective
  simp only [map_add, map_pow, map_one, map_zero, τ_def]
  linear_combination key2

lemma sep_z (ω : L) (hω : ω ^ 2 + ω + 1 = 0) : IsSeparable K (ω + τ) := by
  have h2 := h2L
  have h2X : (2 : K[X]) = 0 := CharTwo.two_eq_zero
  have hf : (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 + t + t ^ 2) : K[X]).Separable := by
    rw [Polynomial.separable_def']
    refine ⟨0, 1, ?_⟩
    rw [zero_mul, zero_add, one_mul, Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_X_pow]
    simp [h2K]
  have hz : Polynomial.aeval (ω + τ)
      (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (1 + t + t ^ 2) : K[X]) = 0 := by
    simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, τ_def]
    linear_combination hω + (τ^2 + τ*ω + τ) * h2
  exact hf.of_dvd (minpoly.dvd K _ hz)

lemma insep_one (ω : L) (hω : ω ^ 2 + ω + 1 = 0) :
    Field.finInsepDegree K (IntermediateField.adjoin K {ω + τ, (0 : L)}) = 1 := by
  rw [← isSeparable_iff_finInsepDegree_eq_one, IntermediateField.isSeparable_adjoin_iff_isSeparable]
  rintro x (rfl | rfl)
  · exact sep_z ω hω
  · simpa using isSeparable_algebraMap (F := K) (K := L) 0

lemma exists_ω : ∃ ω : L, ω ^ 2 + ω + 1 = 0 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : L[X]).degree = 2 := by compute_degree!
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : L[X])
    (by rw [hdeg]; exact two_ne_zero)
  exact ⟨ω, by simpa using hω⟩

lemma not_pow : ¬ ((∃ c : K, c ^ 2 = 1 + t) ∧ ∃ d : K, d ^ 2 = 0) := by
  rintro ⟨h1, -⟩
  exact not_sq (1 + Polynomial.X) (by compute_degree!) (by rw [← one_add_t_eq]; exact h1)

end OMA.H_mo235173

open OMA.H_mo235173
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235173.main) := by
  intro h
  obtain ⟨ω, hω⟩ := exists_ω
  have := h K 2 not_perfect W ordinary (1 + t) 0 hP not_div not_pow 1 le_rfl (ω + τ) 0
    (hP1 ω hω) (double_P1 ω hω)
  rw [insep_one ω hω] at this
  norm_num at this
