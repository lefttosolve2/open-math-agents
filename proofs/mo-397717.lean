import OMAStatements.S_mo_397717

open scoped QuadraticAlgebra

namespace MO397717

abbrev L := QuadraticAlgebra ℚ 2 0

private theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  exact (by norm_num : ¬ IsSquare (2 : ℚ)) ⟨q, by simpa [pow_two] using h.symm⟩

instance : Fact (∀ q : ℚ, q ^ 2 ≠ 2 + 0 * q) :=
  ⟨fun q => by simpa using rat_sq_ne_two q⟩

instance : NumberField L where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem degree_L : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two (2 : ℚ) 0

abbrev r : L := QuadraticAlgebra.omega

@[simp] theorem r_sq : r ^ 2 = 2 := by
  rw [pow_two]
  apply QuadraticAlgebra.ext
  · norm_num [r, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat]
  · norm_num [r, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_ofNat]

theorem r_ne_zero : r ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.im h
  norm_num [r] at hh

def sigma : L ≃ₐ[ℚ] L where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' _ _ := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' q := by
    change star (QuadraticAlgebra.C q : L) = QuadraticAlgebra.C q
    ext <;> simp

@[simp] theorem sigma_r : sigma r = -r := by
  change star (r : L) = -r
  ext <;> simp

theorem sigma_eq_self_iff (z : L) :
    sigma z = z ↔ ∃ q : ℚ, algebraMap ℚ L q = z := by
  constructor
  · intro h
    have hi := congrArg QuadraticAlgebra.im h
    change -z.im = z.im at hi
    have him : z.im = 0 := by linarith
    refine ⟨z.re, ?_⟩
    change (QuadraticAlgebra.C z.re : L) = z
    ext <;> simp [him]
  · rintro ⟨q, rfl⟩
    exact sigma.commutes q

theorem sq_ne_neg14 (z : L) : z ^ 2 ≠ -14 := by
  intro hz
  have hre : z.re * z.re + 2 * z.im * z.im = -14 := by
    simpa only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.re_ofNat] using congrArg QuadraticAlgebra.re hz
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem sq_ne_14 (z : L) : z ^ 2 ≠ 14 := by
  intro hz
  have hre : z.re * z.re + 2 * z.im * z.im = 14 := by
    simpa only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat] using
      congrArg QuadraticAlgebra.re hz
  have him : z.re * z.im + z.im * z.re = 0 := by
    simpa [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_ofNat] using
      congrArg QuadraticAlgebra.im hz
  have hv : z.re * z.im = 0 := by
    rw [mul_comm z.im z.re] at him
    linarith
  rcases mul_eq_zero.mp hv with h | h
  · have h7 : z.im * z.im = 7 := by
      rw [h, zero_mul, zero_add, mul_assoc] at hre
      linarith
    exact (by norm_num : ¬ IsSquare (7 : ℚ)) ⟨z.im, h7.symm⟩
  · have h14 : z.re * z.re = 14 := by simpa [h] using hre
    exact (by norm_num : ¬ IsSquare (14 : ℚ)) ⟨z.re, h14.symm⟩

end MO397717

open scoped Classical WeierstrassCurve
open WeierstrassCurve WeierstrassCurve.Affine

namespace MO397717

abbrev W : WeierstrassCurve ℚ := ⟨0, 0, 0, 14, 0⟩

abbrev E (L : Type*) [Field L] [Algebra ℚ L] : WeierstrassCurve.Affine L :=
  W.toAffine⁄L

variable {L : Type*} [Field L] [Algebra ℚ L]

@[simp] theorem E_a1 : (E L).a₁ = 0 := by simp [W, WeierstrassCurve.baseChange]
@[simp] theorem E_a2 : (E L).a₂ = 0 := by simp [W, WeierstrassCurve.baseChange]
@[simp] theorem E_a3 : (E L).a₃ = 0 := by simp [W, WeierstrassCurve.baseChange]
@[simp] theorem E_a4 : (E L).a₄ = 14 := by norm_num [W, WeierstrassCurve.baseChange]
@[simp] theorem E_a6 : (E L).a₆ = 0 := by simp [W, WeierstrassCurve.baseChange]

instance E_elliptic [CharZero L] : (E L).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.baseChange, W,
    WeierstrassCurve.toAffine]

@[simp] theorem E_negY (x y : L) : (E L).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, W,
    WeierstrassCurve.toAffine]

theorem E_equation (x y : L) : (E L).Equation x y ↔ y ^ 2 = x ^ 3 + 14 * x := by
  norm_num [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.baseChange, W,
    WeierstrassCurve.toAffine]

theorem E_addX (x x' m : L) : (E L).addX x x' m = m ^ 2 - x - x' := by
  simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange, W,
    WeierstrassCurve.toAffine]

theorem E_addY (x x' y m : L) :
    (E L).addY x x' y m = -(m * (m ^ 2 - x - x' - x) + y) := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, E_negY, E_addX]

variable [CharZero L]

def T (L : Type*) [Field L] [CharZero L] [Algebra ℚ L] : (E L).Point :=
  .some 0 0 (by exact (equation_iff_nonsingular.mp ((E_equation 0 0).2 (by norm_num))))

theorem T_ne_zero : T L ≠ 0 := Point.some_ne_zero _

theorem two_nsmul_T [DecidableEq L] : 2 • T L = 0 := by
  rw [two_nsmul]
  unfold T
  apply Point.add_self_of_Y_eq
  simp only [E_negY, neg_zero]

def Q : (E ℚ).Point :=
  .some (1 / 4) (15 / 8) (by
    apply equation_iff_nonsingular.mp
    apply (E_equation _ _).2
    norm_num)

def P (r : L) (hr : r ^ 2 = 2) : (E L).Point :=
  .some (4 + r) (4 + 8 * r) (by
    apply equation_iff_nonsingular.mp
    apply (E_equation _ _).2
    linear_combination (52 - r) * hr)

variable [DecidableEq L]

noncomputable abbrev inclPoints : (E ℚ).Point →+ (E L).Point :=
  Point.baseChange (W' := W.toAffine) ℚ L

noncomputable abbrev conjPoints (σ : L ≃ₐ[ℚ] L) : (E L).Point →+ (E L).Point :=
  Point.map (W' := W.toAffine) σ.toAlgHom

omit [Algebra ℚ L] [DecidableEq L] in
private theorem root_ne_zero (r : L) (hr : r ^ 2 = 2) : r ≠ 0 := by
  intro h
  rw [h] at hr
  norm_num at hr

omit [Algebra ℚ L] [DecidableEq L] in
private theorem P_y_ne_zero (r : L) (hr : r ^ 2 = 2) : 4 + 8 * r ≠ 0 := by
  intro h
  have hr' : r = -(1 / 2 : L) := by linear_combination (1 / 8 : L) * h
  rw [hr'] at hr
  norm_num at hr

private theorem P_slope_self (r : L) (hr : r ^ 2 = 2) :
    (E L).slope (4 + r) (4 + r) (4 + 8 * r) (4 + 8 * r) = 2 * r + 1 / 2 := by
  have h2y : (4 + 8 * r) - -(4 + 8 * r) ≠ 0 := by
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero (by norm_num) (P_y_ne_zero r hr)
  have hy : (4 + 8 * r) ≠ (E L).negY (4 + r) (4 + 8 * r) := by
    rw [E_negY, ← sub_ne_zero]
    exact h2y
  rw [slope_of_Y_ne rfl hy]
  simp only [E_a1, E_a2, E_a4, zero_mul, mul_zero, add_zero, sub_zero, E_negY]
  apply (div_eq_iff h2y).mpr
  linear_combination -29 * hr

theorem two_nsmul_P (r : L) (hr : r ^ 2 = 2) :
    2 • P r hr = inclPoints Q := by
  rw [two_nsmul]
  unfold P Q
  rw [Point.map_some, Point.add_self_of_Y_ne]
  · simp only [Point.some.injEq, P_slope_self r hr, E_addX, E_addY]
    constructor
    · norm_num
      linear_combination 4 * hr
    · norm_num
      linear_combination (2 + (2 * r + 1 / 2) * (-4)) * hr
  · rw [E_negY]
    intro h
    apply P_y_ne_zero r hr
    linear_combination (1 / 2 : L) * h

theorem T_inclPoints : inclPoints (T ℚ) = T L := by
  unfold T
  rw [Point.map_some]
  simp only [map_zero]

omit [CharZero L] in
theorem conjPoints_base (σ : L ≃ₐ[ℚ] L) (p : (E ℚ).Point) :
    conjPoints σ (inclPoints p) = inclPoints p :=
  Point.map_baseChange (W' := W.toAffine) σ.toAlgHom p

theorem conj_P_ne (r : L) (hr : r ^ 2 = 2) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ r = -r) : conjPoints σ (P r hr) ≠ P r hr := by
  unfold P
  rw [Point.map_some]
  intro heq
  have h := (Point.some.inj heq).1
  change σ (4 + r) = 4 + r at h
  simp only [map_add, map_ofNat, hσ] at h
  apply root_ne_zero r hr
  linear_combination -(1 / 2 : L) * h

theorem conj_P_eq_add_T (r : L) (hr : r ^ 2 = 2) (σ : L ≃ₐ[ℚ] L)
    (hσ : σ r = -r) : conjPoints σ (P r hr) = P r hr + T L := by
  have hx : 4 + r ≠ 0 := by
    intro h
    have hr' : r = -(4 : L) := by linear_combination h
    rw [hr'] at hr
    norm_num at hr
  have hm : (E L).slope (4 + r) 0 (4 + 8 * r) 0 = 2 * r := by
    rw [slope_of_X_ne hx, sub_zero, sub_zero]
    apply (div_eq_iff hx).mpr
    linear_combination -2 * hr
  unfold P T
  rw [Point.map_some, Point.add_of_X_ne hx]
  have hσ' : σ.toAlgHom r = -r := hσ
  simp only [Point.some.injEq, map_add, map_mul, map_ofNat, hσ', hm, E_addX, E_addY]
  constructor
  · linear_combination -4 * hr
  · linear_combination (8 * r - 4) * hr

end MO397717

namespace MO397717

open WeierstrassCurve

section TwoPrimary

variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [DecidableEq L]

private theorem twoTorsion_eq_zero_or_T (hneg : ∀ x : L, x ^ 2 ≠ -14)
    (P : Affine.Point (E L)) (h : (2 : ℕ) • P = 0) :
    P = 0 ∨ P = T L := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y hP =>
    rw [two_nsmul] at h
    have hp := add_eq_zero_iff_eq_neg.mp h
    rw [Affine.Point.neg_some] at hp
    have hy : y = -y := by
      simpa only [E_negY] using (Affine.Point.some.inj hp).2
    have hy0 : y = 0 := by
      apply (mul_eq_zero.mp (show (2 : L) * y = 0 by linear_combination hy)).resolve_left
      norm_num
    have hcurve := (E_equation x y).mp hP.1
    rw [hy0] at hcurve
    have hxproduct : x * (x ^ 2 + 14) = 0 := by linear_combination -hcurve
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp hxproduct with hx0 | hx
      · exact hx0
      · exact (hneg x (by linear_combination hx)).elim
    right
    subst x
    subst y
    rfl

private theorem two_nsmul_ne_T (hpos : ∀ x : L, x ^ 2 ≠ 14) (P : Affine.Point (E L)) :
    (2 : ℕ) • P ≠ T L := by
  intro h
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, nsmul_zero] at h
    exact (T_ne_zero (L := L)) h.symm
  | some x y hP =>
    have hy : y ≠ (E L).negY x y := by
      intro hy
      exact (T_ne_zero (L := L)) (h.symm.trans
        ((two_nsmul (Affine.Point.some x y hP)).trans (Affine.Point.add_self_of_Y_eq hy)))
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy] at h
    unfold T at h
    have hx := (Affine.Point.some.inj h).1
    change (E L).addX x x ((E L).slope x x y y) = 0 at hx
    rw [Affine.slope_of_Y_ne rfl hy] at hx
    have hden : y - -y = 2 * y := by ring
    have hx0 : ((3 * x ^ 2 + 14) / (2 * y)) ^ 2 - x - x = 0 := by
      simpa only [E_addX, E_a1, E_a2, E_a4, zero_mul, mul_zero, add_zero, sub_zero,
        E_negY, hden] using hx
    have h2y : (2 : L) * y ≠ 0 := by
      apply mul_ne_zero (by norm_num)
      intro hy0
      apply hy
      simp only [hy0, E_negY, neg_zero]
    have hs : ((3 * x ^ 2 + 14) / (2 * y)) ^ 2 = 2 * x := by linear_combination hx0
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h2y)] at hs
    have heq := (E_equation x y).mp hP.1
    have hsq : (x ^ 2 - 14) ^ 2 = 0 := by linear_combination hs + (8 * x) * heq
    exact hpos x (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hsq))

/-- The square classes of 14 and -14 exclude all further two-primary torsion. -/
theorem twoPrimary_eq_zero_or_T (hneg : ∀ x : L, x ^ 2 ≠ -14)
    (hpos : ∀ x : L, x ^ 2 ≠ 14) (n : ℕ) (P : Affine.Point (E L))
    (h : (2 ^ n : ℕ) • P = 0) : P = 0 ∨ P = T L := by
  induction n generalizing P with
  | zero => exact Or.inl (by simpa using h)
  | succ n ih =>
    have hD : (2 ^ n : ℕ) • ((2 : ℕ) • P) = 0 := by
      rw [← mul_nsmul, ← pow_succ']
      exact h
    rcases ih _ hD with h₀ | hT
    · exact twoTorsion_eq_zero_or_T hneg P h₀
    · exact (two_nsmul_ne_T hpos P hT).elim

end TwoPrimary

end MO397717

open scoped WeierstrassCurve BigOperators
open Function

namespace MO397717

open OMA.S_mo_397717 (Points lift proj)
open WeierstrassCurve.Affine

section Norm

variable {K L M : Type} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [DecidableEq K] [DecidableEq L] [DecidableEq M]

private theorem fixed_point_descends [IsGalois K M] (W : WeierstrassCurve K)
    (x : Points W M) (hx : ∀ σ : M ≃ₐ[K] M, Point.map σ.toAlgHom x = x) :
    x ∈ (lift (L := M) W).range := by
  cases x with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hp =>
    have hfix (σ : M ≃ₐ[K] M) : σ x = x ∧ σ y = y := by
      have he := hx σ
      rw [Point.map_some] at he
      exact Point.some.inj he
    obtain ⟨x₀, hx₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2
      (fun σ => (hfix σ).1)
    obtain ⟨y₀, hy₀⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).2
      (fun σ => (hfix σ).2)
    have hp₀ : (W.toAffine⁄K).Nonsingular x₀ y₀ := by
      apply (W.toAffine.baseChange_nonsingular (Algebra.ofId K M).injective x₀ y₀).mp
      simpa [hx₀, hy₀] using hp
    exact ⟨Point.some x₀ y₀ hp₀, by
      change Point.map (Algebra.ofId K M) _ = _
      rw [Point.map_some]
      simp only [Point.some.injEq]
      change (algebraMap K M x₀ = x) ∧ (algebraMap K M y₀ = y)
      exact ⟨hx₀, hy₀⟩⟩

private def permEmb (σ : M ≃ₐ[K] M) : (L →ₐ[K] M) ≃ (L →ₐ[K] M) where
  toFun f := σ.toAlgHom.comp f
  invFun f := σ.symm.toAlgHom.comp f
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

variable [CharZero K] [FiniteDimensional K L]

private theorem degree_saturates (W : WeierstrassCurve K) (P : Points W L)
    {n : ℕ} (hn : 0 < n) (hP : n • P ∈ (lift (L := L) W).range) :
    ∃ Q : Points W K, IsOfFinAddOrder
      (Module.finrank K L • P - (lift (L := L) W) Q) := by
  classical
  let M := AlgebraicClosure K
  let f : L →ₐ[K] M := IsAlgClosed.lift
  let N : Points W M := ∑ j : L →ₐ[K] M, Point.map j P
  have hN (σ : M ≃ₐ[K] M) : Point.map σ.toAlgHom N = N := by
    dsimp only [N]
    rw [map_sum]
    exact Fintype.sum_equiv (permEmb σ)
      (fun j => Point.map σ.toAlgHom (Point.map j P)) (fun j => Point.map j P)
      (fun j => Point.map_map j σ.toAlgHom P)
  obtain ⟨Q, hQ⟩ := fixed_point_descends W N hN
  obtain ⟨R, hR⟩ := hP
  have hconst (j : L →ₐ[K] M) :
      n • Point.map j P = (lift (L := M) W) R := by
    rw [← map_nsmul, ← hR]
    exact Point.map_baseChange j R
  have hsum : n • N = Module.finrank K L • (lift (L := M) W) R := by
    simp only [N, Finset.smul_sum, hconst, Finset.sum_const, Finset.card_univ]
    rw [AlgHom.card K L M]
  refine ⟨Q, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩⟩
  apply (Point.map_injective (W' := W.toAffine) f)
  simp only [map_zero, nsmul_sub, map_sub, map_nsmul, Point.map_baseChange, hQ]
  rw [smul_comm, hconst, hsum, sub_self]

end Norm

open OMA.S_mo_397717 (Points lift proj)

theorem torsion_lift {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharZero K] [FiniteDimensional K L] [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve K) :
    (∀ t : Points W L, IsOfFinAddOrder t → proj W t = 0 →
      ∃ s : Points W K, IsOfFinAddOrder s ∧ lift W s = t) ∧
    ∀ c : Points W L ⧸ (lift (L := L) W).range, IsOfFinAddOrder c →
      ∃ t : Points W L, IsOfFinAddOrder t ∧ proj W t = Module.finrank K L • c := by
  constructor
  · intro t ht hq
    have hr : t ∈ (lift (L := L) W).range :=
      (QuotientAddGroup.eq_zero_iff t).mp hq
    obtain ⟨s, hs⟩ := hr
    obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    refine ⟨s, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩, hs⟩
    apply (Point.map_injective (W' := W.toAffine) (Algebra.ofId K L))
    change lift W (n • s) = lift W 0
    rw [map_nsmul, hs, hz, map_zero]
  · intro c hc
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective (lift (L := L) W).range c
    obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc
    have hP : n • P ∈ (lift (L := L) W).range := by
      apply (QuotientAddGroup.eq_zero_iff (n • P)).mp
      change proj W (n • P) = _
      rw [map_nsmul]
      exact hz
    obtain ⟨Q, hQ⟩ := degree_saturates W P hn hP
    refine ⟨_, hQ, ?_⟩
    rw [map_sub, map_nsmul]
    have hQzero : proj W (lift W Q : Points W L) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q, rfl⟩
    rw [hQzero, sub_zero]

end MO397717

open scoped Classical WeierstrassCurve
open OMA.S_mo_397717 (Points lift proj ExampleCurve)

namespace MO397717

noncomputable section

local instance : DecidableEq L := Classical.decEq L

private theorem no_torsion_lift (t : (E L).Point) (ht : IsOfFinAddOrder t) :
    conjPoints sigma t ≠ t + T L := by
  intro hd
  obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  obtain ⟨k, m, hm, heq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hpow : (2 ^ k : ℕ) • (m • t) = 0 := by
    rw [← mul_nsmul, Nat.mul_comm m, ← heq, hz]
  have hfixed : conjPoints sigma (m • t) = m • t := by
    rcases twoPrimary_eq_zero_or_T sq_ne_neg14 sq_ne_14 k (m • t) hpow with h | h
    · rw [h, map_zero]
    · rw [h, ← T_inclPoints, conjPoints_base]
  have hmT : m • T L = T L := by
    obtain ⟨a, rfl⟩ := hm
    have h2 : (2 : ℕ) • T L = 0 := two_nsmul_T (L := L)
    rw [add_nsmul, mul_nsmul, h2, nsmul_zero, zero_add, one_nsmul]
  have h := congrArg (fun v : (E L).Point => m • v) hd
  change m • conjPoints sigma t = m • (t + T L) at h
  have hh := (conjPoints sigma).map_nsmul m t
  rw [hfixed] at hh
  rw [← hh, nsmul_add, hmT] at h
  exact T_ne_zero (add_left_cancel (h.symm.trans (add_zero (m • t)).symm))

private theorem p_not_in_range :
    P r r_sq ∉ (lift (L := L) ExampleCurve).range := by
  rintro ⟨u, hu⟩
  change inclPoints u = P r r_sq at hu
  have he := conjPoints_base sigma u
  rw [hu] at he
  exact conj_P_ne r r_sq sigma sigma_r he

theorem explicit_counterexample :
    ExampleCurve.IsElliptic ∧ NumberField L ∧ Module.finrank ℚ L = 2 ∧
    ∃ c : Points ExampleCurve L ⧸
        (lift (L := L) ExampleCurve).range,
      c ≠ 0 ∧ (2 : ℕ) • c = 0 ∧
        ∀ t : Points ExampleCurve L, IsOfFinAddOrder t → proj ExampleCurve t ≠ c := by
  have hEll : ExampleCurve.IsElliptic := by
    constructor
    exact isUnit_iff_ne_zero.mpr (by
      norm_num [ExampleCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈])
  let p := P r r_sq
  refine ⟨hEll, inferInstance, degree_L, proj ExampleCurve p, ?_, ?_, ?_⟩
  · exact mt (QuotientAddGroup.eq_zero_iff (N := (lift (L := L) ExampleCurve).range) p).mp p_not_in_range
  · rw [← map_nsmul, two_nsmul_P]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q, rfl⟩
  · intro t ht h
    obtain ⟨v, ⟨u, rfl⟩, heq⟩ :=
      (QuotientAddGroup.mk'_eq_mk' (lift (L := L) ExampleCurve).range).mp h
    change t + inclPoints u = p at heq
    apply no_torsion_lift t ht
    have hd := conj_P_eq_add_T r r_sq sigma sigma_r
    change conjPoints sigma p = p + T L at hd
    rw [← heq, map_add, conjPoints_base] at hd
    apply add_right_cancel (b := inclPoints u)
    calc
      conjPoints sigma t + inclPoints u = (t + inclPoints u) + T L := hd
      _ = (t + T L) + inclPoints u := by abel

end

end MO397717

open MO397717 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_397717.main := by
  classical
  constructor
  · intro K F _ _ _ _ _ _ _ W _
    exact torsion_lift W
  · exact ⟨L, inferInstance, inferInstance, explicit_counterexample⟩
