import OMAStatements.S_mo_189282
import Mathlib

-- Problem: mo-189282
-- Upstream: https://mathoverflow.net/questions/189282
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_189282
open OMA.S_mo_189282 MvPolynomial

theorem sq0 (x y : Fin 3 → ℝ) :
    sqDist x y = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 := by
  simp [sqDist, Fin.sum_univ_three]

theorem mem_sphere (y : Fin 3 → ℝ) :
    y ∈ zeroSet spherePoly ↔ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
  simp [zeroSet, spherePoly, sub_eq_zero]

theorem grad_sphere (y : Fin 3 → ℝ) (i : Fin 3) : polyGrad spherePoly y i = 2 * y i := by
  fin_cases i <;> simp [polyGrad, spherePoly, pderiv_X]

theorem mem_ell (a y : Fin 3 → ℝ) :
    y ∈ zeroSet (ellipsoidPoly a) ↔ a 0 * y 0 ^ 2 + a 1 * y 1 ^ 2 + a 2 * y 2 ^ 2 = 1 := by
  simp [zeroSet, ellipsoidPoly, Fin.sum_univ_three, sub_eq_zero]

theorem grad_ell (a y : Fin 3 → ℝ) (i : Fin 3) :
    polyGrad (ellipsoidPoly a) y i = 2 * a i * y i := by
  fin_cases i <;>
    simp [polyGrad, ellipsoidPoly, Fin.sum_univ_three, pderiv_X] <;> ring

theorem hasStrict (p : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    HasStrictFDerivAt (fun z : Fin 3 → ℝ => aeval z p)
      (∑ i, (aeval y (pderiv i p)) •
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) y := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : (fun z : Fin 3 → ℝ => aeval z (C a : MvPolynomial (Fin 3) ℝ)) = fun _ => a := by
      funext z; simp
    rw [e]
    exact (hasStrictFDerivAt_const a y).congr_fderiv (by simp)
  | add p q hp hq =>
    have e : (fun z : Fin 3 → ℝ => aeval z (p + q)) =
        (fun z : Fin 3 → ℝ => aeval z p) + (fun z : Fin 3 → ℝ => aeval z q) := by
      funext z; simp
    rw [e]
    exact (hp.add hq).congr_fderiv (by simp [add_smul, Finset.sum_add_distrib])
  | mul_X p n hp =>
    have e : (fun z : Fin 3 → ℝ => aeval z (p * X n)) =
        (fun z : Fin 3 → ℝ => aeval z p) * (fun z : Fin 3 → ℝ => z n) := by
      funext z; simp
    rw [e]
    refine (hp.mul (hasStrictFDerivAt_apply n y)).congr_fderiv ?_
    ext v
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, Finset.mul_sum,
      add_mul]
    have h1 : ∑ x, (eval y) (if n = x then p else 0) * v x = eval y p * v n := by
      rw [Finset.sum_eq_single n (fun x _ hx => by rw [if_neg (Ne.symm hx)]; simp) (by simp)]
      simp
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem part1 (f : MvPolynomial (Fin 3) ℝ)
    (hne : (zeroSet f).Nonempty) (hc : IsCompact (zeroSet f))
    (x : Fin 3 → ℝ) (hx : x ∉ zeroSet f) :
    ∃ y₀ ∈ zeroSet f, (∀ y ∈ zeroSet f, sqDist x y₀ ≤ sqDist x y) ∧ 0 < sqDist x y₀ := by
  have hcont : Continuous (sqDist x) := by unfold sqDist; fun_prop
  obtain ⟨y0, hy0, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  refine ⟨y0, hy0, fun y hy => hmin hy, ?_⟩
  rw [sq0]
  by_contra hnp
  have h := not_lt.mp hnp
  have e0 : y0 0 = x 0 := by
    nlinarith [sq_nonneg (y0 0 - x 0), sq_nonneg (y0 1 - x 1), sq_nonneg (y0 2 - x 2)]
  have e1 : y0 1 = x 1 := by
    nlinarith [sq_nonneg (y0 0 - x 0), sq_nonneg (y0 1 - x 1), sq_nonneg (y0 2 - x 2)]
  have e2 : y0 2 = x 2 := by
    nlinarith [sq_nonneg (y0 0 - x 0), sq_nonneg (y0 1 - x 1), sq_nonneg (y0 2 - x 2)]
  have : y0 = x := by
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  exact hx (this ▸ hy0)

theorem part2 (f : MvPolynomial (Fin 3) ℝ) (x y₀ : Fin 3 → ℝ)
    (hy0 : y₀ ∈ zeroSet f) (hmin : IsLocalMinOn (sqDist x) (zeroSet f) y₀)
    (hgrad : polyGrad f y₀ ≠ 0) :
    ∃ lam : ℝ, ∀ i : Fin 3, y₀ i - x i = lam * polyGrad f y₀ i := by
  have hF := hasStrict f y₀
  have hφ : HasStrictFDerivAt (sqDist x)
      (∑ i, ((2 • (y₀ i - x i) ^ (2 - 1)) •
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ))) y₀ := by
    unfold sqDist
    exact HasStrictFDerivAt.fun_sum (fun i _ =>
      ((hasStrictFDerivAt_apply i y₀).sub_const (x i)).pow 2)
  have hset : {z : Fin 3 → ℝ | aeval z f = aeval y₀ f} = zeroSet f := by
    ext z
    have : aeval y₀ f = 0 := hy0
    simp [zeroSet, this]
  have hextr : IsLocalExtrOn (sqDist x) {z : Fin 3 → ℝ | aeval z f = aeval y₀ f} y₀ := by
    rw [hset]; exact Or.inl hmin
  obtain ⟨a, b, hab, h0⟩ :=
    IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d hextr hF hφ
  have hi : ∀ i : Fin 3, a * polyGrad f y₀ i + b * (2 * (y₀ i - x i)) = 0 := by
    intro i
    have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h0
    simpa [polyGrad, Pi.single_apply, Finset.sum_ite_eq] using h
  by_cases hb : b = 0
  · exfalso
    have ha : a ≠ 0 := fun ha => hab (by rw [ha, hb]; rfl)
    apply hgrad
    funext i
    have := hi i
    rw [hb] at this
    simpa [ha] using this
  · refine ⟨-a / (2 * b), fun i => ?_⟩
    have := hi i
    field_simp
    linarith

theorem sphere_compact : IsCompact (zeroSet spherePoly) := by
  have hset : zeroSet spherePoly = {y : Fin 3 → ℝ | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1} :=
    Set.ext mem_sphere
  rw [hset]
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · apply (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset
    intro y hy
    have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    have b0 : y 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    have b1 : y 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    have b2 : y 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    have b : ∀ i, y i ^ 2 ≤ 1 := by
      intro i
      fin_cases i
      · exact b0
      · exact b1
      · exact b2
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [b i]

theorem sphere_main (x : Fin 3 → ℝ) (r : ℝ) (p yNeg : Fin 3 → ℝ) (hr : 0 < r)
    (hxp : ∀ i, x i = r * p i) (hN : ∀ i, yNeg i = -p i)
    (hp1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1) :
    p ≠ yNeg ∧
    {y ∈ zeroSet spherePoly |
      ∃ lam : ℝ, ∀ i : Fin 3, y i - x i = lam * polyGrad spherePoly y i} = {p, yNeg} ∧
    (∀ y ∈ zeroSet spherePoly, sqDist x p ≤ sqDist x y ∧ sqDist x y ≤ sqDist x yNeg) ∧
    (∀ y ∈ zeroSet spherePoly, sqDist x y = sqDist x p → y = p) := by
  have E1 : ∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
      sqDist x y = 1 - 2 * r * (y 0 * p 0 + y 1 * p 1 + y 2 * p 2) + r ^ 2 := by
    intro y hy
    rw [sq0, hxp 0, hxp 1, hxp 2]
    linear_combination hy + r ^ 2 * hp1
  have E2 : sqDist x p = (1 - r) ^ 2 := by
    rw [sq0, hxp 0, hxp 1, hxp 2]
    linear_combination (1 - r) ^ 2 * hp1
  have E3 : sqDist x yNeg = (1 + r) ^ 2 := by
    rw [sq0, hxp 0, hxp 1, hxp 2, hN 0, hN 1, hN 2]
    linear_combination (1 + r) ^ 2 * hp1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : p 0 = 0 := by have := hN 0; rw [← h] at this; linarith
    have h1 : p 1 = 0 := by have := hN 1; rw [← h] at this; linarith
    have h2 : p 2 = 0 := by have := hN 2; rw [← h] at this; linarith
    rw [h0, h1, h2] at hp1
    norm_num at hp1
  · ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, mem_sphere,
      grad_sphere]
    constructor
    · rintro ⟨hy, lam, hl⟩
      have e : ∀ i, y i * (1 - 2 * lam) = r * p i := by
        intro i
        have := hl i
        rw [hxp i] at this
        linarith
      have hsum : (y 0 * (1 - 2 * lam)) ^ 2 + (y 1 * (1 - 2 * lam)) ^ 2 +
          (y 2 * (1 - 2 * lam)) ^ 2 = (r * p 0) ^ 2 + (r * p 1) ^ 2 + (r * p 2) ^ 2 := by
        rw [e 0, e 1, e 2]
      have ht : (1 - 2 * lam) * (1 - 2 * lam) = r * r := by
        linear_combination hsum - (1 - 2 * lam) ^ 2 * hy + r ^ 2 * hp1
      rcases mul_self_eq_mul_self_iff.mp ht with h | h
      · left
        funext i
        have := e i
        rw [h] at this
        exact mul_left_cancel₀ hr.ne' (by linarith)
      · right
        funext i
        have := e i
        rw [h] at this
        rw [hN i]
        exact mul_left_cancel₀ hr.ne' (by linarith)
    · rintro (rfl | rfl)
      · refine ⟨hp1, (1 - r) / 2, fun i => ?_⟩
        rw [hxp i]; ring
      · refine ⟨by rw [hN 0, hN 1, hN 2]; linarith, (1 + r) / 2, fun i => ?_⟩
        rw [hxp i, hN i]; ring
  · intro y hy
    rw [mem_sphere] at hy
    rw [E1 y hy, E2, E3]
    have hd1 : y 0 * p 0 + y 1 * p 1 + y 2 * p 2 ≤ 1 := by
      nlinarith [sq_nonneg (y 0 - p 0), sq_nonneg (y 1 - p 1), sq_nonneg (y 2 - p 2)]
    have hd2 : -1 ≤ y 0 * p 0 + y 1 * p 1 + y 2 * p 2 := by
      nlinarith [sq_nonneg (y 0 + p 0), sq_nonneg (y 1 + p 1), sq_nonneg (y 2 + p 2)]
    constructor
    · nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hd1)]
    · nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hd2)]
  · intro y hy h
    rw [mem_sphere] at hy
    rw [E1 y hy, E2] at h
    have h1 : r * (1 - (y 0 * p 0 + y 1 * p 1 + y 2 * p 2)) = 0 := by linarith
    have hd : y 0 * p 0 + y 1 * p 1 + y 2 * p 2 = 1 := by
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hr.ne'
      · linarith
    have e0 : y 0 = p 0 := by
      nlinarith [sq_nonneg (y 0 - p 0), sq_nonneg (y 1 - p 1), sq_nonneg (y 2 - p 2)]
    have e1 : y 1 = p 1 := by
      nlinarith [sq_nonneg (y 0 - p 0), sq_nonneg (y 1 - p 1), sq_nonneg (y 2 - p 2)]
    have e2 : y 2 = p 2 := by
      nlinarith [sq_nonneg (y 0 - p 0), sq_nonneg (y 1 - p 1), sq_nonneg (y 2 - p 2)]
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2

theorem sec_eq (a x : Fin 3 → ℝ) :
    secularPoly a x =
      Polynomial.C (a 0 * x 0 ^ 2) * ((1 - Polynomial.C (2 * a 1) * Polynomial.X) ^ 2 *
        (1 - Polynomial.C (2 * a 2) * Polynomial.X) ^ 2) +
      Polynomial.C (a 1 * x 1 ^ 2) * ((1 - Polynomial.C (2 * a 0) * Polynomial.X) ^ 2 *
        (1 - Polynomial.C (2 * a 2) * Polynomial.X) ^ 2) +
      Polynomial.C (a 2 * x 2 ^ 2) * ((1 - Polynomial.C (2 * a 0) * Polynomial.X) ^ 2 *
        (1 - Polynomial.C (2 * a 1) * Polynomial.X) ^ 2) -
      (1 - Polynomial.C (2 * a 0) * Polynomial.X) ^ 2 *
        (1 - Polynomial.C (2 * a 1) * Polynomial.X) ^ 2 *
        (1 - Polynomial.C (2 * a 2) * Polynomial.X) ^ 2 := by
  unfold secularPoly
  rw [Fin.sum_univ_three, Fin.prod_univ_three,
    show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
    show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
    show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]

theorem lin_deg (c : ℝ) (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
  rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;>
    simp [Polynomial.natDegree_C_mul_X c hc]

theorem part4 (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    (secularPoly a x).natDegree = 6 ∧
    (∀ y ∈ zeroSet (ellipsoidPoly a), ∀ lam : ℝ,
      (∀ i : Fin 3, y i - x i = lam * polyGrad (ellipsoidPoly a) y i) →
      (secularPoly a x).eval lam = 0 ∧
      ((∀ i, x i ≠ 0) →
        ∀ i : Fin 3, 1 - 2 * lam * a i ≠ 0 ∧ y i = x i / (1 - 2 * lam * a i))) := by
  constructor
  · rw [sec_eq]
    have d0 := lin_deg (2 * a 0) (by have := ha 0; positivity)
    have d1 := lin_deg (2 * a 1) (by have := ha 1; positivity)
    have d2 := lin_deg (2 * a 2) (by have := ha 2; positivity)
    have n0 : (1 - Polynomial.C (2 * a 0) * Polynomial.X : Polynomial ℝ) ≠ 0 :=
      Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [d0]; norm_num)
    have n1 : (1 - Polynomial.C (2 * a 1) * Polynomial.X : Polynomial ℝ) ≠ 0 :=
      Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [d1]; norm_num)
    have n2 : (1 - Polynomial.C (2 * a 2) * Polynomial.X : Polynomial ℝ) ≠ 0 :=
      Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [d2]; norm_num)
    have hB : ((1 - Polynomial.C (2 * a 0) * Polynomial.X : Polynomial ℝ) ^ 2 *
        (1 - Polynomial.C (2 * a 1) * Polynomial.X) ^ 2 *
        (1 - Polynomial.C (2 * a 2) * Polynomial.X) ^ 2).natDegree = 6 := by
      rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 2 n0) (pow_ne_zero 2 n1))
        (pow_ne_zero 2 n2), Polynomial.natDegree_mul (pow_ne_zero 2 n0) (pow_ne_zero 2 n1),
        Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow, d0, d1, d2]
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt, hB]
    rw [hB]
    refine lt_of_le_of_lt ?_ (by norm_num : 4 < 6)
    compute_degree
  · intro y hy lam hl
    rw [mem_ell] at hy
    have hx : ∀ i, x i = y i * (1 - 2 * lam * a i) := by
      intro i
      have := hl i
      rw [grad_ell] at this
      linarith
    constructor
    · rw [sec_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      rw [hx 0, hx 1, hx 2]
      linear_combination ((1 - 2 * lam * a 0) ^ 2 * (1 - 2 * lam * a 1) ^ 2 *
        (1 - 2 * lam * a 2) ^ 2) * hy
    · intro hxne i
      have hne : 1 - 2 * lam * a i ≠ 0 := by
        intro h0
        apply hxne i
        rw [hx i, h0, mul_zero]
      exact ⟨hne, eq_div_of_mul_eq hne (hx i).symm⟩

end OMA.Aux_mo_189282

theorem OMA.solution : type_of% @OMA.S_mo_189282.main := by
  refine ⟨OMA.Aux_mo_189282.part1, OMA.Aux_mo_189282.part2,
    ⟨OMA.Aux_mo_189282.sphere_compact, ?_, ?_, ?_⟩, OMA.Aux_mo_189282.part4⟩
  · refine ⟨![1, 0, 0], ?_⟩
    rw [OMA.Aux_mo_189282.mem_sphere]
    simp
  · intro x hx r yPos yNeg
    have hs : OMA.S_mo_189282.sqDist 0 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [OMA.Aux_mo_189282.sq0]; simp
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra h
      have h' := not_lt.mp h
      apply hx
      have e0 : x 0 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have e1 : x 1 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have e2 : x 2 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by rw [hs]; exact hpos)
    have hrr : r * r = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [← hs]; exact Real.mul_self_sqrt (by rw [hs]; exact hpos.le)
    have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [← hrr]; ring
    refine OMA.Aux_mo_189282.sphere_main x r yPos yNeg hr0 (fun i => ?_) (fun i => ?_) ?_
    · show x i = r * (x i / r)
      field_simp
    · show -x i / r = -(x i / r)
      ring
    · show (x 0 / r) ^ 2 + (x 1 / r) ^ 2 + (x 2 / r) ^ 2 = 1
      field_simp
      linarith
  · intro y hy
    rw [OMA.Aux_mo_189282.mem_sphere] at hy
    rw [OMA.Aux_mo_189282.sq0]
    simpa using hy
