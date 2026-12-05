import OMAReductions.R_DeGiorgi_DeGiorgi_seven_R1
-- Credit: @LordMike
-- The proof is the proof of DeGiorgi.DeGiorgi_eight.R2.H1 by @3e3dev (PR 55380), with the dimension 8 replaced by 7.

-- Step DeGiorgi.DeGiorgi_seven.R1.H1: hypothesis H1 of reduction DeGiorgi.DeGiorgi_seven.R1
-- Maximum principle for bounded entire solutions of the Allen-Cahn equation in dimension 7.
-- Proof: if u x0 > 1, the penalised function u - eps * |x|^2 attains a global maximum at some x1,
-- where every pure second derivative of u is at most 2 * eps, so the Laplacian is at most 14 * eps,
-- while the equation forces it to be at least u x0 - 1. The lower bound follows by applying this to -u.


open Filter Topology InnerProductSpace
open scoped Laplacian

/-- One-dimensional second derivative test with a quadratic penalty. -/
lemma q1 {h h' : ℝ → ℝ} {c z0 a b : ℝ}
    (hh : ∀ t, HasDerivAt h (h' t) t) (z3 : HasDerivAt h' c 0)
    (hmax : IsLocalMax (fun t : ℝ => h t - z0 * (a + b * t + t ^ 2)) 0) : c ≤ 2 * z0 := by
  by_contra hc
  push Not at hc
  set k : ℝ → ℝ := fun t : ℝ => h t - z0 * (a + b * t + t ^ 2) with hk
  have z7 : ∀ t, HasDerivAt k (h' t - z0 * (b + 2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => a + b * t + t ^ 2) (b + 2 * t) t := by
      have h2 := ((hasDerivAt_id t).const_mul b).const_add a
      have h3 := (hasDerivAt_pow 2 t)
      have h4 := h2.add h3
      convert h4 using 1
      all_goals first | rfl | (simp; done) | (norm_num; done) | (simp; ring) | ring
    exact (hh t).sub (h1.const_mul z0)
  have z12 : deriv k = fun t => h' t - z0 * (b + 2 * t) := funext fun t => (z7 t).deriv
  have z13 : HasDerivAt (fun t : ℝ => h' t - z0 * (b + 2 * t)) (c - z0 * 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => b + 2 * t) 2 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add b
      convert h2 using 1
      all_goals first | rfl | (simp; done) | (norm_num; done) | (simp; ring) | ring
    exact z3.sub (h1.const_mul z0)
  have z6 : deriv (deriv k) 0 = c - z0 * 2 := by
    rw [z12]
    exact z13.deriv
  have z11 : deriv k 0 = 0 := hmax.deriv_eq_zero
  have z9 : IsLocalMin k 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [z6]; linarith) z11 (z7 0).continuousAt
  have z4 : k =ᶠ[𝓝 0] fun _ => k 0 := by
    filter_upwards [hmax, z9] with t h1 h2
    exact le_antisymm h1 h2
  have h0 : deriv (deriv k) 0 = 0 := by
    have h1 := z4.deriv.deriv_eq
    rw [h1]
    simp
  rw [z6] at h0
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma q2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  exact (hd _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const v).const_add x))

lemma q3 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ f) := h1.differentiable (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v))
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v) t :=
    (hd _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const v).const_add x))
  have h3 := h2.clm_apply (hasDerivAt_const t v)
  simpa using h3

/-- At a global maximum of the penalised function, pure second derivatives are small. -/
lemma q4 {f : E → ℝ} (hf : ContDiff ℝ 2 f) {z0 : ℝ} {x1 v : E} (hv : ‖v‖ = 1)
    (hmax : ∀ y, f y - z0 * ‖y‖ ^ 2 ≤ f x1 - z0 * ‖x1‖ ^ 2) :
    iteratedFDeriv ℝ 2 f x1 ![v, v] ≤ 2 * z0 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hh := q2 hf x1 v
  have z3 := q3 hf x1 v 0
  simp only [zero_smul, add_zero] at z3
  refine q1 (a := ‖x1‖ ^ 2) (b := 2 * inner ℝ x1 v) hh z3 ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have hn : ‖x1 + t • v‖ ^ 2 = ‖x1‖ ^ 2 + 2 * inner ℝ x1 v * t + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h1 := hmax (x1 + t • v)
  simp only [zero_smul, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero]
  rw [hn] at h1
  linarith

abbrev E7 := EuclideanSpace ℝ (Fin 7)

lemma q5 (u : E7 → ℝ) (hu : DeGiorgi.IsBoundedSolution u) (x0 : E7) : u x0 ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hu.bounded
  set d : ℝ := u x0 - 1 with hd
  have z2 : 0 < d := by linarith
  set N : ℝ := ‖x0‖ ^ 2 + 1 with hN
  have z14 : 1 ≤ N := by have := sq_nonneg ‖x0‖; linarith
  set z0 : ℝ := d / (32 * N) with heps
  have z1 : 0 < z0 := by positivity
  have z16 : z0 * N * 32 = d := by rw [heps]; field_simp
  have z5 : Continuous fun x : E7 => u x - z0 * ‖x‖ ^ 2 :=
    hu.regular.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
  have z8 : Tendsto (fun x : E7 => u x - z0 * ‖x‖ ^ 2) (cocompact E7) atBot := by
    have h1 : Tendsto (fun x : E7 => ‖x‖ ^ 2) (cocompact E7) atTop :=
      (tendsto_pow_atTop (two_ne_zero)).comp tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun x : E7 => z0 * ‖x‖ ^ 2) (cocompact E7) atTop :=
      h1.const_mul_atTop z1
    have h3 : Tendsto (fun x : E7 => C + -(z0 * ‖x‖ ^ 2)) (cocompact E7) atBot :=
      tendsto_atBot_add_const_left _ C (tendsto_neg_atTop_atBot.comp h2)
    refine tendsto_atBot_mono (fun x => ?_) h3
    have := (le_abs_self _).trans (hC x)
    linarith
  obtain ⟨x1, hx1⟩ := z5.exists_forall_ge z8
  have z22 := hx1 x0
  have z20 : z0 * ‖x0‖ ^ 2 ≤ z0 * N := by
    apply mul_le_mul_of_nonneg_left _ z1.le
    rw [hN]; linarith
  have z19 : 0 ≤ z0 * ‖x1‖ ^ 2 := by positivity
  have hw : 1 + d / 2 ≤ u x1 := by nlinarith
  have z10 : ∀ i : Fin 7, iteratedFDeriv ℝ 2 u x1
      ![EuclideanSpace.basisFun (Fin 7) ℝ i, EuclideanSpace.basisFun (Fin 7) ℝ i] ≤ 2 * z0 := by
    intro i
    exact q4 hu.regular ((EuclideanSpace.basisFun (Fin 7) ℝ).orthonormal.1 i) hx1
  have hL := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 7) ℝ)) x1
  have z18 : Δ u x1 ≤ 14 * z0 := by
    rw [hL]
    calc _ ≤ ∑ _i : Fin 7, 2 * z0 := Finset.sum_le_sum fun i _ => z10 i
      _ = 14 * z0 := by simp; ring
  have z17 := hu.solution x1
  have z21 : z0 ≤ z0 * N := by nlinarith
  have z15 : d ≤ (u x1) ^ 3 - u x1 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ u x1 - 1 - d / 2) (by linarith : (0:ℝ) ≤ u x1)) (by linarith : (0:ℝ) ≤ u x1 + 1), mul_nonneg z2.le (by linarith : (0:ℝ) ≤ u x1 - 1), mul_nonneg z2.le (mul_nonneg (by linarith : (0:ℝ) ≤ u x1 - 1) (by linarith : (0:ℝ) ≤ u x1 - 1))]
  linarith

lemma q6 (u : E7 → ℝ) (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-u) := by
  refine ⟨hu.regular.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun y => by simpa using hC y⟩
  · intro y
    have h2 := hu.solution y
    rw [laplacian_neg]
    simp only [Pi.neg_apply]
    linear_combination (-1 : ℝ) * h2


theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_seven_R1.H1 := by
  intro u hu x
  rw [abs_le]
  refine ⟨?_, q5 u hu x⟩
  have h := q5 (-u) (q6 u hu) x
  simp only [Pi.neg_apply] at h
  linarith
