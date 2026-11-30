import OMAStatements.S_mo_450692
import Mathlib

/-!
Proof of mo-450692. Writing `c t = b t * exp (t x)`, the group law for `b` becomes
`c (s + t) = c s * c t`, so `c` is a one-parameter subgroup with tangent `x + y` at `0`,
hence `c t = exp (t (x + y))` (the product `c t * exp (-t (x + y))` has derivative zero).
Conversely `b t = exp (t (x + y)) * exp (-t x)` works; its determinant is one because
`det (exp (t z))` has derivative `trace z * det (exp (t z)) = 0` for 2 × 2 matrices.
-/

open scoped Matrix.Norms.Operator
open NormedSpace

namespace OMA.P_mo_450692

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]

theorem e_mul (z : A) (s t : ℝ) : exp (s • z) * exp (t • z) = exp ((s + t) • z) := by
  rw [add_smul, exp_add_of_commute (((Commute.refl z).smul_left s).smul_right t)]

theorem e_zero (z : A) : exp ((0 : ℝ) • z) = 1 := by simp

theorem e_mul_neg (z : A) (t : ℝ) : exp (t • z) * exp ((-t) • z) = 1 := by
  rw [e_mul, add_neg_cancel, e_zero]

theorem e_neg_mul (z : A) (t : ℝ) : exp ((-t) • z) * exp (t • z) = 1 := by
  rw [e_mul, neg_add_cancel, e_zero]

theorem one_param (c : ℝ → A) (w : A) (hc0 : c 0 = 1) (hadd : ∀ s t, c (s + t) = c s * c t)
    (hd : HasDerivAt c w 0) (t : ℝ) : c t = exp (t • w) := by
  have hder : ∀ u, HasDerivAt c (c u * w) u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => v - u) 1 u := (hasDerivAt_id u).sub_const u
    have hd' : HasDerivAt c w (u - u) := by rw [sub_self]; exact hd
    have h2 : HasDerivAt (fun v => c (v - u)) w u := by
      have := HasDerivAt.scomp (h := fun v : ℝ => v - u) u hd' h1
      simpa [Function.comp_def] using this
    have h3 := h2.const_mul (c u)
    have hfun : (fun v => c u * c (v - u)) = c := by
      funext v; rw [← hadd]; congr 1; ring
    rw [hfun] at h3
    exact h3
  have hg : ∀ u, HasDerivAt (fun v => c v * exp (v • (-w))) 0 u := by
    intro u
    have := (hder u).fun_mul (hasDerivAt_exp_smul_const' (-w) u)
    convert this using 1
    noncomm_ring
  have hconst := is_const_of_deriv_eq_zero (f := fun v => c v * exp (v • (-w)))
    (fun u => (hg u).differentiableAt) (fun u => (hg u).deriv) t 0
  simp only [hc0, zero_smul, exp_zero, mul_one] at hconst
  have hinv : exp (t • (-w)) * exp (t • w) = 1 := by
    rw [smul_neg, ← neg_smul, e_neg_mul]
  calc c t = c t * (exp (t • (-w)) * exp (t • w)) := by rw [hinv, mul_one]
    _ = exp (t • w) := by rw [← mul_assoc, hconst, one_mul]

theorem forward (x y : A) (b : ℝ → A) (hb0 : b 0 = 1) (hbd : HasDerivAt b y 0)
    (hlaw : ∀ s t, b (s + t) = b s * exp (s • x) * b t * exp ((-s) • x)) :
    b 1 = exp (x + y) * exp (-x) := by
  set c : ℝ → A := fun t => b t * exp (t • x) with hc
  have hc0 : c 0 = 1 := by simp [hc, hb0]
  have hadd : ∀ s t, c (s + t) = c s * c t := by
    intro s t
    simp only [hc]
    rw [hlaw, ← e_mul x s t]
    have : exp ((-s) • x) * (exp (s • x) * exp (t • x)) = exp (t • x) := by
      rw [← mul_assoc, e_neg_mul, one_mul]
    calc b s * exp (s • x) * b t * exp ((-s) • x) * (exp (s • x) * exp (t • x))
        = b s * exp (s • x) * b t * (exp ((-s) • x) * (exp (s • x) * exp (t • x))) := by
          noncomm_ring
      _ = b s * exp (s • x) * (b t * exp (t • x)) := by rw [this, mul_assoc]
  have hd : HasDerivAt c (y + x) 0 := by
    have := hbd.fun_mul (hasDerivAt_exp_smul_const' x (0 : ℝ))
    convert this using 1
    simp [hb0]
  have h1 := one_param c (y + x) hc0 hadd hd 1
  have : b 1 = c 1 * exp ((-1 : ℝ) • x) := by
    simp only [hc]; rw [mul_assoc, e_mul_neg, mul_one]
  rw [this, h1, one_smul, neg_one_smul, add_comm]

theorem backward_deriv (x y : A) :
    HasDerivAt (fun t : ℝ => exp (t • (x + y)) * exp ((-t) • x)) y 0 := by
  have h1 := hasDerivAt_exp_smul_const' (x + y) (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => exp ((-t) • x)) (-(x * exp ((-0 : ℝ) • x))) 0 := by
    have h := (hasDerivAt_exp_smul_const' x (-0 : ℝ)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using h
  have := h1.fun_mul h2
  convert this using 1
  simp

theorem backward_law (x y : A) (s t : ℝ) :
    exp ((s + t) • (x + y)) * exp ((-(s + t)) • x) =
      exp (s • (x + y)) * exp ((-s) • x) * (exp (s • x)) *
        (exp (t • (x + y)) * exp ((-t) • x)) * exp ((-s) • x) := by
  have e1 : exp ((-s) • x) * exp (s • x) = 1 := e_neg_mul x s
  have e2 : exp ((-t) • x) * exp ((-s) • x) = exp ((-(s + t)) • x) := by
    rw [e_mul]; congr 2; ring
  rw [← e_mul (x + y) s t, ← e2]
  calc exp (s • (x + y)) * exp (t • (x + y)) * (exp ((-t) • x) * exp ((-s) • x))
      = exp (s • (x + y)) * (exp ((-s) • x) * exp (s • x)) * exp (t • (x + y)) *
          (exp ((-t) • x) * exp ((-s) • x)) := by rw [e1, mul_one]
    _ = _ := by noncomm_ring

end General

/-- the entry `(i, j)` as a continuous real-linear map. -/
noncomputable def ent (i j : Fin 2) : OMA.S_mo_450692.M →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      OMA.S_mo_450692.M →ₗ[ℝ] ℂ)

theorem det_exp (z : OMA.S_mo_450692.M) (hz : z.trace = 0) (t : ℝ) :
    (exp (t • z)).det = 1 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ => (exp (v • z)).det) 0 u := by
    intro u
    have h := hasDerivAt_exp_smul_const' z u
    have hent : ∀ i j : Fin 2, HasDerivAt (fun v : ℝ => (exp (v • z)) i j)
        ((z * exp (u • z)) i j) u := fun i j => (ent i j).hasFDerivAt.comp_hasDerivAt u h
    have key := ((hent 0 0).fun_mul (hent 1 1)).fun_sub ((hent 0 1).fun_mul (hent 1 0))
    have htr : z 0 0 + z 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hz
    have hfun : (fun v : ℝ => (exp (v • z)).det) =
        fun v => exp (v • z) 0 0 * exp (v • z) 1 1 - exp (v • z) 0 1 * exp (v • z) 1 0 := by
      funext v; exact Matrix.det_fin_two _
    rw [hfun]
    refine key.congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (exp (u • z) 0 0 * exp (u • z) 1 1 -
      exp (u • z) 0 1 * exp (u • z) 1 0) * htr
  have hconst := is_const_of_deriv_eq_zero (f := fun v : ℝ => (exp (v • z)).det)
    (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  rw [hconst, zero_smul, exp_zero, Matrix.det_one]

end OMA.P_mo_450692

open OMA.P_mo_450692 in
theorem OMA.solution : type_of% @OMA.S_mo_450692.main := by
  intro x y hx hy
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb0, -, hbd, hlaw, rfl⟩
    exact forward x y b hb0 hbd (fun s t => hlaw s t)
  · rintro rfl
    refine ⟨fun t => exp (t • (x + y)) * exp ((-t) • x), ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro t
      have hxy : (x + y).trace = 0 := by rw [Matrix.trace_add, hx, hy, add_zero]
      have hn : (-x).trace = 0 := by rw [Matrix.trace_neg, hx, neg_zero]
      have hE : exp ((-t) • x) = exp (t • (-x)) := by rw [neg_smul, smul_neg]
      show (exp (t • (x + y)) * exp ((-t) • x)).det = 1
      rw [Matrix.det_mul, det_exp _ hxy, hE, det_exp _ hn, one_mul]
    · exact backward_deriv x y
    · intro s t
      exact backward_law x y s t
    · show exp ((1 : ℝ) • (x + y)) * exp ((-1 : ℝ) • x) = _
      rw [one_smul, neg_one_smul]
