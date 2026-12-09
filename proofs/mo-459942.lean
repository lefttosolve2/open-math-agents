import OMAStatements.S_mo_459942
import Mathlib

/-!
After the hyperbolic substitution, the differential inequality says that
cosh times the transformed function is concave. Its positive midpoint bound
contradicts the assumed decay.
-/

open Real Set in
theorem OMA.solution : type_of% @OMA.S_mo_459942.main := by
  rintro ⟨u, hcd, hL, C, hC, hbound⟩
  have du := hcd.differentiable (by norm_num)
  have hcd' : ContDiff ℝ 1 (deriv u) := hcd.deriv'
  have ddu := hcd'.differentiable one_ne_zero
  let f (t : ℝ) := cosh t * u (sinh t)
  let g (t : ℝ) := sinh t * u (sinh t) + cosh t * (deriv u (sinh t) * cosh t)
  have hu (t : ℝ) := (du (sinh t)).hasDerivAt.comp t (hasDerivAt_sinh t)
  have hu' (t : ℝ) := (ddu (sinh t)).hasDerivAt.comp t (hasDerivAt_sinh t)
  have df (t : ℝ) : HasDerivAt f (g t) t := (hasDerivAt_cosh t).mul (hu t)
  have dg (t : ℝ) := ((hasDerivAt_sinh t).mul (hu t)).add
    ((hasDerivAt_cosh t).mul ((hu' t).mul (hasDerivAt_cosh t)))
  have he : deriv f = g := funext fun t => (df t).deriv
  have hconc : ConcaveOn ℝ univ f := by
    apply concaveOn_univ_of_deriv2_nonpos (fun t => (df t).differentiableAt)
    · rw [he]
      exact fun t => (dg t).differentiableAt
    · intro t
      change deriv (deriv f) t ≤ 0
      rw [he]
      calc
        deriv g t = _ := (dg t).deriv
        _ = cosh t * ((1 + sinh t ^ 2) * deriv (deriv u) (sinh t) +
            3 * sinh t * deriv u (sinh t) + u (sinh t)) := by
          simp only [Function.comp_apply, Pi.mul_apply]
          linear_combination cosh t * deriv (deriv u) (sinh t) * (cosh_sq' t)
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (cosh_pos t).le (hL _)
  have pos (x : ℝ) : 0 < u x := by
    have hh := lt_of_lt_of_le (by positivity : 0 < 1 / (x^2+1)) (hbound x).2
    exact (mul_pos_iff_of_pos_left hC).mp hh
  have lower (t : ℝ) : u 0 ≤ 2 * f t := by
    have hh := hconc.2 (mem_univ (0 : ℝ)) (mem_univ (2*t))
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    have harg : (1 / 2 : ℝ) • 0 + (1/2 : ℝ) • (2*t) = t := by simp [smul_eq_mul]
    rw [harg] at hh
    have hf0 : f 0 = u 0 := by simp [f]
    rw [hf0] at hh
    have hfpos : 0 < f (2*t) := mul_pos (cosh_pos _) (pos _)
    simp only [smul_eq_mul] at hh
    linarith
  let t := arsinh (2*C / u 0)
  have hlarge : 2*C < cosh t * u 0 := by
    apply (div_lt_iff₀ (pos 0)).mp
    simpa [t] using (sinh_lt_cosh (x := t))
  have hub := (div_le_div_iff₀ hC (by positivity)).mp (hbound (sinh t)).1
  rw [← cosh_sq] at hub
  have hh := mul_le_mul_of_nonneg_right (lower t) (cosh_pos t).le
  dsimp only [f] at hh
  nlinarith
