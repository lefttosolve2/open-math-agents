import OMAStatements.S_mo_339106
import Mathlib

open MeasureTheory OMA.S_mo_339106

private theorem majorant (t : ℝ) :
    t ≤ 3*Real.exp t - (3/2)*(Real.exp t)^2 + (1/3)*(Real.exp t)^3 - 11/6 := by
  let f (s : ℝ) := 3*Real.exp s - (3/2)*(Real.exp s)^2 + (1/3)*(Real.exp s)^3 - 11/6 - s
  have df (s : ℝ) : deriv f s = (Real.exp s - 1)^3 := by
    dsimp [f]
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow]
    ring
  have hzero : f 0 = 0 := by norm_num [f]
  have h : f 0 ≤ f t := by
    rcases le_total 0 t with ht|ht
    · apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (f := f) (by dsimp [f]; fun_prop)
        (by dsimp [f]; fun_prop) _ (show (0:ℝ) ≤ 0 from le_rfl) ht ht
      intro s hs; rw [df]; apply pow_nonneg
      exact sub_nonneg.mpr (Real.one_le_exp (show s ∈ Set.Ici (0:ℝ) from interior_subset hs))
    · apply antitoneOn_of_deriv_nonpos (convex_Iic 0) (f := f) (by dsimp [f]; fun_prop)
        (by dsimp [f]; fun_prop) _ ht (show (0:ℝ) ≤ 0 from le_rfl) ht
      intro s hs; rw [df]; have hle : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr (show s ∈ Set.Iic (0:ℝ) from interior_subset hs)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Real.exp s-1)) (sub_nonpos.mpr hle)]
  rw [hzero] at h; exact sub_nonneg.mp h

theorem OMA.solution : type_of% @OMA.S_mo_339106.main := by
  intro Ω _ μ _ X α hα _ hi hm k hk b
  let e (j : ℕ) (ω : Ω) := Real.exp (j * α * X ω)
  let c := Real.exp (-b)
  have he (j : ℕ) : Integrable (e j) μ := hm j
  have h2 (ω) : e (2*k) ω = e k ω ^ 2 := by
    dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 (ω) : e (3*k) ω = e k ω ^ 3 := by
    dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have pt (ω) : (k*α) * X ω ≤ (b-11/6) + (3*c)*e k ω -
      ((3/2)*c^2)*e (2*k) ω + ((1/3)*c^3)*e (3*k) ω := by
    have h := majorant ((k*α)*X ω - b)
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at h
    rw [h2,h3]; dsimp [e,c]; linarith only [h] <;> ring_nf at *
  have hb := integrable_const (μ := μ) (b-11/6)
  have h1 := (he k).const_mul (3*c)
  have hs := (he (2*k)).const_mul ((3/2)*c^2)
  have ht := (he (3*k)).const_mul ((1/3)*c^3)
  have bound := integral_mono (hi.const_mul (k*α)) (((hb.add h1).sub hs).add ht) pt
  rw [integral_add' ((hb.add h1).sub hs) ht, integral_sub' (hb.add h1) hs, integral_add' hb h1] at bound
  simp only [integral_const_mul, integral_const] at bound
  apply (le_div_iff₀ (mul_pos (by exact_mod_cast hk) hα)).mpr
  simpa [sample,e,c,mul_comm (∫ ω, X ω ∂μ)] using bound
