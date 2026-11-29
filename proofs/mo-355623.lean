import OMAStatements.S_mo_355623
import Mathlib

/-!
# mo-355623: normalized ratio of two 2x2 determinants equals 1

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/355623 (MO 355623)

Proof. With `ω = f p / 2 + i √p / 2`, direct expansion gives
`detNum = f^3 (ω - conj ω) = (f^3 √p) i` and `detDen = f (ω - conj ω) = (f √p) i`.
So the norm ratio is `|f|^3 √p / (|f| √p) = f^2`, and `(1 / f^2) * f^2 = 1`.
-/

namespace OMA.P355623

open OMA.S_mo_355623 in
lemma num_eq (f p k : ℝ) :
    detNum f p k = ((f ^ 3 * Real.sqrt p : ℝ) : ℂ) * Complex.I := by
  unfold detNum omega
  rw [Matrix.det_fin_two]
  apply Complex.ext <;> simp [pow_succ] <;> ring

open OMA.S_mo_355623 in
lemma den_eq (f p : ℝ) :
    detDen f p = ((f * Real.sqrt p : ℝ) : ℂ) * Complex.I := by
  unfold detDen omega
  rw [Matrix.det_fin_two]
  apply Complex.ext <;> simp <;> ring

lemma key (f p k : ℝ) (hp : 0 < p) (hf : f ≠ 0) :
    (1 / f ^ 2) * (‖OMA.S_mo_355623.detNum f p k‖ / ‖OMA.S_mo_355623.detDen f p‖) = 1 := by
  rw [num_eq, den_eq, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, mul_one, mul_one,
    abs_of_pos (Real.sqrt_pos.mpr hp)]
  have hs : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have ha : |f| ≠ 0 := abs_ne_zero.mpr hf
  have h3 : |f| ^ 3 = |f| * f ^ 2 := by rw [← sq_abs f]; ring
  rw [h3]
  field_simp

end OMA.P355623

theorem OMA.solution : type_of% @OMA.S_mo_355623.main :=
  fun f p k hp hf => OMA.P355623.key f p k hp hf
