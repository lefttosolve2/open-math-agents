import OMAStatements.S_mo_289993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  have hx : (0 : ℝ) < ε / 2 := by positivity
  have hx0 : ε / 2 ≠ 0 := ne_of_gt hx
  have hd : ∀ a t : ℝ, HasDerivAt (fun z : ℝ => z ^ 2 - a * z ^ 3) (2 * t - 3 * a * t ^ 2) t := by
    intro a t
    have h := (hasDerivAt_pow 2 t).sub ((hasDerivAt_pow 3 t).const_mul a)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    norm_num
    ring
  have hd2 : ∀ a t : ℝ, HasDerivAt (fun z : ℝ => 2 * z - 3 * a * z ^ 2) (2 - 3 * a * (2 * t)) t := by
    intro a t
    have h := ((hasDerivAt_id' t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul (3 * a))
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    norm_num
  refine ⟨2 / (3 * (ε / 2)), ε / 2, hx, by linarith, ?_, ?_, ?_⟩
  · exact (hd _ 0).congr_deriv (by ring)
  · refine (hd _ (ε / 2)).congr_deriv ?_
    field_simp
    ring
  · exact (hd2 _ 0).congr_deriv (by ring)
