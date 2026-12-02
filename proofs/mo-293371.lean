import OMAStatements.S_mo_293371
import Mathlib

open Filter Topology OMA.S_mo_293371

namespace OMA_mo_293371_Proof

/-- `√2 ≤ 2`. -/
private theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- The interval `[√2, ∞)` is mapped into itself by `f`. -/
private theorem f_ge (y : ℝ) (hy : Real.sqrt 2 ≤ y) : Real.sqrt 2 ≤ f y := by
  unfold f
  split_ifs with h
  · exact Real.sqrt_le_sqrt h
  · push_neg at h
    have h2 : 0 < 2 - y := by linarith
    rw [le_div_iff₀ h2]
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have h22 := sqrt_two_le_two
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (by linarith : (0 : ℝ) ≤ 1 + Real.sqrt 2)]

/-- The first term of the orbit is at least `2` (it is `2 + √5`). -/
private theorem x_one : 2 ≤ x 1 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5lo : 2 ≤ Real.sqrt 5 := by nlinarith
  have h5hi : Real.sqrt 5 < 3 := by nlinarith
  show 2 ≤ f ((1 + Real.sqrt 5) / 2)
  unfold f
  rw [if_neg (by linarith)]
  have h2 : 0 < 2 - (1 + Real.sqrt 5) / 2 := by linarith
  rw [le_div_iff₀ h2]
  linarith

private theorem x_ge : ∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_trans sqrt_two_le_two x_one
  | succ n _ ih =>
    show Real.sqrt 2 ≤ f^[n + 1] ((1 + Real.sqrt 5) / 2)
    rw [Function.iterate_succ_apply']
    exact f_ge _ ih

end OMA_mo_293371_Proof

open OMA_mo_293371_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨x_ge, ?_, ?_⟩
  · have := x_ge 11 (by norm_num)
    linarith
  · intro h
    have h1 : ∀ᶠ n in atTop, x n < Real.sqrt 2 := (tendsto_order.1 h).2 _ hpos
    have h2 : ∀ᶠ n in atTop, 1 ≤ n := eventually_ge_atTop 1
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    have := x_ge n hn2
    linarith
