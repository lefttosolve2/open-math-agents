import OMAStatements.S_arxiv_2507_22381

namespace OMA.P_arxiv_2507_22381

open OMA.S_arxiv_2507_22381
open scoped Interval

theorem solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set a : ℝ := Real.sqrt (2 * (n : ℝ) / ω)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 2 * (n : ℝ) / ω := Real.sq_sqrt (by positivity)
  have hrew : ∀ z : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2) =
      ω * Real.sqrt (a ^ 2 - z ^ 2) := by
    intro z
    have heq : 2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2 = ω ^ 2 * (a ^ 2 - z ^ 2) := by
      rw [ha2]; field_simp [hω.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  -- Change of variable z = a * u on (-1)..1:
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun z : ℝ => Real.sqrt (a ^ 2 - z ^ 2)) (a := -1) (b := 1) (c := a)
  simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
  have hsub : (∫ z in (-a)..a, Real.sqrt (a ^ 2 - z ^ 2)) =
      a ^ 2 * ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
    have h1 : (∫ u in (-1 : ℝ)..1, Real.sqrt (a ^ 2 - (a * u) ^ 2)) =
        a * ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have heq : a ^ 2 - (a * u) ^ 2 = a ^ 2 * (1 - u ^ 2) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le]
    have h2 : (∫ z in (-a)..a, Real.sqrt (a ^ 2 - z ^ 2)) =
        a * ∫ u in (-1 : ℝ)..1, Real.sqrt (a ^ 2 - (a * u) ^ 2) := by
      have := congrArg (fun x => a * x) (hcomp ha_pos.ne')
      rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul] at this
      exact this.symm
    rw [h2, h1, ← mul_assoc, sq]
  rw [hsub, integral_sqrt_one_sub_sq, ha2]
  field_simp [hω.ne']

end OMA.P_arxiv_2507_22381

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main :=
  OMA.P_arxiv_2507_22381.solution
