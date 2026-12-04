import OMAStatements.S_mo_76592

namespace OMA.P_mo_76592
open OMA.S_mo_76592

theorem solution : ∀ (α : Type) [DecidableEq α] (S : Finset α) (θ : α → ℝ),
    (S.card : ℝ) - ∑ i ∈ S, |θ i| ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖ := by
  intro α _ S θ
  have hcos : ∀ u : ℝ, 1 - |u| ≤ Real.cos u := by
    intro u
    have h1 : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul' (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at this
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have hsin1 : |Real.sin (u / 2)| ≤ 1 := Real.abs_sin_le_one (u / 2)
    have hsin2 : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (u / 2) ^ 2 ≤ |u| / 2 := by
      rw [← sq_abs]
      have h3 : |Real.sin (u / 2)| * |Real.sin (u / 2)| ≤ 1 * |u / 2| :=
        mul_le_mul hsin1 hsin2 (abs_nonneg _) (by norm_num)
      have h4 : |u / 2| = |u| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  have hre : (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re = ∑ i ∈ S, Real.cos (θ i) := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
  calc (S.card : ℝ) - ∑ i ∈ S, |θ i|
      = ∑ i ∈ S, (1 - |θ i|) := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ S, Real.cos (θ i) := Finset.sum_le_sum (fun i _ => hcos (θ i))
    _ = (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re := hre.symm
    _ ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖ := Complex.re_le_norm _

end OMA.P_mo_76592

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := OMA.P_mo_76592.solution
