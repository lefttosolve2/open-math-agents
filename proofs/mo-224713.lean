import OMAStatements.S_mo_224713
open OMA.S_mo_224713
namespace OMAAux_S_mo_224713

theorem main_aux : ∀ a : ℝ, 0 < a → ∀ s : ℂ, 0 < s.re →
    Summable (fun n : ℕ => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) ∧
    ‖(∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) - 1‖ ≤
      Real.exp (-a) / (1 - Real.exp (-a)) ∧
    (Real.log 2 < a → (∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)) ≠ 0)  := by
  intro a ha s hs
  set r : ℝ := Real.exp (-a) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    linarith
  set F : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s) with hF
  have bnd : ∀ n : ℕ, ‖F n‖ ≤ r ^ n := by
    intro n
    have e : Real.exp (-a * n) = r ^ n := by
      rw [hr, ← Real.exp_nat_mul, mul_comm]
    have c : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
    simp only [hF]
    rw [norm_mul, Complex.norm_real, e, Real.norm_of_nonneg (pow_nonneg r0.le _), c,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    refine mul_le_of_le_one_right (pow_nonneg r0.le _) ?_
    refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
    · exact_mod_cast Nat.succ_pos n
    · rw [Complex.neg_re]
      linarith
  have geo : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one r0.le r1
  have sF : Summable F := Summable.of_norm_bounded geo bnd
  have F0 : F 0 = 1 := by simp [hF]
  have tail : ‖∑' n, F n - 1‖ ≤ r / (1 - r) := by
    rw [sF.tsum_eq_zero_add, F0, add_sub_cancel_left]
    have g : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
      have := (hasSum_geometric_of_lt_one r0.le r1).mul_left r
      rw [div_eq_mul_inv]
      refine this.congr_fun fun n => ?_
      rw [pow_succ, mul_comm]
    exact tsum_of_norm_bounded g fun n => bnd (n + 1)
  refine ⟨sF, tail, fun h2 h0 => ?_⟩
  rw [h0, zero_sub, norm_neg, norm_one] at tail
  have half : r < 1 / 2 := by
    have : r < Real.exp (-Real.log 2) := by
      rw [hr, Real.exp_lt_exp]
      linarith
    rwa [Real.exp_neg, Real.exp_log two_pos, inv_eq_one_div] at this
  rw [le_div_iff₀ (by linarith)] at tail
  linarith
end OMAAux_S_mo_224713

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by exact @OMAAux_S_mo_224713.main_aux
