import OMAStatements.S_mse_2226280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2226280.main := by
  intro u h0 hs
  have key : ∀ n : ℕ, 0 < u n ∧ 2 < u n ^ 2 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ m ih =>
      obtain ⟨hv, hv2⟩ := ih
      have hinv : 0 < 1 / u m := one_div_pos.mpr hv
      have hv1 : u m * (1 / u m) = 1 := mul_one_div_cancel hv.ne.symm
      have hlt : 1 / u m < u m / 2 := by
        rw [div_lt_iff₀ hv]
        nlinarith
      have hw : 0 < u m / 2 - 1 / u m := by linarith
      rw [hs m]
      constructor
      · linarith [half_pos hv]
      · nlinarith [mul_pos hw hw, hv1]
  apply strictAnti_nat_of_succ_lt
  intro n
  obtain ⟨hv, hv2⟩ := key n
  have hlt : 1 / u n < u n / 2 := by
    rw [div_lt_iff₀ hv]
    nlinarith
  rw [hs n]
  linarith
