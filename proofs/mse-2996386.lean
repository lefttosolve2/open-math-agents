import OMAStatements.S_mse_2996386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2996386.main := by
  intro G _ _ hodd f
  refine MonoidHom.ext fun g => Units.ext ?_
  rw [MonoidHom.one_apply, Units.val_one]
  have h1 : (f g) ^ Fintype.card G = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : ((f g : ℝˣ) : ℝ) ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have hn : Fintype.card G ≠ 0 := hodd.pos.ne'
  have habs : |((f g : ℝˣ) : ℝ)| = 1 := by
    have h3 : |((f g : ℝˣ) : ℝ)| ^ Fintype.card G = 1 := by rw [← abs_pow, h2, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn).mp h3
  obtain h | h := (abs_eq zero_le_one).mp habs
  · exact h
  · rw [h, hodd.neg_one_pow] at h2
    norm_num at h2
