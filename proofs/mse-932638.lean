import OMAStatements.S_mse_932638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_932638.main := by
  intro X h0 hs
  have hb : ∀ n, 0 ≤ X n ∧ X n ≤ 6 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih =>
      rw [hs]
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [ih.2]
  have hm : Monotone X := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hs, Real.le_sqrt (hb n).1 (by nlinarith [(hb n).1])]
    nlinarith [(hb n).1, (hb n).2]
  exact ⟨_, tendsto_atTop_ciSup hm ⟨6, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩⟩
