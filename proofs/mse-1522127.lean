import OMAStatements.S_mse_1522127
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1522127.main := by
  intro a h0 hs
  have hb : ∀ n, a n < 3 := by
    intro n
    induction n with
    | zero =>
      rw [h0, Real.sqrt_lt' (by norm_num)]
      norm_num
    | succ n ih =>
      rw [hs, Real.sqrt_lt' (by norm_num)]
      nlinarith [ih]
  have hm : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero =>
      rw [hs, h0]
      exact Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg 5])
    | succ n ih =>
      rw [hs (n + 1), hs n]
      exact Real.sqrt_le_sqrt (by linarith [ih, hs n])
  exact ⟨⨆ n, a n, tendsto_atTop_ciSup hm ⟨3, by
    rintro _ ⟨n, rfl⟩
    exact (hb n).le⟩⟩
