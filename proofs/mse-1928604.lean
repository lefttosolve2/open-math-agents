import OMAStatements.S_mse_1928604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1928604.main := by
  intro a h0 hs
  have hb : ∀ n, a n ≤ 4 := by
    intro n
    induction n with
    | zero =>
      rw [h0, Real.sqrt_le_left (by norm_num)]
      norm_num
    | succ n ih =>
      have h2 : Real.sqrt (a n) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith
      rw [hs, Real.sqrt_le_left (by norm_num)]
      linarith
  have hm : ∀ n, a n ≤ a (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hs, h0]
      apply Real.sqrt_le_sqrt
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
        rwa [Real.sqrt_one] at this
      have h2 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) := by
        have := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_one] at this
      linarith
    | succ n ih =>
      calc a (n + 1) = Real.sqrt (1 + Real.sqrt (a n)) := hs n
        _ ≤ Real.sqrt (1 + Real.sqrt (a (n + 1))) :=
          Real.sqrt_le_sqrt (by linarith [Real.sqrt_le_sqrt ih])
        _ = a (n + 1 + 1) := (hs (n + 1)).symm
  have hmono : Monotone a := monotone_nat_of_le_succ hm
  exact ⟨_, tendsto_atTop_ciSup hmono ⟨4, by rintro _ ⟨n, rfl⟩; exact hb n⟩⟩
