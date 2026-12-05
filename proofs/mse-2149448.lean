import OMAStatements.S_mse_2149448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2149448.main := by
  intro n hn
  have h : ∀ k ∈ Finset.Icc 1 n, 1 / Real.sqrt n ≤ 1 / Real.sqrt k := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    apply one_div_le_one_div_of_le
    · exact Real.sqrt_pos.mpr (by linarith)
    · exact Real.sqrt_le_sqrt (by exact_mod_cast hk2)
  have hsum := Finset.card_nsmul_le_sum (Finset.Icc 1 n) (fun k : ℕ => 1 / Real.sqrt k) (1 / Real.sqrt n) h
  rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at hsum
  have e : (n : ℝ) * (1 / Real.sqrt n) = Real.sqrt n := by rw [mul_one_div, Real.div_sqrt]
  calc Real.sqrt n = (n : ℝ) * (1 / Real.sqrt n) := e.symm
    _ ≤ _ := hsum
