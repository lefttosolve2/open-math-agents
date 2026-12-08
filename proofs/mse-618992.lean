import OMAStatements.S_mse_618992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_618992.main := by
  have e1 : Finset.Icc 1 1000 = Finset.Ico 1 1001 := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e1, ← Finset.sum_Ico_consecutive _ (by norm_num : 1 ≤ 4) (by norm_num : 4 ≤ 1001)]
  have hs : ∑ k ∈ Finset.Ico 1 4, Nat.factorial k = 9 := by decide
  have hd : 12 ∣ ∑ k ∈ Finset.Ico 4 1001, Nat.factorial k := by
    apply Finset.dvd_sum
    intro k hk
    have h4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
    exact (show 12 ∣ Nat.factorial 4 by decide).trans (Nat.factorial_dvd_factorial h4)
  obtain ⟨c, hc⟩ := hd
  rw [hs, hc]
  omega
