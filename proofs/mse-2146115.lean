import OMAStatements.S_mse_2146115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2146115.main := by
  intro n hn
  have h4 : (∑ i ∈ Finset.range n, 10 ^ i) % 4 = 3 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Finset.sum_range_succ]
      have hd : 4 ∣ 10 ^ m := (show 4 ∣ 10 ^ 2 by norm_num).trans (pow_dvd_pow 10 hm)
      omega
  rintro ⟨b, c, h⟩
  rw [← h] at h4
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases hb with hb | hb | hb | hb <;> rcases hc with hc | hc | hc | hc <;>
    simp [pow_two, Nat.add_mod, Nat.mul_mod, hb, hc] at h4
