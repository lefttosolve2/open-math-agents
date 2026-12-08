import OMAStatements.S_mse_1303859
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1303859.main := by
  intro a b k hb hk h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have e : 10 ^ (j + 4) * a = 10000 * (10 ^ j * a) := by ring
  rw [e] at h
  generalize 10 ^ j * a = X at h
  have hq := Nat.div_add_mod (10000 * X) b
  have hr := Nat.mod_lt (10000 * X) hb
  generalize 10000 * X / b = q at h hq
  generalize 10000 * X % b = r at hq hr
  have hq2 := Nat.div_add_mod q 10000
  rw [h] at hq2
  generalize q / 10000 = t at hq2
  have hbq : b * q = 10000 * (b * t) + 7143 * b := by rw [← hq2]; ring
  generalize b * q = P at hq hbq
  generalize b * t = T at hbq
  have hA : 10000 * X = 10000 * T + 7143 * b + r := by omega
  obtain ⟨C, hC⟩ : ∃ C, X = T + C := ⟨X - T, by omega⟩
  have hB : 10000 * C = 7143 * b + r := by omega
  have h7 : 70000 * C = 50001 * b + 7 * r := by omega
  have h1 : 5 * b < 7 * C := by omega
  have h2 : 50000 * b + 10000 ≤ 70000 * C := by omega
  omega
