import OMAStatements.S_mse_3214548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3214548.main := by
  intro c hc h5
  have hd : ∀ d, d ∣ c → d = 1 ∨ d = c := hc.eq_one_or_self_of_dvd
  have h2 : c % 2 ≠ 0 := fun h => by have := hd 2 (Nat.dvd_of_mod_eq_zero h); omega
  have h3 : c % 3 ≠ 0 := fun h => by have := hd 3 (Nat.dvd_of_mod_eq_zero h); omega
  have h5' : c % 5 ≠ 0 := fun h => by have := hd 5 (Nat.dvd_of_mod_eq_zero h); omega
  have hsq : c ^ 2 % 120 = 1 ∨ c ^ 2 % 120 = 49 := by
    rw [Nat.pow_mod]
    have : c % 120 < 120 := Nat.mod_lt _ (by norm_num)
    interval_cases h : c % 120 <;> first | omega | norm_num
  have hbig : 36 ≤ c ^ 2 := by nlinarith
  generalize c ^ 2 = N at hsq hbig ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
