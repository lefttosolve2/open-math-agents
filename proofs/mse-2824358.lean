import OMAStatements.S_mse_2824358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2824358.main := by
  intro x hx
  have gen : ∀ p : ℕ, Nat.Prime p → p ∣ 1729 → (p - 1) ∣ 1728 → x ^ 1728 ≡ 1 [MOD p] := by
    intro p hp hd hdiv
    have hc : Nat.Coprime x p := Nat.Coprime.coprime_dvd_right hd hx
    have e := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at e
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, pow_mul]
    simpa using e.pow m
  have h7 := gen 7 (by norm_num) (by norm_num) (by norm_num)
  have h13 := gen 13 (by norm_num) (by norm_num) (by norm_num)
  have h19 := gen 19 (by norm_num) (by norm_num) (by norm_num)
  have h91 := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 7 13)).mp ⟨h7, h13⟩
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (7 * 13) 19)).mp ⟨h91, h19⟩
  simpa using h
