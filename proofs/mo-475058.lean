import OMAStatements.S_mo_475058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475058.main := by
  intro N
  obtain ⟨p, hp, hNp, h1⟩ := Nat.exists_prime_gt_modEq_one N (by norm_num : (4 : ℕ) ≠ 0)
  haveI := Fact.mk hp
  have h4 : p % 4 ≠ 3 := by
    have h1' : p % 4 = 1 % 4 := h1
    omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h4
  refine ⟨p, a, b, hNp, hp, ?_, ?_, hab⟩
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · exfalso
      subst ha
      have hb : b ^ 2 = p := by simpa using hab
      rw [← hb] at hp
      exact Nat.Prime.not_prime_pow' (by norm_num) hp
    · exact ha
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · exfalso
      subst hb
      have ha : a ^ 2 = p := by simpa using hab
      rw [← ha] at hp
      exact Nat.Prime.not_prime_pow' (by norm_num) hp
    · exact hb
