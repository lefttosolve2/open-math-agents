import OMAStatements.S_mo_48669
import Mathlib

-- f(p) - f(1) is divisible by p - 1. If p is odd then p - 1 is even, so q = f(p) is even
-- (f(1) is even), hence q = 2.

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  rcases hp.eq_two_or_odd' with hp2 | hpo
  · exact Or.inl hp2
  · right
    have h1 : ((p : ℤ) - 1) ∣ f.eval (p : ℤ) - f.eval 1 := Polynomial.sub_dvd_eval_sub _ _ _
    have h2 : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      obtain ⟨k, hk⟩ := hpo
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    have h3 : (2 : ℤ) ∣ (q : ℤ) := by
      have := (h2.trans h1)
      rw [h] at this
      have := dvd_add this he
      simpa using this
    have h4 : 2 ∣ q := by exact_mod_cast h3
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h4).symm
