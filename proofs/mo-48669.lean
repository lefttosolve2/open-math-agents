import OMAStatements.S_mo_48669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact Or.inl rfl
  · right
    have h1 : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    have h2 : (2 : ℤ) ∣ f.eval (p : ℤ) - f.eval 1 :=
      dvd_trans h1 (Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f)
    have h3 : (2 : ℤ) ∣ f.eval (p : ℤ) := by
      have := dvd_add h2 he
      simpa using this
    rw [h] at h3
    have h4 : 2 ∣ q := by exact_mod_cast h3
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h4).symm
