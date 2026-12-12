import OMAStatements.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  rcases hp.eq_two_or_odd' with e | ⟨k, e⟩
  · exact Or.inl e
  have d : (2 : ℤ) ∣ (p : ℤ) - 1 := ⟨k, by omega⟩
  have s := d.trans (Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f)
  rw [h] at s
  have t : 2 ∣ q := by
    exact_mod_cast (show (2 : ℤ) ∣ (q : ℤ) by omega)
  exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp t).symm
