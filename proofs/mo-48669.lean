import OMAStatements.S_mo_48669

open OMA.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hdiv : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      refine ⟨k, ?_⟩
      rw [hk]
      push_cast
      ring
    have hd : ((p : ℤ) - 1) ∣ f.eval (p : ℤ) - f.eval 1 :=
      Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have hev : (2 : ℤ) ∣ f.eval (p : ℤ) := by
      have hsum := dvd_add (hdiv.trans hd) he
      simpa only [sub_add_cancel] using hsum
    rw [h] at hev
    have hqeven : 2 ∣ q := by
      exact_mod_cast hev
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hqeven).symm
