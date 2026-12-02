import OMAStatements.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hdvd1 : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hdvd2 : (p : ℤ) - 1 ∣ f.eval (p : ℤ) - f.eval 1 :=
      Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have hdvd3 : (2 : ℤ) ∣ f.eval (p : ℤ) - f.eval 1 := dvd_trans hdvd1 hdvd2
    have hdvd4 : (2 : ℤ) ∣ (q : ℤ) := by
      have := dvd_add hdvd3 he
      simpa [h] using this
    have h2q : 2 ∣ q := Int.ofNat_dvd.mp hdvd4
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
