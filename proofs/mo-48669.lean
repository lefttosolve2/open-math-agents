import OMAStatements.S_mo_48669

private lemma two_dvd_eval_sub (f : Polynomial ℤ) {a b : ℤ} (h : (2:ℤ) ∣ a - b) :
    (2:ℤ) ∣ f.eval a - f.eval b :=
  dvd_trans h (Polynomial.sub_dvd_eval_sub a b f)

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hp_odd : Odd p := by
      rcases hp.eq_two_or_odd with h2 | ho
      · exact False.elim (hp2 h2)
      · exact Nat.odd_iff.mpr ho
    rcases hp_odd with ⟨k, hk⟩
    have hpdvd : (2:ℤ) ∣ (p:ℤ) - 1 := by
      rw [hk]
      refine ⟨(k:ℤ), ?_⟩
      push_cast
      ring
    have hsub : (2:ℤ) ∣ f.eval (p:ℤ) - f.eval 1 := two_dvd_eval_sub f hpdvd
    have hfp : (2:ℤ) ∣ f.eval (p:ℤ) := by
      have h1 : f.eval (p:ℤ) - f.eval 1 + f.eval 1 = f.eval (p:ℤ) := by ring
      rw [← h1]
      exact dvd_add hsub he
    have hq_dvd : (2:ℤ) ∣ (q:ℤ) := by
      rw [← h]
      exact hfp
    have hq_even : 2 ∣ q := by exact_mod_cast hq_dvd
    rcases hq.eq_two_or_odd with h2' | ho
    · exact h2'
    · have h0 : q % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hq_even
      rw [ho] at h0
      omega
