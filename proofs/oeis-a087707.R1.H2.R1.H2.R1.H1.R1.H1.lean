import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a087707 OMA.R_oeis_a087707_R1_H2_R1

/-- Use the nine-step translation formula with a quotient divisible by
three. Hence a certificate at the representative suffices for step ten. -/
private theorem ten (s : Finset ℕ)
    (hs : ∀ r ∈ s, 3 ∣ (fun k : ℕ => (5*k+2)/3)^[9] r)
    (n : ℕ) (hn : 1 ≤ n) (h : n % 59049 ∈ s) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  have he : n = 19683 * (3 * (n / 59049)) + n % 59049 := by omega
  have ht := iter_periodic (3 * (n / 59049)) (n % 59049) 9 le_rfl
  rw [← he] at ht
  have hd : 3 ∣ (fun k : ℕ => (5*k+2)/3)^[9] n := by
    rw [ht]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (hs _ h)
  obtain ⟨t,ht'⟩ := hd
  have hlo := iter_ge n 9
  rw [ht'] at hlo
  have hx : f^[9+1] (n : ℚ) = ((5*t : ℕ):ℚ) := by
    rw [iter_f, ht']
    push_cast
    ring
  refine ⟨9+1, ?_⟩
  rw [hx, Rat.den_natCast]
  exact ⟨rfl, by exact_mod_cast (show n < 5*t by omega)⟩

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn _ _ _ h
  refine ten _ ?_ n hn h
  decide +kernel
