import OMAReductions.R_oeis_a154727_R1

theorem OMA.solution : OMA.R_oeis_a154727_R1.H1 := fun n h k =>
  have ⟨p, _, l, e, c⟩ := (by decide +kernel : ∀ n ≤ 1000, 4 ≤ n → ∃ p < 74, p < n ∧ p.Prime ∧ (2 * n - p).Coprime n.factorial) n k h
  ⟨p, _, e, Nat.prime_def_le_sqrt.2 ⟨by omega, fun m a b d => absurd (Nat.eq_one_of_dvd_coprimes c d (Nat.dvd_factorial (by omega) (by have := Nat.le_sqrt.1 b; have := Nat.mul_le_mul_right m a; omega))) (by omega)⟩, l, by omega, by omega⟩
