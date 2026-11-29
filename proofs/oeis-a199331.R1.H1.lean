import OMAReductions.R_oeis_a199331_R1

-- Credit: @manolosake

open OMA.S_oeis_a199331

private theorem semiprime_iff (m : ℕ) :
    IsSemiprime m ↔ m.minFac.Prime ∧ (m / m.minFac).Prime := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hprod : 1 < p * q := by
      have hpq := Nat.mul_le_mul hp.two_le hq.two_le
      omega
    have hmin := Nat.minFac_prime (ne_of_gt hprod)
    rcases hmin.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hd | hd
    · have he := (Nat.prime_dvd_prime_iff_eq hmin hp).mp hd
      exact ⟨hmin, by rw [he, Nat.mul_div_cancel_left _ hp.pos]; exact hq⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hmin hq).mp hd
      exact ⟨hmin, by rw [he, Nat.mul_div_cancel _ hq.pos]; exact hp⟩
  · rintro ⟨hp, hq⟩
    exact ⟨m.minFac, m / m.minFac, hp, hq, Nat.mul_div_cancel' (Nat.minFac_dvd m)⟩

private theorem rep_iff (n : ℕ) :
    (∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n) ↔
      ∃ i : Fin (n + 1), i.val.minFac.Prime ∧ (i.val / i.val.minFac).Prime ∧
        (n - i.val).minFac.Prime ∧ ((n - i.val) / (n - i.val).minFac).Prime := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨⟨a, by omega⟩, (semiprime_iff a).mp ha |>.1, (semiprime_iff a).mp ha |>.2, ?_⟩
    simpa using (semiprime_iff b).mp hb
  · rintro ⟨i, h₁, h₂, h₃, h₄⟩
    exact ⟨i, n - i.val, (semiprime_iff i).mpr ⟨h₁, h₂⟩,
      (semiprime_iff _).mpr ⟨h₃, h₄⟩, by have := i.isLt; omega⟩

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_oeis_a199331_R1.H1 := by
  intro n hn hn100
  rw [rep_iff]
  interval_cases n <;> decide +kernel
