import OMAReductions.R_oeis_a306227_R1_H2_R1_H2_R1

/-!
Step oeis-a306227.R1.H2.R1.H2.R1.H2.

If every prime congruent to 3 modulo 4 has even exponent in 4r+1, the two-squares theorem
(Mathlib, Nat.eq_sq_add_sq_iff) writes 4r+1 = u^2 + v^2. Since 4r+1 is not a square, both
u and v are nonzero, and since 4r+1 is odd, u and v differ and u - v is odd.
With v < u and u = v + 2y + 1, put z = y + v. Then y < z and
4 (T(y) + T(z)) + 1 = (y+z+1)^2 + (z-y)^2 = u^2 + v^2 = 4r+1, so r = T(y) + T(z).
-/

theorem OMA.solution : OMA.R_oeis_a306227_R1_H2_R1_H2_R1.H2 := by
  rintro r ⟨hns, hev⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 4 * r + 1 = a ^ 2 + b ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro q hq hq4
    have hp := Nat.prime_of_mem_primeFactors hq
    rw [← Nat.factorization_def _ hp]
    exact hev q hp hq4
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hns ⟨a, by rw [hab]; ring⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hns ⟨b, by rw [hab]; ring⟩
  have key : ∀ u v : ℕ, 4 * r + 1 = u ^ 2 + v ^ 2 → v < u → v ≠ 0 →
      ∃ y z : ℕ, y < z ∧ r = y * (y + 1) / 2 + z * (z + 1) / 2 := by
    intro u v h hvu hv
    obtain ⟨y, hy | hy⟩ := Nat.even_or_odd' (u - v)
    · exfalso
      have hu : u = v + 2 * y := by omega
      subst hu
      ring_nf at h
      omega
    · have hu : u = v + 2 * y + 1 := by omega
      subst hu
      refine ⟨y, y + v, by omega, ?_⟩
      have h1 : y * (y + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self y)
      have h2 : (y + v) * (y + v + 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self _)
      have h3 : 4 * r + 1 = 2 * (y * (y + 1)) + 2 * ((y + v) * (y + v + 1)) + 1 := by
        rw [h]; ring
      omega
  rcases lt_trichotomy b a with h | h | h
  · exact key a b hab h hb0
  · exfalso
    subst h
    ring_nf at hab
    omega
  · exact key b a (by rw [hab]; ring) h ha0
