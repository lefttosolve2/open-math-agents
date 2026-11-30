import OMAReductions.R_oeis_a067843_R1

-- Step oeis-a067843.R1.H1: hypothesis H1 of reduction oeis-a067843.R1
-- Credit: @vsochinsky
-- H1 := ∀ q : ℕ, q.Prime → q % 4 = 3 → Nat.totient (2 * q - 3) + 3 ≠ q
-- A prime q = 3 mod 4 is at least 3, so 2q - 3 is positive and even. Its totient
-- is even when it is at least 3, and the q = 3 case is the equality 3 = 3. Either
-- way the claimed equality is impossible.

theorem OMA.solution : OMA.R_oeis_a067843_R1.H1 := by
  intro q hq hmod
  have h3 : 3 ≤ q := by omega
  have hpos : 0 < 2 * q - 3 := by omega
  by_cases hsmall : 2 * q - 3 < 3
  · have hq3 : q = 3 := by omega
    subst hq3
    simp [Nat.totient_one]
  · have hgt : 2 < 2 * q - 3 := by omega
    obtain ⟨a, ha⟩ := Nat.totient_even hgt
    intro h
    have : Nat.totient (2 * q - 3) + 3 = q := by omega
    rw [ha] at this
    omega
