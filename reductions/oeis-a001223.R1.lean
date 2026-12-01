import OMAStatements.S_oeis_a001223

-- Reduction oeis-a001223.R1 of A001223: Prime gaps: differences between consecutive primes.
-- Credit: @hafidh561
--
-- The two conjectures (OEIS comments, A. Cicuttin 2018) say that every positive rational is a ratio
-- of two prime gaps that are 1 (resp. j) apart.  We reduce them to the prime k-tuple conjecture in
-- the concrete shape needed.  Hasler's comment on A001223 records the standard argument: every
-- pattern of gaps that are multiples of 6 is admissible (all its positions have the same residue
-- mod 2 and mod 3, and extra gaps can be inserted as multiples of 6), so if every admissible gap
-- pattern occurs, then so does, for any x, y > 0, a pair of consecutive prime gaps 6x and 6y, and
-- likewise 6x and 6y separated by j - 1 further gaps.  That is H1 and H2 below.  Once the gaps are
-- 6x and 6y the required identity x * (6y) = y * (6x) is pure arithmetic, which is all main uses;
-- no information about the gaps in between is needed.

namespace OMA.R_oeis_a001223_R1

open OMA.S_oeis_a001223

/-- Primes with consecutive gaps `6x` and `6y` exist (a 3-point admissible pattern, k-tuple). -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → ∃ k : ℕ, gap k = 6 * x ∧ gap (k + 1) = 6 * y

/-- For every `j ≥ 2` and positive `x`, `y` there are primes whose gap `j` places later is `6y`
while the gap `j` places earlier is `6x` (a longer admissible pattern, k-tuple). -/
def H2 : Prop :=
  ∀ j x y : ℕ, 2 ≤ j → 0 < x → 0 < y → ∃ k : ℕ, gap k = 6 * x ∧ gap (k + j) = 6 * y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001223.main := by
  intro h1 h2
  constructor
  · intro x y hx hy
    obtain ⟨k, hk, hk1⟩ := h1 x y hx hy
    exact ⟨k, by rw [hk1, hk]; ring⟩
  · intro x y j hx hy hj
    rcases j with _ | _ | n
    · omega
    · obtain ⟨k, hk, hk1⟩ := h1 x y hx hy
      exact ⟨k, by rw [hk1, hk]; ring⟩
    · obtain ⟨k, hk, hkj⟩ := h2 (n + 2) x y (by omega) hx hy
      exact ⟨k, by rw [hkj, hk]; ring⟩

end OMA.R_oeis_a001223_R1
