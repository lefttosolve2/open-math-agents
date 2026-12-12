import OMAStatements.S_oeis_a235390

/-!
For an even base k ≥ 2 the 64-term geometric sum has either exactly
64 divisors or at least 96. Only the first case allows all six factors
to be prime. The outstanding question is how often the sum lies below 96.
-/
namespace OMA.R_oeis_a235390_R1

/-- The binary factorization of a geometric sum, for every length 2^n. -/
def H1 : Prop :=
  ∀ k n : ℕ, (∑ j ∈ Finset.range (2 ^ n), k ^ j) =
    ∏ i ∈ Finset.range n, (k ^ (2 ^ i) + 1)

/-- At an even base the old geometric sum is coprime to the new factor. -/
def H2 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → Even k → 0 < m →
    Nat.Coprime (∑ j ∈ Finset.range m, k ^ j) (k ^ m + 1)

/-- A sharp divisor-count gap for products of successively coprime factors. -/
def H3 : Prop :=
  ∀ (f : ℕ → ℕ) (n : ℕ), (∀ i < n, 1 < f i) →
    (∀ i < n, Nat.Coprime (∏ j ∈ Finset.range i, f j) (f i)) →
    (((∏ i ∈ Finset.range n, f i).divisors.card = 2 ^ n) ∧
      ∀ i < n, (f i).Prime) ∨
    3 * 2 ^ n ≤ 2 * (∏ i ∈ Finset.range n, f i).divisors.card

/-- The remaining problem concerns the divisor count of a single polynomial. -/
def H4 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B + 1 < k ∧ Even k ∧
    (∑ j ∈ Finset.range 64, k ^ j).divisors.card < 96

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a235390.main := by
  intro factor cop gap small
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, he, hcount⟩ := small B
  have hk2 : 2 ≤ k := by omega
  let f : ℕ → ℕ := fun i => k ^ (2 ^ i) + 1
  have hlarge : ∀ i < 6, 1 < f i := by
    intro i _
    exact Nat.succ_lt_succ (pow_pos (by omega : 0 < k) _)
  have hcop : ∀ i < 6, Nat.Coprime (∏ j ∈ Finset.range i, f j) (f i) := by
    intro i _
    dsimp only [f]
    rw [← factor k i]
    exact cop k _ hk2 he (by positivity)
  refine ⟨k, ?_, by omega⟩
  intro i hi
  rcases gap f 6 hlarge hcop with ⟨_, primes⟩ | many
  · exact primes i (by omega)
  · have hprod := factor k 6
    rw [show (2 : ℕ) ^ 6 = 64 by decide] at hprod
    rw [hprod] at hcount
    have bound : ∀ d : ℕ, 3 * 2 ^ 6 ≤ 2 * d → d < 96 → False := by omega
    exact (bound _ many hcount).elim

end OMA.R_oeis_a235390_R1
