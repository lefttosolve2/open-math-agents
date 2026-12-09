import OMAStatements.S_oeis_a111183

-- Reduction oeis-a111183.R1 of A111183: a(n) = prime(x) - pi(x) where x is the least x such that (prime(x+1) - pi(x+1)) - (prime(x) - pi(x)) = n.
-- Credit: @perturbedmuffin
-- Thanks: @nijv (desk note #683605, the parity observation) and @Ho2ru (desk note #940657, finite witnesses and the
-- tail implications).
-- Idea: with x = i + 1, g(x + 1) - g(x) = (p_{i+2} - p_{i+1}) - (pi(i + 2) - pi(i + 1)), where p_m is the m-th prime and
-- pi(i + 2) - pi(i + 1) is 1 or 0 as i + 2 is prime or not. So a gap 2k between the (i+1)-th and (i+2)-th primes gives
-- the difference 2k - 1 when the index i + 2 is prime, and 2k when it is composite. The conjecture therefore follows
-- from: every even number 2k >= 2 is a prime gap at a prime index and at a composite index. H1 is the finite range
-- k <= 7 (a computation with primes below 400), H2 and H3 the open tails k >= 8 (Polignac-type statements).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a111183_R1
open OMA.S_oeis_a111183

private theorem primeCounting_step (i : ℕ) :
    (Nat.primeCounting (i + 2) : ℤ) =
      Nat.primeCounting (i + 1) + if (i + 2).Prime then 1 else 0 := by
  have h : Nat.primeCounting (i + 2) =
      Nat.primeCounting (i + 1) + if (i + 2).Prime then 1 else 0 := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_succ _ _
  rw [h]
  split_ifs <;> push_cast <;> ring

private theorem g_diff (i : ℕ) :
    g (i + 1 + 1) - g (i + 1) =
      ((Nat.nth Nat.Prime (i + 1) : ℤ) - Nat.nth Nat.Prime i) -
        (if (i + 2).Prime then 1 else 0) := by
  unfold g
  rw [show i + 1 + 1 - 1 = i + 1 by omega, show i + 1 - 1 = i by omega,
    show i + 1 + 1 = i + 2 by omega, primeCounting_step]
  ring

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
    (∃ i : ℕ, (i + 2).Prime ∧ Nat.nth Nat.Prime (i + 1) = Nat.nth Nat.Prime i + 2 * k) ∧
    (∃ i : ℕ, ¬ (i + 2).Prime ∧ Nat.nth Nat.Prime (i + 1) = Nat.nth Nat.Prime i + 2 * k)

def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    ∃ i : ℕ, (i + 2).Prime ∧ Nat.nth Nat.Prime (i + 1) = Nat.nth Nat.Prime i + 2 * k

def H3 : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    ∃ i : ℕ, ¬ (i + 2).Prime ∧ Nat.nth Nat.Prime (i + 1) = Nat.nth Nat.Prime i + 2 * k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a111183.main := by
  intro h1 h2 h3 n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- n = 2k: a gap 2k at a composite index
    have hk1 : 1 ≤ k := by omega
    obtain ⟨i, hi, hgap⟩ : ∃ i : ℕ, ¬ (i + 2).Prime ∧
        Nat.nth Nat.Prime (i + 1) = Nat.nth Nat.Prime i + 2 * k := by
      by_cases hk7 : k ≤ 7
      · exact (h1 k hk1 hk7).2
      · exact h3 k (by omega)
    refine ⟨i + 1, by omega, ?_⟩
    rw [g_diff, if_neg hi, hgap]
    push_cast
    rw [hk]
    push_cast
    ring
  · -- n = 2k + 1 = 2(k + 1) - 1: a gap 2(k + 1) at a prime index
    obtain ⟨i, hi, hgap⟩ : ∃ i : ℕ, (i + 2).Prime ∧
        Nat.nth Nat.Prime (i + 1) = Nat.nth Nat.Prime i + 2 * (k + 1) := by
      by_cases hk7 : k + 1 ≤ 7
      · exact (h1 (k + 1) (by omega) hk7).1
      · exact h2 (k + 1) (by omega)
    refine ⟨i + 1, by omega, ?_⟩
    rw [g_diff, if_pos hi, hgap]
    push_cast
    rw [hk]
    push_cast
    ring

end OMA.R_oeis_a111183_R1
