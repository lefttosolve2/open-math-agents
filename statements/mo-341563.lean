import Mathlib

/-!
# Fourier peaks for sets of integers with many prime factors

Source: https://mathoverflow.net/questions/341563 (H. A. Helfgott)
Credit: @asternberg

The question asks about major arcs and suggests the scale c^ω(q)/q.
We use distinct prime divisors as in ω and the unnormalized transform.
We give an exact identity for the sum at all primitive frequencies of
each squarefree denominator, then a lower bound forcing peaks with a
prescribed number of prime factors. The bound extends to a neighborhood
of each peak. It is an existence theorem at each admissible level k,
without a conjectural asymptotic for every individual fraction.

The result is uniform in every nonempty Y in (N,2N] with at least h+r
prime divisors per element in a finite pool P. For all prime factors,
take P to consist of the primes through 2N. For the interval version take
only the primes of that interval, again truncating at 2N. No independence,
density or randomness hypotheses on Y are imposed.

The cutoff B controls the denominator. At most r factors exceed B if
(B+1)^(r+1) > 2N. Put H = sum 1/p over the retained primes. For instance
the numerical condition holds if h ≥ 2H and 48k ≤ h. For each allowed k,
some squarefree q ≤ B^k with exactly k prime factors and some reduced a/q
satisfy Re F(a/q) ≥ |Y| ((h-H)/(2H))^k / q. Taking a cutoff substantially
below 2N permits small denominators.
-/

namespace OMA.S_mo_341563

noncomputable section

def peak (Y : Finset ℕ) (x : ℝ) := ∑ n ∈ Y, Real.cos (2 * Real.pi * n * x)
def denominator (Q : Finset ℕ) := ∏ p ∈ Q, p
def primes (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime
def hits (P : Finset ℕ) (n : ℕ) := (P.filter fun p => p ∣ n).card
def harmonic (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p:ℝ)⁻¹

theorem main :
    (∀ Y Q : Finset ℕ, primes Q →
      let q := denominator Q
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), peak Y ((a:ℝ) / q)) =
        ∑ n ∈ Y, ∏ p ∈ Q, (if p ∣ n then (p:ℝ) - 1 else -1)) ∧
    (∀ (N B r h k : ℕ) (P Y : Finset ℕ),
      Y.Nonempty → Y ⊆ Finset.Ioc N (2*N) → primes P →
      (∀ n ∈ Y, h + r ≤ hits P n) → 2*N < (B+1)^(r+1) →
      let S := P.filter (fun p => p ≤ B)
      let H := harmonic S
      0 < H → H < h → 0 < k → k ≤ h →
      8*(k:ℝ)*(h+H) ≤ ((h:ℝ)-H)^2 →
      ∃ Q ⊆ S, Q.card = k ∧
        let q := denominator Q
        1 < q ∧ Squarefree q ∧ q.primeFactors = Q ∧ q ≤ B^k ∧
        ∃ a < q, Nat.Coprime a q ∧ ∀ x : ℝ,
          Y.card * (((h:ℝ)-H)/(2*H))^k ≤
            q * (peak Y x + 4 * Real.pi * N * Y.card * |x-(a:ℝ)/q|)) := by
  sorry
end
end OMA.S_mo_341563
