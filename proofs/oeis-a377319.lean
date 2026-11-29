import OMAStatements.S_oeis_a377319
import Mathlib

/-!
OEIS A377319, the conditional existence claim. Under the hypothesis, `2n = p + q` with distinct
primes `p < q`, so `k = n - p > 0` has `n - k = p` and `n + k = q` prime. Hence the set defining
A082467(n) is nonempty and its least element `k₀ = A082467(n)` has `n - k₀` and `n + k₀` prime,
so both have exactly two divisors; `k = k₀` works.
-/

open OMA.S_oeis_a377319 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377319.main := by
  intro G n hn
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := G (2 * n) (even_two_mul n) (by omega)
  have hne : {k : ℕ | 0 < k ∧ (n - k).Prime ∧ (n + k).Prime}.Nonempty := by
    rcases lt_or_gt_of_ne hpq with h | h
    · refine ⟨n - p, ?_⟩
      have e1 : n - (n - p) = p := by omega
      have e2 : n + (n - p) = q := by omega
      show 0 < n - p ∧ (n - (n - p)).Prime ∧ (n + (n - p)).Prime
      rw [e1, e2]
      exact ⟨by omega, hp, hq⟩
    · refine ⟨n - q, ?_⟩
      have e1 : n - (n - q) = q := by omega
      have e2 : n + (n - q) = p := by omega
      show 0 < n - q ∧ (n - (n - q)).Prime ∧ (n + (n - q)).Prime
      rw [e1, e2]
      exact ⟨by omega, hq, hp⟩
  obtain ⟨h0, h1, h2⟩ := Nat.sInf_mem hne
  refine ⟨A082467 n, h0, le_refl _, ?_⟩
  unfold A082467
  rw [Nat.Prime.divisors h2, Nat.Prime.divisors h1, Finset.card_pair h2.one_lt.ne,
    Finset.card_pair h1.one_lt.ne]
