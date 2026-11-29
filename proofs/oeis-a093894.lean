import OMAStatements.S_oeis_a093894

-- Problem: A093894: Composite members of A093893.
-- Upstream: formal-conjectures statements/oeis-a093894.lean:0 (declaration OMA.S_oeis_a093894.main)
-- Idea: for a prime p > 3 with p % 3 = 1, the square p ^ 2 is a term.
-- Its divisors are 1, p, p ^ 2. The sums 1 + p and 1 + p ^ 2 are even,
-- p + p ^ 2 = p * (1 + p), and 1 + p + p ^ 2 is divisible by 3.
-- There are infinitely many primes p with p % 3 = 1.

namespace OMA.P_oeis_a093894

open OMA.S_oeis_a093894

lemma divisors_sq {p : ℕ} (hp : p.Prime) : (p ^ 2).divisors = {1, p, p ^ 2} := by
  ext a
  rw [Nat.mem_divisors_prime_pow hp]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    interval_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
    · exact ⟨2, le_refl _, rfl⟩

lemma isTerm_sq {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (hmod : p % 3 = 1) : IsTerm (p ^ 2) := by
  have h2 := hp.two_le
  obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 1 := ⟨p / 3, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact ⟨p / 2, by omega⟩
  have hA : ¬ (1 + p).Prime :=
    Nat.not_prime_of_mul_eq (a := 2) (b := m + 1) (by omega) (by omega) (by omega)
  have hB : ¬ (1 + p ^ 2).Prime :=
    Nat.not_prime_of_mul_eq (a := 2) (b := 2 * m ^ 2 + 2 * m + 1) (by rw [hm]; ring)
      (by omega) (by omega)
  have hC : ¬ (p + p ^ 2).Prime :=
    Nat.not_prime_of_mul_eq (a := p) (b := 1 + p) (by ring) (by omega) (by omega)
  have hD : ¬ (1 + (p + p ^ 2)).Prime :=
    Nat.not_prime_of_mul_eq (a := 3) (b := 3 * k ^ 2 + 3 * k + 1) (by rw [hk]; ring)
      (by omega) (by omega)
  refine ⟨by nlinarith, ?_, ?_⟩
  · exact Nat.not_prime_of_mul_eq (sq p).symm (by omega) (by omega)
  · intro s hs hcard
    rw [divisors_sq hp, Finset.mem_powerset] at hs
    have h1p : (1 : ℕ) ≠ p := by omega
    have h1q : (1 : ℕ) ≠ p ^ 2 := by nlinarith
    have hpq : p ≠ p ^ 2 := by nlinarith
    have hs' : s = ({1, p, p ^ 2} : Finset ℕ).filter (· ∈ s) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hs h, h⟩, fun h => h.2⟩
    have hsum : ∑ d ∈ s, d = (if 1 ∈ s then 1 else 0) +
        ((if p ∈ s then p else 0) + (if p ^ 2 ∈ s then p ^ 2 else 0)) := by
      conv_lhs => rw [hs']
      rw [Finset.sum_filter, Finset.sum_insert (by simp [h1p, h1q]),
        Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
    have hc : s.card = (if 1 ∈ s then 1 else 0) +
        ((if p ∈ s then 1 else 0) + (if p ^ 2 ∈ s then 1 else 0)) := by
      conv_lhs => rw [hs']
      rw [Finset.card_filter, Finset.sum_insert (by simp [h1p, h1q]),
        Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
    rw [hsum]
    by_cases a1 : 1 ∈ s <;> by_cases a2 : p ∈ s <;> by_cases a3 : p ^ 2 ∈ s <;>
      simp only [a1, a2, a3, if_true, if_false, add_zero, zero_add] at hc ⊢ <;>
      first | (exfalso; omega) | exact hA | exact hB | exact hC | exact hD

end OMA.P_oeis_a093894

theorem OMA.solution : type_of% @OMA.S_oeis_a093894.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hp, hNp, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 3) (N + 3) (by norm_num)
  have hmod' : p % 3 = 1 := hmod
  refine ⟨p ^ 2, OMA.P_oeis_a093894.isTerm_sq hp (by omega) hmod', ?_⟩
  nlinarith [hp.two_le]
