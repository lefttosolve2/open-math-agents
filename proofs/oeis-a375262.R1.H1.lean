import OMAReductions.R_oeis_a375262_R1
import Mathlib

/-!
Step oeis-a375262.R1.H1: hypothesis H1 of reduction oeis-a375262.R1 (Euler's divergence of
`∏ (p + 1) / (p - 1)` over the primes).

For every rational `R` some prime prefix product `∏_{k < N} (p_k + 1) / (p_k - 1)` reaches `R`,
where `p_k = Nat.nth Nat.Prime k`.

Proof. Each factor is at least `1 + 1 / p_k`, and `∏ (1 + x_k) ≥ 1 + ∑ x_k` for `x_k ≥ 0`, so the
prefix product is at least `∑_{k < N} 1 / p_k`. If every prefix product stayed below `R`, the
partial sums of `1 / p_k` would be bounded by `R`, so `k ↦ 1 / p_k` would be summable. Since
`Nat.nth Nat.Prime` is injective with range the primes, that would make the reciprocals of the
primes summable, contradicting Mathlib's `not_summable_one_div_on_primes` (Euler's theorem in
Erdős's proof).
-/

namespace OMA.A375262R1H1Proof

open Finset

/-- `∏ (1 + x k) ≥ 1 + ∑ x k` for nonnegative `x`. -/
theorem one_add_sum_le_prod (x : ℕ → ℚ) (hx : ∀ k, 0 ≤ x k) (N : ℕ) :
    1 + ∑ k ∈ range N, x k ≤ ∏ k ∈ range N, (1 + x k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, prod_range_succ]
    have hS : 0 ≤ ∑ k ∈ range N, x k := sum_nonneg fun k _ => hx k
    have hxN := hx N
    nlinarith

/-- Each Euler factor is at least `1 + 1 / p`. -/
theorem factor_ge (k : ℕ) :
    1 + 1 / (Nat.nth Nat.Prime k : ℚ) ≤
      ((Nat.nth Nat.Prime k : ℚ) + 1) / ((Nat.nth Nat.Prime k : ℚ) - 1) := by
  have h2 : (2 : ℚ) ≤ Nat.nth Nat.Prime k := by exact_mod_cast (Nat.prime_nth_prime k).two_le
  have hp1 : (0 : ℚ) < (Nat.nth Nat.Prime k : ℚ) - 1 := by linarith
  have hp0 : (0 : ℚ) < (Nat.nth Nat.Prime k : ℚ) := by linarith
  rw [le_div_iff₀ hp1]
  have hinv : 0 < 1 / (Nat.nth Nat.Prime k : ℚ) := one_div_pos.2 hp0
  have hmul : 1 / (Nat.nth Nat.Prime k : ℚ) * (Nat.nth Nat.Prime k : ℚ) = 1 :=
    one_div_mul_cancel hp0.ne'
  nlinarith

/-- The prefix sums of `1 / p_k` are bounded by the prefix products. -/
theorem sum_le_prod (N : ℕ) :
    ∑ k ∈ range N, 1 / (Nat.nth Nat.Prime k : ℚ) ≤
      ∏ k ∈ range N, (((Nat.nth Nat.Prime k : ℚ) + 1) / ((Nat.nth Nat.Prime k : ℚ) - 1)) := by
  have hx : ∀ k, 0 ≤ 1 / (Nat.nth Nat.Prime k : ℚ) := fun k => by positivity
  calc ∑ k ∈ range N, 1 / (Nat.nth Nat.Prime k : ℚ)
      ≤ 1 + ∑ k ∈ range N, 1 / (Nat.nth Nat.Prime k : ℚ) := by linarith
    _ ≤ ∏ k ∈ range N, (1 + 1 / (Nat.nth Nat.Prime k : ℚ)) := one_add_sum_le_prod _ hx N
    _ ≤ _ := prod_le_prod (fun k _ => by linarith [hx k]) (fun k _ => factor_ge k)

end OMA.A375262R1H1Proof

theorem OMA.solution : OMA.R_oeis_a375262_R1.H1 := by
  intro R
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hsum : Summable (fun k : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ)) := by
    refine summable_of_sum_range_le (c := (R : ℝ)) (fun k => by positivity) fun N => ?_
    have h3 : (∑ k ∈ Finset.range N, 1 / (Nat.nth Nat.Prime k : ℚ)) ≤ R :=
      (OMA.A375262R1H1Proof.sum_le_prod N).trans (hcon N).le
    have h4 : ((∑ k ∈ Finset.range N, 1 / (Nat.nth Nat.Prime k : ℚ) : ℚ) : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast h3
    push_cast at h4
    exact h4
  apply not_summable_one_div_on_primes
  rw [← (Nat.nth_injective Nat.infinite_setOfPred_prime).summable_iff]
  · convert hsum using 1
    funext k
    simp [Set.indicator, Nat.prime_nth_prime k]
  · intro x hx
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime] at hx
    simp only [Set.indicator, Set.mem_ofPred] at hx ⊢
    simp [hx]
