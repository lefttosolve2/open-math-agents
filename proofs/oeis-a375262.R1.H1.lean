import OMAReductions.R_oeis_a375262_R1
import Mathlib.NumberTheory.SumPrimeReciprocals

theorem OMA.solution : OMA.R_oeis_a375262_R1.H1 := by
  intro R
  have hinf : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
  have hns : ¬ Summable (fun k : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ)) := by
    intro h
    apply not_summable_one_div_on_primes
    have hinj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective hinf
    have hr : Set.range (Nat.nth Nat.Prime) = {p : ℕ | p.Prime} := Nat.range_nth_of_infinite hinf
    refine (hinj.summable_iff ?_).1 ?_
    · intro x hx
      rw [hr] at hx
      exact Set.indicator_of_notMem hx _
    · refine h.congr (fun k => ?_)
      have : Nat.nth Nat.Prime k ∈ {p : ℕ | p.Prime} := Nat.nth_mem_of_infinite hinf k
      rw [Function.comp_apply, Set.indicator_of_mem this]
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => by positivity)).1 hns
  obtain ⟨N, hN⟩ := (ht.eventually_ge_atTop (R : ℝ)).exists
  refine ⟨N, ?_⟩
  have key : ∀ N : ℕ, (1 : ℚ) + ∑ k ∈ Finset.range N, (1 : ℚ) / (Nat.nth Nat.Prime k : ℚ) ≤
      ∏ k ∈ Finset.range N, (((Nat.nth Nat.Prime k : ℚ) + 1) / ((Nat.nth Nat.Prime k : ℚ) - 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hp : (2 : ℚ) ≤ (Nat.nth Nat.Prime N : ℚ) := by
        exact_mod_cast (Nat.nth_mem_of_infinite hinf N : (Nat.nth Nat.Prime N).Prime).two_le
      set p : ℚ := (Nat.nth Nat.Prime N : ℚ)
      have h1 : 1 + 1 / p ≤ (p + 1) / (p - 1) := by
        rw [le_div_iff₀ (by linarith)]
        have : (1 + 1 / p) * (p - 1) = p - 1 / p := by
          have : p ≠ 0 := by linarith
          field_simp
          ring
        rw [this]
        have : 0 ≤ 1 / p := by
          apply div_nonneg <;> linarith
        linarith
      have h2 : 0 ≤ ∑ k ∈ Finset.range N, (1 : ℚ) / (Nat.nth Nat.Prime k : ℚ) :=
        Finset.sum_nonneg (fun k _ => by positivity)
      have h3 : 0 ≤ 1 / p := by
        apply div_nonneg <;> linarith
      have h4 := mul_le_mul ih h1 (by linarith) (le_trans (by linarith) ih)
      nlinarith [mul_nonneg h2 h3]
  have h := key N
  have hN' : R ≤ ∑ k ∈ Finset.range N, (1 : ℚ) / (Nat.nth Nat.Prime k : ℚ) := by
    have : (R : ℝ) ≤ ((∑ k ∈ Finset.range N, (1 : ℚ) / (Nat.nth Nat.Prime k : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact hN
    exact_mod_cast this
  linarith
