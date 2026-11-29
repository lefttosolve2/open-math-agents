import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1
import Mathlib

/-!
For composite m > 1 the divisor sum is at least m + minFac m ≥ m + 2, so the map m ↦ σ(m) - 1
strictly increases along an orbit that never meets a prime; a bounded orbit must meet one.
-/

namespace Erdos409Bridge

theorem sum_divisors_ge (m : ℕ) (hm : 1 < m) (hnp : ¬ m.Prime) :
    m + 2 ≤ ∑ d ∈ m.divisors, d := by
  have hq : m.minFac < m := (Nat.not_prime_iff_minFac_lt hm).mp hnp
  have hq2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsub : ({m.minFac, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl
    · exact ⟨Nat.minFac_dvd m, by omega⟩
    · exact ⟨dvd_rfl, by omega⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_pair (by omega)] at hle
  omega

theorem grow (n : ℕ) (hn : 1 < n)
    (hnp : ∀ i : ℕ, ¬ ((fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n).Prime) (i : ℕ) :
    n + i ≤ (fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := sum_divisors_ge _ (by omega) (hnp i)
    omega

end Erdos409Bridge

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1.H1 := by
  intro h n hn
  obtain ⟨B, hB⟩ := h n hn
  by_contra hne
  have hnp : ∀ i : ℕ, ¬ ((fun m => (∑ d ∈ m.divisors, d) - 1)^[i] n).Prime := by
    intro i hi
    apply hne
    refine ⟨i, ?_⟩
    have hf : (fun m : ℕ => σ 1 m - 1) = fun m => (∑ d ∈ m.divisors, d) - 1 := by
      funext m
      rw [ArithmeticFunction.sigma_one_apply]
    rw [hf]
    exact hi
  have := Erdos409Bridge.grow n hn hnp (B + 1)
  have := hB (B + 1)
  omega
