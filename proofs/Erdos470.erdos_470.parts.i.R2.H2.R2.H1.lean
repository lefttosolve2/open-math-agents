import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.parts.i.R2.H2.R2.H1`

A subsum set S of the divisors of `n` lands inside the divisor pool the parent reduction wants, and
that pool asks two things of each member. Coprimality descends: `d` divides `n`, so anything
coprime to `n` is coprime to `d` (`Nat.Coprime.of_dvd_left`). The range bound is the sum bound: every
member of a set of naturals is at most the sum of the set (`Finset.single_le_sum`), and the sum is
excess `E` by hypothesis, so `d < E+1` and `d` is in `Finset.range (E+1)`.
-/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H1 := by
  intro n M E hcop S hsub hsum
  refine Finset.subset_iff.mpr (fun d hd => ?_)
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors (hsub hd)
  have cd : d.Coprime M := hcop.of_dvd_left hdvd
  have hle : d ≤ ∑ k ∈ S, k := Finset.single_le_sum (fun k _ => Nat.zero_le k) hd
  rw [hsum] at hle
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), cd⟩