import OMAStatements.S_oeis_a086667
import Mathlib

namespace OMA.R_oeis_a086667_R1

open OMA.S_oeis_a086667

/-- For every k ≥ 1, the string of k nines occurs somewhere in the decimal digits of Pi. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ∃ i : ℕ, window i k = 10 ^ k - 1

/-- Every k-digit window is at most 10^k - 1. -/
def H2 : Prop := ∀ i k : ℕ, window i k ≤ 10 ^ k - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086667.main := by
  intro h1 h2 k hk
  obtain ⟨i, hi⟩ := h1 k hk
  apply tendsto_const_nhds.congr'
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨i + k, fun n hn => ?_⟩
  apply le_antisymm
  · rw [← hi]
    unfold T
    exact Finset.le_sup (f := fun j => window j k) (Finset.mem_range.mpr (by omega))
  · unfold T
    exact Finset.sup_le (fun j _ => h2 j k)

end OMA.R_oeis_a086667_R1
