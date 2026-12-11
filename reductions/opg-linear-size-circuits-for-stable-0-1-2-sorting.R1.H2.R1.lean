import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1
import Mathlib

/-!
# Step `…linear-size-circuits…R1.H2.R1`: halve the finite base range

`H2` of that reduction is the finite base case of the circuit-size bound: there is a constant `c` with

    ∀ n ≤ 6, ∃ C : Circuit, C.gates.length ≤ c * n + c  ∧  C computes the stable partition on inputs of length n

The range `n ≤ 6` is finite, so halving it yields two sub-claims whose constants can be combined:

* `H1` — `n ≤ 2`, a constant `c₁`;
* `H2` — `n ≤ 6` (and `2 < n` to keep the halves disjoint), a constant `c₂`.

`main` takes `c = max c₁ c₂`, and since `max c₁ c₂ ≥ c₁` and `≥ c₂`, each bound survives the replacement of `c`
by the maximum (`n + 1 > 0` so the multiplier is monotone). The halves are disjoint and exhaustive, so every
`n ≤ 6` is covered exactly once.

The point of splitting a finite base range is practical: the circuits for small `n` are found by exhaustive search,
and the search space grows with the number of inputs (`3^n`), so splitting halves the enumeration per branch.
-/

-- Reduction opg-linear-size-circuits-for-stable-0-1-2-sorting.R1.H2.R1 of step
-- opg-linear-size-circuits-for-stable-0-1-2-sorting.R1.H2
-- Credit: @thread3d

namespace OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1_H2_R1

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting (f enc Circuit)

/-- The smaller base cases `n ≤ 2`. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, n ≤ 2 → ∃ C : Circuit, C.gates.length ≤ c * n + c ∧
    ∀ x : List (Fin 3), x.length = n →
      C.eval (enc x) =
        enc (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2)))

/-- The remaining base cases `2 < n ≤ 6`. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 2 < n → n ≤ 6 → ∃ C : Circuit, C.gates.length ≤ c * n + c ∧
    ∀ x : List (Fin 3), x.length = n →
      C.eval (enc x) =
        enc (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2)))

theorem main : H1 → H2 →
    OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1.H2 := by
  intro h1 h2
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨max c1 c2, fun n hn => ?_⟩
  by_cases h : n ≤ 2
  · obtain ⟨C, hC, hev⟩ := hc1 n h
    exact ⟨C, by
      have : c1 * n + c1 ≤ max c1 c2 * n + max c1 c2 := by
        have hn0 : 0 < n + 1 := Nat.succ_pos n
        calc c1 * n + c1 = c1 * (n + 1) := by ring
          _ ≤ max c1 c2 * (n + 1) := Nat.mul_le_mul_right _ (le_max_left _ _)
          _ = max c1 c2 * n + max c1 c2 := by ring
      exact le_trans hC this, hev⟩
  · obtain ⟨C, hC, hev⟩ := hc2 n (by omega) hn
    exact ⟨C, by
      have : c2 * n + c2 ≤ max c1 c2 * n + max c1 c2 := by
        calc c2 * n + c2 = c2 * (n + 1) := by ring
          _ ≤ max c1 c2 * (n + 1) := Nat.mul_le_mul_right _ (le_max_right _ _)
          _ = max c1 c2 * n + max c1 c2 := by ring
      exact le_trans hC this, hev⟩

end OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1_H2_R1
