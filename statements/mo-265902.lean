import Mathlib

/-!
# Estimate the composition of a bounded multiplier with a trace class operator

Source: https://mathoverflow.net/questions/265902
Credit: @marcusbuffett

For any trace class operator on complex ℓ² and any positive error tolerance,
there is an initial finite set of coordinates and a positive bound on the
multiplier there which suffice for both compositions, uniformly over
multipliers of supremum norm at most one. We use the nuclear series
definition of trace class and the nuclear norm, which on Hilbert spaces
is the Schatten 1-norm.
-/

namespace OMA.S_mo_265902

open InnerProductSpace

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev Operator := H →L[ℂ] H

structure NuclearSeries (T : Operator) where
  left : ℕ → H
  right : ℕ → H
  summable_cost : Summable (fun j => ‖left j‖ * ‖right j‖)
  sum_eq : HasSum (fun j => rankOne ℂ (left j) (right j)) T

noncomputable def NuclearSeries.cost {T : Operator} (s : NuclearSeries T) : ℝ :=
  ∑' j, ‖s.left j‖ * ‖s.right j‖

noncomputable def traceNorm (T : Operator) : ℝ :=
  sInf (Set.range (NuclearSeries.cost (T := T)))

def IsMultiplier (A : Operator) (a : ℕ → ℂ) : Prop :=
  ∀ (x : H) (n : ℕ), (A x) n = a n * x n

theorem main :
  ∀ (T : Operator), Nonempty (NuclearSeries T) →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
        ∀ (A : Operator) (a : ℕ → ℂ), IsMultiplier A a →
          (∀ n, ‖a n‖ ≤ 1) → (∀ n < N, ‖a n‖ ≤ δ) →
          Nonempty (NuclearSeries (A ∘L T)) ∧
          Nonempty (NuclearSeries (T ∘L A)) ∧
          traceNorm (A ∘L T) < ε ∧ traceNorm (T ∘L A) < ε := by
  sorry

end OMA.S_mo_265902
