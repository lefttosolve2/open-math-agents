import OMAStatements.S_mo_315142
import Mathlib

/-!
Apply `w` termwise. Each sum of images is the sum of the permuted family, minus twice the part
carried by the indices where a sign appears, and the sum of a permuted family is the sum of the
family. Taking half of the difference of the two sums gives the formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by
  intro E I J _ _ _ _ ev od w σ τ ne no _ _ he ho
  show w ((1 / 2 : ℚ) • ((∑ i, ev i) - ∑ j, od j)) =
    (1 / 2 : ℚ) • ((∑ i, ev i) - ∑ j, od j) + (∑ j, if no j then od (τ j) else 0) -
      (∑ i, if ne i then ev (σ i) else 0)
  have h1 : ∑ i, w (ev i) =
      (∑ i, ev i) - (2 : ℚ) • ∑ i, (if ne i then ev (σ i) else 0) := by
    rw [Finset.smul_sum, ← Equiv.sum_comp σ ev, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i]
    split_ifs <;> module
  have h2 : ∑ j, w (od j) =
      (∑ j, od j) - (2 : ℚ) • ∑ j, (if no j then od (τ j) else 0) := by
    rw [Finset.smul_sum, ← Equiv.sum_comp τ od, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ho j]
    split_ifs <;> module
  rw [map_smul, map_sub, map_sum, map_sum, h1, h2]
  module
