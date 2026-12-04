import OMAStatements.S_mo_123085
import Mathlib

-- Proof against a statement another account has sent (pull request 135572); not merged yet.
-- Entrywise, (R (D u))_i = (S u)_i / d_i, so R (D u) = l D u iff S u = l D^2 u.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd _ hR l u
  have key : ∀ i, (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i / d i := by
    intro i
    have hD : diagonal d *ᵥ u = fun j => d j * u j := funext (fun j => mulVec_diagonal d u j)
    rw [hD]
    simp only [mulVec, dotProduct, hR]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    have hi := (hd i).ne'
    have hj := (hd j).ne'
    field_simp
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  rw [key i]
  simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  have hi := (hd i).ne'
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    linear_combination h
