import OMAStatements.S_mo_176222
import Mathlib

/-!
A strictly monotone self-map of the finite linear order Fin n is the identity, so the subtype
has exactly one element and rowCount n = 1. The series is then the geometric series
∑ q^n = (1 - q)⁻¹ for ‖q‖ < 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have hrow : ∀ n, OMA.S_mo_176222.rowCount n = 1 := by
    intro n
    unfold OMA.S_mo_176222.rowCount
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨id, strictMono_id⟩, fun f => Subtype.ext f.2.eq_id⟩
  refine ⟨hrow, fun q hq => ?_⟩
  simp only [hrow, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hq, one_div]
