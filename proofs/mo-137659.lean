import OMAStatements.S_mo_137659
import Mathlib.Tactic

/-!
# Proof for MO 137659 (Real zeros of (x^2 - 1)^2 + (y^2 - 1)^2)

Over `ℝ`, a sum of squares vanishes if and only if both `(x^2 - 1)^2 = 0` and `(y^2 - 1)^2 = 0`,
which is equivalent to `x ∈ {1, -1}` and `y ∈ {1, -1}`.
-/

/-- Proves `OMA.S_mo_137659.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hx : x ^ 2 = 1 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hy : y ^ 2 = 1 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    rcases sq_eq_one_iff.mp hx with rfl | rfl <;> rcases sq_eq_one_iff.mp hy with rfl | rfl <;>
      tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
