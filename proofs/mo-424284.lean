import OMAStatements.S_mo_424284
import Mathlib

/- For each `m` the inner sum is a full sum over the group, by translation invariance. -/
theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  have h : ∀ m : ZMod 3, ∑ n : ZMod 3, f (m + n) = ∑ k : ZMod 3, f k := fun m =>
    Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)
  simp only [← Finset.mul_sum, h, ← Finset.sum_mul]
  ring
