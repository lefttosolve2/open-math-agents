import OMAStatements.S_mo_57310
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  have ha : ∀ p, OMA.S_mo_57310.a p = (-p.1, -p.2) := fun p => rfl
  have hb : ∀ p, OMA.S_mo_57310.b p = (1 - p.2, p.1) := fun p => rfl
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · ext p <;> simp [sq, Equiv.Perm.mul_apply, ha]
  · ext p <;> simp [pow_succ, Equiv.Perm.mul_apply, hb]
  · ext p <;> simp [pow_succ, Equiv.Perm.mul_apply, ha, hb] <;> ring
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      ext <;> simp [sq, Equiv.Perm.mul_apply, ha, hb] <;> ring
