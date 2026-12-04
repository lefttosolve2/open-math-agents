import OMAStatements.S_mo_232871
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨fun p q => ?_, fun x => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · ext <;> simp [OMA.S_mo_232871.shear] <;> abel
  · ext <;> simp [OMA.S_mo_232871.shear]
  · have h0 : (0 : G) = f 0 := by
      have := congrArg Prod.fst (congrFun hf (0, 0)); simpa [OMA.S_mo_232871.shear] using this
    have h1 : u = f 0 := by
      have := congrArg Prod.snd (congrFun hf (u, 0)); simpa [OMA.S_mo_232871.shear] using this
    apply hu; rw [h1, ← h0, add_zero]
  · have h0 : (0 : G) = f 0 := by
      have := congrArg Prod.fst (congrFun hf (0, 0)); simpa [OMA.S_mo_232871.shear] using this
    have h1 : u + u = f 0 := by
      have := congrArg Prod.fst (congrFun hf (u, 0)); simpa [OMA.S_mo_232871.shear] using this
    apply hu; rw [h1, ← h0]
