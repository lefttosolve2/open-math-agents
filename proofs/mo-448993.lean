import OMAStatements.S_mo_448993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, fun x y => by simp, ⟨fun inst => ?_⟩⟩
  letI := inst
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hxx : ∀ x : ZMod 2, x + x = 0 := by decide
  have hmat : (!![0,0;1,0] * !![0,1;0,0] + !![0,1;0,0] * !![0,0;1,0] :
      Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
    decide
  obtain ⟨e12, he12⟩ : ∃ e : (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ,
      e = MulOpposite.op !![0,1;0,0] := ⟨_, rfl⟩
  obtain ⟨e21, he21⟩ : ∃ e : (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ,
      e = MulOpposite.op !![0,0;1,0] := ⟨_, rfl⟩
  have hsum : e12 * e21 + e21 * e12 = 1 := by
    rw [he12, he21, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add, hmat,
      MulOpposite.op_one]
  have hcomm : (e12 * e21) • (1 : ZMod 2) = (e21 * e12) • (1 : ZMod 2) := by
    rw [mul_smul, mul_smul]
    rcases h01 (e12 • (1 : ZMod 2)) with hu | hu <;>
      rcases h01 (e21 • (1 : ZMod 2)) with hv | hv
    · rw [hu, hv, smul_zero, smul_zero]
    · rw [hu, hv, hu, smul_zero]
    · rw [hu, hv, smul_zero]
    · rw [hu, hv, hu]
  have h1 : (1 : (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ) • (1 : ZMod 2) = 0 := by
    rw [← hsum, add_smul, hcomm]
    exact hxx _
  rw [one_smul] at h1
  exact one_ne_zero h1
