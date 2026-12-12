import OMAStatements.S_mo_24723
import Mathlib
-- Credit: @pankajarm
theorem OMA.solution : type_of% @OMA.S_mo_24723.main := by
  intro N M _ _ act hmul hone hact
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    simp only [OMA.S_mo_24723.smul', mul_assoc, hact, hmul]
  · rintro ⟨a, x⟩
    simp [OMA.S_mo_24723.smul', hone]
  · constructor
    · intro h m
      have := congrArg Prod.snd (h (m, 1))
      simpa [OMA.S_mo_24723.smul'] using this
    · intro h ⟨a, x⟩
      simp [OMA.S_mo_24723.smul', h]
  · constructor
    · intro h
      refine ⟨{ toFun := fun m => ({ toFun := act m, map_one' := h m, map_mul' := hact m } : M →* M),
                map_one' := ?_, map_mul' := ?_ }, fun m n => rfl⟩
      · ext n; exact hone n
      · intro m m'; ext n; exact hmul m m' n
    · rintro ⟨φ, hφ⟩ m
      rw [← hφ]; exact map_one (φ m)
