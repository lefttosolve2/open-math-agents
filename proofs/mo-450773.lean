import OMAStatements.S_mo_450773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hL hR
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hbx : b x ≠ 0 := by
      intro h; apply hx; simpa using congrArg b.symm h
    have h1 := hL (b x) hbx
    have : (fun y => a (b x * c y)) = a ∘ (fun y => b x * y) ∘ c := rfl
    rw [this]
    exact a.bijective.comp (h1.comp c.bijective)
  · have hcy : c y ≠ 0 := by
      intro h; apply hy; simpa using congrArg c.symm h
    have h1 := hR (c y) hcy
    have : (fun x => a (b x * c y)) = a ∘ (fun x => x * c y) ∘ b := rfl
    rw [this]
    exact a.bijective.comp (h1.comp b.bijective)

