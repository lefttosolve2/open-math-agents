import OMAStatements.S_mo_43201
import Mathlib

-- The antisymmetrisation b(g,h) = f(g,h) - f(h,g) of a 2-cocycle on an abelian group is
-- biadditive: combine the cocycle identity at (g1,g2,h), (g1,h,g2) and (h,g1,g2).

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f hc
  have key : ∀ g₁ g₂ h : G, f (g₁ + g₂) h - f h (g₁ + g₂) =
      (f g₁ h - f h g₁) + (f g₂ h - f h g₂) := by
    intro g₁ g₂ h
    have e1 := hc g₁ g₂ h
    have e2 := hc g₁ h g₂
    have e3 := hc h g₁ g₂
    rw [add_comm h g₂] at e2
    rw [add_comm g₁ h] at e2
    have a1 : f (g₁ + g₂) h = f g₁ (g₂ + h) + f g₂ h - f g₁ g₂ := eq_sub_of_add_eq e1.symm
    have a3 : f h (g₁ + g₂) = f (h + g₁) g₂ + f h g₁ - f g₁ g₂ := by
      rw [eq_sub_iff_add_eq]; exact e3
    have a2 : f g₁ (g₂ + h) = f (h + g₁) g₂ + f g₁ h - f h g₂ := by
      rw [eq_sub_iff_add_eq]; exact e2
    rw [a1, a3, a2]
    abel
  refine ⟨fun g => sub_self _, key, ?_⟩
  intro g h₁ h₂
  have := key h₁ h₂ g
  have h2 : f g (h₁ + h₂) - f (h₁ + h₂) g = -(f (h₁ + h₂) g - f g (h₁ + h₂)) := by abel
  rw [h2, this]
  abel
