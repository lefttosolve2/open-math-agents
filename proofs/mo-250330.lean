import OMAStatements.S_mo_250330

namespace OMA.P_mo_250330
open OMA.S_mo_250330

theorem solution :
    (∀ t : ℂ, Q₁ ![1,t,t^2,t^3] = 0 ∧ Q₂ ![1,t,t^2,t^3] = 0 ∧ Q₃ ![1,t,t^2,t^3] = 0) ∧
    Function.Injective (fun t : ℂ => ![1,t,t^2,t^3]) ∧
    (∀ a b c : ℂ, (∀ z, a * Q₁ z + b * Q₂ z + c * Q₃ z = 0) → a = 0 ∧ b = 0 ∧ c = 0) := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun t₁ t₂ h => ?_, fun a b c h => ⟨?_, ?_, ?_⟩⟩
  · simp [Q₁]
  · simp [Q₂]; ring
  · simp [Q₃]; ring
  · simpa using congr_fun h 1
  · have h1 := h ![0, 1, 0, 0]
    simp [Q₁, Q₂, Q₃] at h1
    exact h1
  · have h2 := h ![1, 0, 0, 1]
    simp [Q₁, Q₂, Q₃] at h2
    exact h2
  · have h3 := h ![0, 0, 1, 0]
    simp [Q₁, Q₂, Q₃] at h3
    exact h3

end OMA.P_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := OMA.P_mo_250330.solution
