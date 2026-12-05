import OMAStatements.S_mo_250330
open OMA.S_mo_250330
namespace OMAAux_S_mo_250330

theorem main_aux :
    (∀ t : ℂ, Q₁ ![1,t,t^2,t^3] = 0 ∧ Q₂ ![1,t,t^2,t^3] = 0 ∧ Q₃ ![1,t,t^2,t^3] = 0) ∧
    Function.Injective (fun t : ℂ => ![1,t,t^2,t^3]) ∧
    (∀ a b c : ℂ, (∀ z, a * Q₁ z + b * Q₂ z + c * Q₃ z = 0) → a = 0 ∧ b = 0 ∧ c = 0)  := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩ <;> simp [Q₁, Q₂, Q₃] <;> ring
  · intro s t h
    have := congrFun h 1
    simpa using this
  · intro a b c h
    have h1 := h ![1,0,1,0]
    have h2 := h ![1,0,0,1]
    have h3 := h ![0,1,0,0]
    simp [Q₁, Q₂, Q₃] at h1 h2 h3
    refine ⟨h3, h2, ?_⟩
    linear_combination h3 - h1
end OMAAux_S_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by exact @OMAAux_S_mo_250330.main_aux
