import OMAStatements.S_mo_446179

namespace OMA.P_mo_446179

open OMA.S_mo_446179

theorem solution : ∀ p q r s : ℝ,
    ((∀ a b c d : ℝ,
      (q*(a*d-b*c), s*(a*d-b*c)) =
      (0, (p*a+q*b)*d-(r*a+s*b)*c+a*(r*c+s*d)-b*(p*c+q*d))) ↔
      (p = 0 ∧ q = 0)) ∧
    (∀ a b : ℝ, (∀ c d : ℝ, a*d-b*c = 0) ↔ (a = 0 ∧ b = 0)) ∧
    (∀ a b : ℝ, (0, r*a+s*b) = (0, s*b-(-r)*a)) := by
  intro p q r s
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 := h 1 0 0 1
      simp only [Prod.mk.injEq] at h1
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ a b c d
      ext <;> dsimp <;> ring
  · intro a b
    constructor
    · intro h
      have h1 := h 0 1
      have h2 := h 1 0
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ c d
      ring
  · intro a b
    ext <;> dsimp <;> ring

end OMA.P_mo_446179

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := OMA.P_mo_446179.solution
