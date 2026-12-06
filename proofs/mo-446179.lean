import OMAStatements.S_mo_446179

/-!
Proof of `OMA.S_mo_446179.main`:
Coordinate calculation for the 2D affine Lie algebra with bracket `[(a,b),(c,d)] = (0, a*d - b*c)`.
-/

namespace OMA.Proof_mo_446179

theorem main : ∀ p q r s : ℝ,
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
      have hq : q = 0 := by
        have hf := congr_arg Prod.fst h1
        simpa using hf
      have hp : p = 0 := by
        have hs := congr_arg Prod.snd h1
        norm_num at hs
        linarith
      exact ⟨hp, hq⟩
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

end OMA.Proof_mo_446179

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := OMA.Proof_mo_446179.main
