import OMAStatements.S_mo_342905

-- Reduction mo-342905.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_342905_R1

open OMA.S_mo_342905

def H1 : Prop := (∀ {V E L : Type*} (layer : V → L) (src dst : E → V),
      ∃ U : (L → Circle) →* Equiv.Perm (Config V E),
        (∀ g z, U g z = layerAction layer src dst g z) ∧
        ∀ g z e, covDiff src dst (U g z) e =
          (g (layer (src e)) : ℂ) * covDiff src dst z e)

def H2 : Prop := (∀ {L : Type*} (A : Set L), ∃ M : (L → Circle) →* (L → Circle),
      (∀ g l, l ∈ A → M g l = g l) ∧ (∀ g l, l ∉ A → M g l = 1))

def H3 : Prop := (∀ {L : Type*} (f : L → ℝ),
      (∃ h : Multiplicative ℝ →* (L → Circle), ∀ α, h (Multiplicative.ofAdd α) = phase f α) ∧
      (Function.Periodic (phase f) (2 * Real.pi) ↔ ∀ l, ∃ n : ℤ, f l = (n : ℝ)))

def H4 : Prop := (∀ (d : ℕ) (a b a' b' : Fin d → ℝ) (c c' : ℝ) (θ : (Fin d → ℝ) → ℝ),
      affineShift a b c (affineShift a' b' c' θ) =
        affineShift (a + a') (b + b') (c + c' + dot b' a) θ ∧
      affineShift (-a) (-b) (-c + dot b a) (affineShift a b c θ) = θ ∧
      ∀ x, Circle.exp (affineShift 0 b c θ x) =
        Circle.exp (dot b x + c) * Circle.exp (θ x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_342905.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_342905_R1
