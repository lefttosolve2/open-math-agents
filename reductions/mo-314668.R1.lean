import OMAStatements.S_mo_314668

-- Reduction mo-314668.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_314668_R1

open OMA.S_mo_314668

def H1 : Prop := ∀ (K G : Type*) [Field K] [LieRing G] [LieAlgebra K G], (∀ w : G →ₗ[K] G →ₗ[K] K, (∀ x, w x x = 0) → Closed w →
      ∃ b, IsExtension b ∧ ∀ x y, b x y = extBracket w x y)

def H2 : Prop := ∀ (K G : Type*) [Field K] [LieRing G] [LieAlgebra K G], (∀ b : (G × K) →ₗ[K] (G × K) →ₗ[K] (G × K), IsExtension b →
      ∃! w : G →ₗ[K] G →ₗ[K] K,
        (∀ x, w x x = 0) ∧ Closed w ∧ ∀ x y, b x y = extBracket w x y)

def H3 : Prop := ∀ (K G : Type*) [Field K] [LieRing G] [LieAlgebra K G], (∀ (w v : G →ₗ[K] G →ₗ[K] K) (f : G →ₗ[K] K),
      (∀ x y, shear f (extBracket w x y) = extBracket v (shear f x) (shear f y)) ↔
      ∀ x y, v x y = w x y + f ⁅x,y⁆)

def H4 : Prop := ∀ (K G : Type*) [Field K] [LieRing G] [LieAlgebra K G], (∀ (w : G →ₗ[K] G →ₗ[K] K), (∀ x, w x x = 0) → Closed w →
      ¬ (¬ ∃ b, IsExtension b ∧ ∀ x y, b x y = extBracket w x y))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_314668.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_314668_R1
