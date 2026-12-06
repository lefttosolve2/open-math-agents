import OMAStatements.S_mo_382731

-- Reduction mo-382731.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_382731_R1

open OMA.S_mo_382731

def H1 : Prop := ∀ A B C D : EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ ![A, B, C, D] →
      ∠ B A C + ∠ C A D + ∠ D A B = Real.pi → ∠ A B C + ∠ C B D + ∠ D B A = Real.pi →
      ∠ A C B + ∠ B C D + ∠ D C A = Real.pi → ∠ A D B + ∠ B D C + ∠ C D A = Real.pi →
        dist A B = dist A C

def H2 : Prop := ∀ A B C D : EuclideanSpace ℝ (Fin 3), dist A B = dist A D

def H3 : Prop := ∀ A B C D : EuclideanSpace ℝ (Fin 3), dist A B = dist B C

def H4 : Prop := ∀ A B C D : EuclideanSpace ℝ (Fin 3), dist A B = dist B D ∧ dist A B = dist C D

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_382731.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_382731_R1
