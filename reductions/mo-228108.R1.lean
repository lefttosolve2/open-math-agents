import OMAStatements.S_mo_228108

-- Reduction mo-228108.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_228108_R1

open OMA.S_mo_228108

def H1 : Prop := ∀ (N : ℕ), 0 < N →
      (∀ (g : RN N → ℝ),
        MemLp g 2 (volume.restrict (unitBall N)) →
        (∀ ε : ℝ, 0 < ε →
          ∃ u : RN N → ℝ, IsC0InfRad u ∧
            Real.sqrt (∫ x in unitBall N, |Δ u x - g x| ^ 2) < ε) →
        ∀ O : RN N ≃ₗᵢ[ℝ] RN N,
          (fun x => g (O x)) =ᵐ[volume.restrict (unitBall N)] g)

def H2 : Prop := ∀ (N : ℕ), (∃ (v : RN N → ℝ) (c : ℝ),
        IsC0Inf v ∧ 0 < c ∧
        ∀ u : RN N → ℝ, IsC0InfRad u → c ≤ laplacianNorm (u - v))

theorem main : H1 → H2 → type_of% @OMA.S_mo_228108.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_228108_R1
