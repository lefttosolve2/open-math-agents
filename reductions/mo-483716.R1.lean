import OMAStatements.S_mo_483716

-- Reduction mo-483716.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_483716_R1

open OMA.S_mo_483716

def H1 : Prop := ∀ (Z : RationalHomogeneousSpace) (S : ShortComplex Z.X.left.Modules) (hS : S.ShortExact), FiniteLocallyFree S.X₁ → FiniteLocallyFree S.X₂ → FiniteLocallyFree S.X₃ →
    ∀ (lin₁ : Linearization Z.action S.X₁) (lin₂ : Linearization Z.action S.X₂)
      (lin₃ : Linearization Z.action S.X₃),
    Equivariant lin₁ lin₂ S.f → Equivariant lin₂ lin₃ S.g →
    ∀ g : Point Z.G.X,
      cohomologyTranslate lin₁ g 0 0 = 0

def H2 : Prop := ∀ (Z : RationalHomogeneousSpace) (S : ShortComplex Z.X.left.Modules) (hS : S.ShortExact), ∀ n : ℕ,
      (∀ x : Cohomology S.X₁ n,
        cohomologyMap S.f n (cohomologyTranslate lin₁ g n x) =
          cohomologyTranslate lin₂ g n (cohomologyMap S.f n x))

def H3 : Prop := ∀ (Z : RationalHomogeneousSpace) (S : ShortComplex Z.X.left.Modules) (hS : S.ShortExact), (∀ x : Cohomology S.X₂ n,
        cohomologyMap S.g n (cohomologyTranslate lin₂ g n x) =
          cohomologyTranslate lin₃ g n (cohomologyMap S.g n x))

def H4 : Prop := ∀ (Z : RationalHomogeneousSpace) (S : ShortComplex Z.X.left.Modules) (hS : S.ShortExact), (∀ x : Cohomology S.X₃ n,
        connectingMap hS n (cohomologyTranslate lin₃ g n x) =
          cohomologyTranslate lin₁ g (n + 1) (connectingMap hS n x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_483716.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_483716_R1
