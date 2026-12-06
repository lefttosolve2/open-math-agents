import OMAStatements.S_mo_462639

-- Reduction mo-462639.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_462639_R1

open OMA.S_mo_462639

def H1 : Prop := (∀ f : ℝ → ℝ, UpperSemicontinuousOn f (Set.Icc 0 1) →
      IsStrictTransferUSCOn f (Set.Icc 0 1))

def H2 : Prop := (∃ f : ℝ → ℝ, IsStrictTransferUSCOn f (Set.Icc 0 1) ∧
      ¬ UpperSemicontinuousOn f (Set.Icc 0 1))

def H3 : Prop := (∀ f : ℝ → ℝ, IsStrictTransferUSCOn f (Set.Icc 0 1) →
      ∃ x ∈ Set.Icc (0 : ℝ) 1,
        (∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x) ∧ f x = sSup (f '' Set.Icc 0 1))

def H4 : Prop := (∀ f : ℝ → ℝ, (∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ f x) ↔
      IsWeakTransferUSCOn f (Set.Icc 0 1)) ∧ (∃ f : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x < 1) ∧
      IsBaireOneOn f (Set.Icc 0 1) ∧ IsQuasiContinuousOn f (Set.Icc 0 1) ∧
      IsCliquishOn f (Set.Icc 0 1) ∧
      sSup (f '' Set.Icc (0 : ℝ) 1) = 1 ∧ essSupOn f (Set.Icc 0 1) = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, f x < 1) ∧ (∀ f : ℝ → ℝ, UpperSemicontinuousOn f (Set.Icc 0 1) →
      IsEssUSCOn f (Set.Icc 0 1)) ∧ (∃ f : ℝ → ℝ, IsEssUSCOn f (Set.Icc 0 1) ∧
      ¬ UpperSemicontinuousOn f (Set.Icc 0 1)) ∧ (∀ f : ℝ → ℝ, (∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) →
      IsEssUSCOn f (Set.Icc 0 1) →
      ∃ x ∈ Set.Icc (0 : ℝ) 1, essSupOn f (Set.Icc 0 1) ≤ f x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_462639.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_462639_R1
