import OMAStatements.S_mo_269677

-- Reduction mo-269677.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_269677_R1

open OMA.S_mo_269677

def H1 : Prop := (∀ (f : ℝ → ℝ) (x y : ℝ),
      kantorovichDist f x y = Real.sqrt ((x - y) ^ 2 + (|f x| - |f y|) ^ 2))

def H2 : Prop := (∀ (f : ℝ → ℝ) (A : Set ℝ), A ⊆ Set.Icc (0 : ℝ) 1 →
      ((∀ x ∈ A, ∀ y ∈ A, kantorovichDist f x y ≤ |x - y|) ↔
        ∀ x ∈ A, ∀ y ∈ A, |f x| = |f y|))

def H3 : Prop := (∀ (f : ℝ → ℝ),
      (∃ A ⊆ Set.Icc (0 : ℝ) 1,
        MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ A) = 0 ∧
        ∀ x ∈ A, ∀ y ∈ A, kantorovichDist f x y ≤ |x - y|) ↔
      ∃ c : ℝ, MeasureTheory.volume {x ∈ Set.Icc (0 : ℝ) 1 | |f x| ≠ c} = 0)

def H4 : Prop := (∀ (f : ℝ → ℝ) (x y L : ℝ), 1 ≤ L →
      (kantorovichDist f x y ≤ L * |x - y| ↔
        |(|f x| - |f y|)| ≤ Real.sqrt (L ^ 2 - 1) * |x - y|)) ∧ (let f : ℝ → ℝ := Set.indicator (Set.Icc (1 / 2 : ℝ) 1) (fun _ => 1);
      ¬ ∃ (A : Set ℝ) (L : ℝ), A ⊆ Set.Icc (0 : ℝ) 1 ∧
        MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ A) = 0 ∧
        ∀ x ∈ A, ∀ y ∈ A, kantorovichDist f x y ≤ L * |x - y|)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_269677.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_269677_R1
