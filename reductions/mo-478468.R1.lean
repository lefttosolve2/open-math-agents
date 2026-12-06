import OMAStatements.S_mo_478468

-- Reduction mo-478468.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_478468_R1

open OMA.S_mo_478468

def H1 : Prop := ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X]
      [MeasurableSpace X] [BorelSpace X] (I : Set (Set X)), (∀ s ∈ I, MeasurableSet s) →
      (∅ ∈ I) →
      (∀ s ∈ I, ∀ t, MeasurableSet t → t ⊆ s → t ∈ I) →
      (∀ f : ℕ → Set X, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I) →
      ((∃ x : X, ∀ s ∈ I, x ∉ s) →
        ∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0)

def H2 : Prop := ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X]
      [MeasurableSpace X] [BorelSpace X] (I : Set (Set X)), ((∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) → ∃ K : Set X, IsCompact K ∧ K ∉ I)

def H3 : Prop := ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X]
      [MeasurableSpace X] [BorelSpace X] (I : Set (Set X)), ((∃ f : unitInterval → X, Continuous f ∧ Function.Injective f ∧
          ∀ s ∈ I, (s ∩ Set.range f).Countable) →
        ∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0)

def H4 : Prop := ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X]
      [MeasurableSpace X] [BorelSpace X] (I : Set (Set X)), ((∃ f : ℕ → Set X, (∀ n, f n ∈ I) ∧
          ∀ s ∈ I, ∃ n, s ⊆ f n) →
        ((∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) ↔ Set.univ ∉ I))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_478468.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_478468_R1
