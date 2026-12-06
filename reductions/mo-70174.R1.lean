import OMAStatements.S_mo_70174

-- Reduction mo-70174.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_70174_R1

open OMA.S_mo_70174

def H1 : Prop := ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (S : Set (Set X)) (T : Set (Set Y)), μ univ = ν univ → IsPiSystem S → IsPiSystem T →
    ‹MeasurableSpace X› = MeasurableSpace.generateFrom S →
    ‹MeasurableSpace Y› = MeasurableSpace.generateFrom T →
    ρ univ = μ univ → (∀ a ∈ S, ρ (Prod.fst ⁻¹' a) = μ a) →
    (∀ b ∈ T, ρ (Prod.snd ⁻¹' b) = ν b) →
    (∀ a, MeasurableSet a → ρ (Prod.fst ⁻¹' a) = μ a)

def H2 : Prop := ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (S : Set (Set X)) (T : Set (Set Y)), (∀ b, MeasurableSet b → ρ (Prod.snd ⁻¹' b) = ν b)

def H3 : Prop := ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (S : Set (Set X)) (T : Set (Set Y)), (∀ f : C(X, ℝ), ∫ z, f z.1 ∂ρ = ∫ x, f x ∂μ)

def H4 : Prop := ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (S : Set (Set X)) (T : Set (Set Y)), (∀ g : C(Y, ℝ), ∫ z, g z.2 ∂ρ = ∫ y, g y ∂ν)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_70174.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_70174_R1
