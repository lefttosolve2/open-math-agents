import OMAStatements.S_mo_288875

-- Reduction mo-288875.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_288875_R1

open OMA.S_mo_288875

def H1 : Prop := ∀ {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F]
    [MeasurableSpace (G F)] [BorelSpace (G F)]
    (K : Subgroup (G F)) (hK : Maximal (fun L : Subgroup (G F) => IsCompact (L : Set (G F))) K)
    (μ : Measure (G F)) [Measure.IsHaarMeasure μ]
    (R : Subring F) (A : Set R) (n : R) (hn : n ≠ 0), (heckeLevel K R (A := A) hn = ⋃ i : LeftIndex K R A hn, leftLevelPiece i)

def H2 : Prop := ∀ {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F]
    [MeasurableSpace (G F)] [BorelSpace (G F)]
    (K : Subgroup (G F)) (hK : Maximal (fun L : Subgroup (G F) => IsCompact (L : Set (G F))) K)
    (μ : Measure (G F)) [Measure.IsHaarMeasure μ]
    (R : Subring F) (A : Set R) (n : R) (hn : n ≠ 0), Pairwise (Disjoint on (leftLevelPiece : LeftIndex K R A hn → Set (G F)))

def H3 : Prop := ∀ {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F]
    [MeasurableSpace (G F)] [BorelSpace (G F)]
    (K : Subgroup (G F)) (hK : Maximal (fun L : Subgroup (G F) => IsCompact (L : Set (G F))) K)
    (μ : Measure (G F)) [Measure.IsHaarMeasure μ]
    (R : Subring F) (A : Set R) (n : R) (hn : n ≠ 0), (∀ g : G F, μ (op g • (K : Set (G F))) = μ (K : Set (G F)))

def H4 : Prop := ∀ {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F]
    [MeasurableSpace (G F)] [BorelSpace (G F)]
    (K : Subgroup (G F)) (hK : Maximal (fun L : Subgroup (G F) => IsCompact (L : Set (G F))) K)
    (μ : Measure (G F)) [Measure.IsHaarMeasure μ]
    (R : Subring F) (A : Set R) (n : R) (hn : n ≠ 0), ∀ lift : ∀ p : Factor A n, Residue p → R,
      (∀ p b, Ideal.Quotient.mk _ (lift p b) = b) →
      let r

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_288875.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_288875_R1
