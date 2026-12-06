import OMAStatements.S_mo_263026

-- Reduction mo-263026.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_263026_R1

open OMA.S_mo_263026

def H1 : Prop := -- 1. Exact Voronoi Kac's Lemma & Layer-Sum Identity for countable group actions
    (∀ (G : Type) [Group G] [Countable G] [DecidableEq G]
        (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (act : G → X → X), IsMPAction μ act →
        ∀ (F : ℕ → Finset G), IsExhausting F →
        ∀ (A : Set X), MeasurableSet A →
          (∫⁻ a in A, voronoiWeight act F A a ∂μ = μ (orbitSat act A)) ∧
          (∫⁻ a in A, voronoiWeight act F A a ∂μ ≤ 1) ∧
          (∑' n : ℕ, ∫⁻ a in A, voronoiLayer act F A n a ∂μ = μ (orbitSat act A)) ∧
          (IsErgodicAction μ act → 0 < μ A →
            ∫⁻ a in A, voronoiWeight act F A a ∂μ = 1))

def H2 : Prop := -- 2. Exact Recovery of Classical ℤ-Kac's Lemma
    (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (T : X ≃ᵐ X), MeasurePreserving T μ μ →
        ∀ (A : Set X), MeasurableSet A →
          (∀ x ∈ reachSet (zAction T) oneSidedBalls A,
            (nearestHits (zAction T) oneSidedBalls A x).card = 1) ∧
          (∀ k : ℕ, 1 ≤ k → ∀ a ∈ firstReturnSet T.symm A k,
            voronoiWeight (zAction T) oneSidedBalls A a = (k : ENNReal)) ∧
          (∫⁻ a in A, voronoiWeight (zAction T) oneSidedBalls A a ∂μ =
            ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k)) ∧
          (∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) =
            μ (⋃ n : ℕ, (T^[n]) ⁻¹' A)) ∧
          ((∀ E : Set X, MeasurableSet E → T ⁻¹' E = E → μ E = 0 ∨ μ E = 1) →
            0 < μ A →
            ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) = 1))

def H3 : Prop := -- 3. Følner L¹-Invariance & Infinite-Group Poincaré Recurrence
    (∀ (G : Type) [Group G] [Countable G] [DecidableEq G]
        (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (act : G → X → X), IsMPAction μ act →
        ∀ (A : Set X), MeasurableSet A →
          (∀ (K : Finset G), K.Nonempty → ∀ h : G,
            (∫ x, empAvg act K A x ∂μ = (μ A).toReal) ∧
            (∫ x, |empAvg act K A (act h x) - empAvg act K A x| ∂μ ≤
              ((symmDiff (K.image (· * h)) K).card : ℝ) / (K.card : ℝ))) ∧
          (∀ F : ℕ → Finset G, IsLeftFolnerSeq F →
            IsRightFolnerSeq (fun n => (F n).image (·⁻¹))) ∧
          (∀ F : ℕ → Finset G, IsRightFolnerSeq F → ∀ h : G,
            Tendsto
              (fun n => ∫ x, |empAvg act (F n) A (act h x) - empAvg act (F n) A x| ∂μ)
              atTop (nhds 0)) ∧
          (Infinite G → μ {a ∈ A | {g : G | act g a ∈ A}.Finite} = 0))

def H4 : Prop := -- 4. Finite Følner Window Ordered Kac Identity
    (∀ (G : Type) [Group G] [DecidableEq G]
        (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        (act : G → X → X), IsMPAction μ act →
        ∀ (K : Finset G) (m : ℕ) (e : Fin m ≃ K) (A : Set X), MeasurableSet A →
          (∫⁻ a in A, orderedFirstWeight act e A a ∂μ = μ (⋃ g ∈ K, act g ⁻¹' A)) ∧
          (μ (⋃ g ∈ K, act g ⁻¹' A) ≤ 1)) ∧ -- 5. Sharpness / Necessity of the Voronoi Multiplicity Splitting Factor on ZMod 2
    (IsProbabilityMeasure zmod2Uniform ∧
      IsMPAction zmod2Uniform zmod2Act ∧
      IsErgodicAction zmod2Uniform zmod2Act ∧
      IsExhausting symBalls ∧
      IsLeftFolnerSeq symBalls ∧
      (∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
        voronoiWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform = 1) ∧
      (∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
        naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform = 3 / 2) ∧
      ((1 : ENNReal) < ∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
        naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_263026.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_263026_R1
