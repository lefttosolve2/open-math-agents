import OMAStatements.S_mo_269605

-- Reduction mo-269605.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_269605_R1

open OMA.S_mo_269605

def H1 : Prop := (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Ω → ℝ), MemLp f 2 μ → ∀ m : ℕ, 0 < m →
      (∫ ω, sampleMean m f ω ∂Measure.pi (fun _ : Fin m => μ)) = ∫ x, f x ∂μ ∧
      variance (sampleMean m f) (Measure.pi (fun _ : Fin m => μ)) = variance f μ / m)

def H2 : Prop := (∀ n L, 1 < L →
      Function.Injective (vertex n L) ∧
      (body n L).extremePoints ℝ = Set.range (vertex n L) ∧
      (∀ i, ∑ t : Tag n, vertex n L t i = 0) ∧
      (∀ x ∈ body n L, -x ∈ body n L) ∧
      (∀ (T : Square n) (a : Vec n),
        (∀ v : Vec n, (∑ i, (v i)^2) ≤ 1 → a + T *ᵥ v ∈ body n L) →
        T ∈ admissible n L) ∧
      ∃ T, john n L T)

def H3 : Prop := (∀ n (factor : ℝ), 1 ≤ factor → ∃ L > 1, ∀ T S,
      john n L T → john n 2 S → factor * |S.det| < |T.det|)

def H4 : Prop := (∀ n m, Nat.card {ω : Fin m → Tag n // ∀ j, cubeTag (ω j)} =
      (2 ^ (n + 2)) ^ m ∧ Fintype.card (Fin m → Tag n) = (2 ^ (n + 2) + 2) ^ m ∧
      ∀ (L L' : ℝ) (ω : Fin m → Tag n), (∀ j, cubeTag (ω j)) →
        (fun j => vertex n L (ω j)) = fun j => vertex n L' (ω j))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_269605.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_269605_R1
