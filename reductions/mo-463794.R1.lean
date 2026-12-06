import OMAStatements.S_mo_463794

-- Reduction mo-463794.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_463794_R1

open OMA.S_mo_463794

def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], IsUltrametricDist (Cp p)

def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], ‖(1 : Cp p)‖ = 1

def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime], (∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
          [IsUltrametricDist M] [CompleteSpace M]
          (L : Type) [NormedRing L] [NormedAlgebra ℚ_[p] L]
          [IsUltrametricDist L] [CompleteSpace L],
        ‖(1 : L)‖ = 1 →
        (∀ m : M, tensorNorm (p := p) (m ⊗ₜ[ℚ_[p]] (1 : L)) = ‖m‖) ∧
        (∃ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L),
          letI := inst
          IsUltrametricDist (TensorProduct ℚ_[p] M L) ∧
          Nonempty (NormedSpace ℚ_[p] (TensorProduct ℚ_[p] M L)) ∧
          (∀ z : TensorProduct ℚ_[p] M L, ‖z‖ = tensorNorm (p := p) z) ∧
          (∀ x y : TensorProduct ℚ_[p] M L,
            dist x y = tensorNorm (p := p) (x - y))) ∧
        (∀ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M L),
          letI := inst
          (∀ x y : TensorProduct ℚ_[p] M L,
            dist x y = tensorNorm (p := p) (x - y)) →
          Isometry (fun m : M =>
            ((m ⊗ₜ[ℚ_[p]] (1 : L) : TensorProduct ℚ_[p] M L) :
              UniformSpace.Completion (TensorProduct ℚ_[p] M L)))))

def H4 : Prop := ∀ (p : ℕ) [Fact p.Prime], (∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℚ_[p] M]
          [IsUltrametricDist M] [CompleteSpace M],
        (∀ m : M, tensorNorm (p := p) (m ⊗ₜ[ℚ_[p]] (1 : Cp p)) = ‖m‖) ∧
        (∃ inst : SeminormedAddCommGroup (TensorProduct ℚ_[p] M (Cp p)),
          letI := inst
          IsUltrametricDist (TensorProduct ℚ_[p] M (Cp p)) ∧
          Nonempty (NormedSpace ℚ_[p] (TensorProduct ℚ_[p] M (Cp p))) ∧
          (∀ z : TensorProduct ℚ_[p] M (Cp p), ‖z‖ = tensorNorm (p := p) z) ∧
          (∀ x y : TensorProduct ℚ_[p] M (Cp p),
            dist x y = tensorNorm (p := p) (x - y)) ∧
          Isometry (fun m : M =>
            ((m ⊗ₜ[ℚ_[p]] (1 : Cp p) : TensorProduct ℚ_[p] M (Cp p)) :
              UniformSpace.Completion (TensorProduct ℚ_[p] M (Cp p))))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_463794.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_463794_R1
