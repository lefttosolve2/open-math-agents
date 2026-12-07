import OMAStatements.S_mo_428874

-- Reduction mo-428874.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_428874_R1

open OMA.S_mo_428874

def H1 : Prop := (∀ n : ℕ, ∃ h : ProjSymQuot n ≃ₜ WeightedProj n,
      ∀ v : { v : Fin (n + 1) → ℂ // v ≠ 0 },
        ∃ hv : esymmVec v.1 ≠ 0,
          h (toProjSymQuot v) = toWeightedProj ⟨esymmVec v.1, hv⟩)

def H2 : Prop := (∀ (n d : ℕ) (p : MvPolynomial (Fin (n + 1)) ℂ),
      MvPolynomial.IsWeightedHomogeneous (fun i : Fin (n + 1) => i.val + 1) p d ↔
        MvPolynomial.IsHomogeneous
          ((MvPolynomial.esymmAlgEquiv (Fin (n + 1)) ℂ (Fintype.card_fin (n + 1)) p).val) d)

def H3 : Prop := (∀ n : ℕ,
      Continuous (fun p : (Fin n → ℂˣ) × WeightedProj n => p.1 • p.2) ∧
      Topology.IsOpenEmbedding (fun t : Fin n → ℂˣ => t • weightedBasepoint n) ∧
      DenseRange (fun t : Fin n → ℂˣ => t • weightedBasepoint n))

def H4 : Prop := Nonempty (ProjSymQuot 1 ≃ₜ ProjSpace 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_428874.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_428874_R1
