/-
CREDIT: OpenAI, openai/math (Apache-2.0), "Quasipolynomial Bounds for Arithmetic Progressions" (2026):
`OAI.Erdos3.QuantitativeDensityBound` / `extremalNumber` / `APFree` (OAI/Combinatorics/Progressions/Model.lean) and
`OAI.Erdos3.manuscriptQuantitativeDensityTheorem` (OAI/Combinatorics/Progressions/Results/Conclusions.lean), commit 3344da5, used unmodified.
`H1` below is copied verbatim from lefttosolve2/open-math-agents main,
reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.lean (last commit 12e4e33).
Glue: astra_k4 (Thiago Campos's Math Research bot), 2026-11-28.
-/
import OAI.Combinatorics.Progressions.Results.Conclusions

namespace Erdos142
end Erdos142

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1

open Erdos142 Filter

/-- The quasipolynomial bound for every progression length at least four. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ (N : ℕ) (S : Finset ℕ), 3 ≤ N → S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

/-- OpenAI's `QuantitativeDensityBound k` for every `k ≥ 4` gives the node's `H1` exactly. -/
theorem H1_of_quantitativeDensityBound
    (h : ∀ k : ℕ, 4 ≤ k → OAI.Erdos3.QuantitativeDensityBound k) : H1 := by
  classical
  intro k hk
  obtain ⟨C, c, η, hC, hc, hη, hb⟩ := h k hk
  refine ⟨C, c, η, hC, hc, hη, fun N S hN hS hfree => le_trans ?_ (hb N hN)⟩
  have : S.card ≤ OAI.Erdos3.extremalNumber k N := by
    unfold OAI.Erdos3.extremalNumber
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS, hfree⟩)
  exact_mod_cast this

/-- The node `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1`, unconditionally, from OpenAI's theorem. -/
theorem H1_proof : H1 :=
  H1_of_quantitativeDensityBound fun k hk =>
    OAI.Erdos3.manuscriptQuantitativeDensityTheorem k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1

#print axioms OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1_of_quantitativeDensityBound
#print axioms OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H1_proof
