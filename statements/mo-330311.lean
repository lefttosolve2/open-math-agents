import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

/-! A nonzero separable real or complex Banach space requires continuum many closed
affine hyperplanes to cover it. In particular this holds for real ℓ².

Source: https://mathoverflow.net/questions/330311
-/

namespace OMA.S_mo_330311

open Cardinal TopologicalSpace

def covering (𝕜 E : Type) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop :=
  (∃ L : E →L[𝕜] 𝕜, L ≠ 0 ∧ ∀ x : E, ∃ c : 𝕜, L x = c) ∧
  (∀ (ι : Type) (L : ι → (E →L[𝕜] 𝕜)) (c : ι → 𝕜),
    (∀ i, L i ≠ 0) → (∀ x : E, ∃ i, L i x = c i) →
    𝔠 ≤ Cardinal.mk ι)

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SeparableSpace E] [Nontrivial E], covering ℝ E) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [SeparableSpace E] [Nontrivial E], covering ℂ E) := by sorry

end OMA.S_mo_330311
