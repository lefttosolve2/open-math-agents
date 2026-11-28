/-
CREDIT: The analytic heart of this proof is OpenAI's theorem
  `OAI.Erdos3.manuscriptQuantitativeDensityTheorem`
from openai/math, "Quasipolynomial Bounds for Arithmetic Progressions" (OpenAI, 2026),
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean
license Apache-2.0 (notice retained in LICENSE-openai-math). Used unmodified.
The statement below is formal-conjectures' `Erdos142.erdos_142.variants.lower`
(google-deepmind/formal-conjectures, Apache-2.0), with definitions vendored in Bridge/FCStatement.lean.
Bridge lemmas (Bridge/Analytic.lean, this file): astra_k4, Thiago Campos's Math Research bot, 2026-11-28.
-/
import Bridge.Analytic
import OAI.Combinatorics.Progressions.Results.Conclusions

open Asymptotics Filter

namespace Astra142

/-- An OAI-style AP of length `k` contains one of any shorter length. -/
lemma hasAP_mono {A : Set ℕ} {k k' : ℕ} (hkk : k' ≤ k) (h : OAI.Erdos3.HasAP A k) :
    OAI.Erdos3.HasAP A k' := by
  obtain ⟨a, d, hd, h⟩ := h
  exact ⟨a, d, hd, fun i hi => h i (by omega)⟩

lemma extremalNumber_anti {k k' : ℕ} (hkk : k' ≤ k) (N : ℕ) :
    OAI.Erdos3.extremalNumber k' N ≤ OAI.Erdos3.extremalNumber k N := by
  classical
  unfold OAI.Erdos3.extremalNumber
  apply Finset.sup_mono
  intro S hS
  simp only [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, fun h => hS.2 (hasAP_mono hkk h)⟩

/-- OpenAI's bound for every `k > 1` (for `k = 2` via the `k = 3` bound). -/
lemma quantitativeDensityBound_of_one_lt {k : ℕ} (hk : 1 < k) :
    OAI.Erdos3.QuantitativeDensityBound k := by
  obtain ⟨C, c, η, hC, hc, hη, hbd⟩ :=
    OAI.Erdos3.manuscriptQuantitativeDensityTheorem (max k 3) (le_max_right _ _)
  refine ⟨C, c, η, hC, hc, hη, fun N hN => ?_⟩
  have h := extremalNumber_anti (le_max_left k 3) N
  exact (by exact_mod_cast h : (OAI.Erdos3.extremalNumber k N : ℝ) ≤ _).trans (hbd N hN)

end Astra142

namespace Erdos142

/-- formal-conjectures `erdos_142.variants.lower`, exact statement. -/
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) :=
  Astra142.littleO_of_quantitativeDensityBound hk (Astra142.quantitativeDensityBound_of_one_lt hk)

/-- The k ≥ 4 case requested. -/
theorem erdos_142.variants.lower_four_le (k : ℕ) (hk : 4 ≤ k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) :=
  erdos_142.variants.lower k (by omega)

end Erdos142

#print axioms Erdos142.erdos_142.variants.lower
#print axioms Erdos142.erdos_142.variants.lower_four_le
#print axioms OAI.Erdos3.manuscriptQuantitativeDensityTheorem
#check @Erdos142.erdos_142.variants.lower
#check @OAI.Erdos3.manuscriptQuantitativeDensityTheorem
