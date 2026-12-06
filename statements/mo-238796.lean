import Mathlib

/-!
# Dirichlet series decomposition of arbitrary function

Source: https://mathoverflow.net/questions/238796
Credit: @marcusbuffett

For a general function on a right half-plane, extract candidate coefficients
one at a time by taking limits along the real axis after subtracting the
previous terms. The extracted coefficients give a criterion for admitting an
absolutely convergent Dirichlet series on that half-plane. Index zero is
unused in the series.
-/

open Filter Topology

namespace OMA.S_mo_238796

noncomputable def seriesResidual (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n + 1 => fun s ↦
      seriesResidual f n s -
        limUnder atTop (fun x : ℝ ↦ (n + 1 : ℂ) ^ (x : ℂ) * seriesResidual f n x) /
          (n + 1 : ℂ) ^ s

noncomputable def coefficients (f : ℂ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => limUnder atTop (fun x : ℝ ↦ (n + 1 : ℂ) ^ (x : ℂ) * seriesResidual f n x)

theorem main : ∀ (f : ℂ → ℂ) (a : ℝ),
    (∃ c : ℕ → ℂ, ∀ s : ℂ, a < s.re → LSeriesHasSum c s (f s)) ↔
      ∀ s : ℂ, a < s.re → LSeriesHasSum (coefficients f) s (f s) := by
  sorry

end OMA.S_mo_238796
