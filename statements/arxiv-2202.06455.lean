import Mathlib

/-!
# The small-parameter limit in the Izumi estimate

Ziquan Zhuang, *On boundedness of singularities and minimal log discrepancies
of Kollár components*, equation (3.3) in the proof of Lemma 3.4.
https://arxiv.org/abs/2202.06455

For a positive dimension n, S(c) is the normalized integral expression of
equation (3.2), defined for positive c. The quotient S(c)/c tends to one
as c tends to zero through positive values.
-/

namespace OMA.S_arxiv_2202_06455

open Filter Set MeasureTheory
open scoped Topology

noncomputable def S (n : ℕ) (c : ℝ) : ℝ :=
  1 - ((n : ℝ) + 1) * ∫ u in 0..c⁻¹, (1 - c * u)^n / (1 + u)^(n + 2)

theorem main : ∀ (n : ℕ) (_ : 0 < n),
    Tendsto (fun c : ℝ => S n c / c) (𝓝[>] 0) (𝓝 1) := by
  sorry

end OMA.S_arxiv_2202_06455
