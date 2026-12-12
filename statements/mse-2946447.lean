import Mathlib

/-!
# sup(S − T) = sup S − inf T and inf(S − T) = inf S − sup T

The question: `S` and `T` are nonempty bounded sets of reals and `S − T = {s − t : s ∈ S, t ∈ T}`; show `sup(S − T) = sup S − inf T` and `inf(S − T) = inf S − sup T`. Both are proved as least-upper-bound and greatest-lower-bound statements.

Source: https://math.stackexchange.com/questions/2946447
-/

namespace OMA.S_mse_2946447

theorem main : ∀ S T : Set ℝ, S.Nonempty → T.Nonempty → BddAbove S → BddBelow S → BddAbove T → BddBelow T → sSup {x : ℝ | ∃ s ∈ S, ∃ t ∈ T, x = s - t} = sSup S - sInf T ∧ sInf {x : ℝ | ∃ s ∈ S, ∃ t ∈ T, x = s - t} = sInf S - sSup T := by
  sorry

end OMA.S_mse_2946447
