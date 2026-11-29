import OMAStatements.S_oeis_a008865
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_oeis_a008865.main := by
  intro n hn
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  constructor
  · dsimp [OMA.S_oeis_a008865.upperEndpointGap, OMA.S_oeis_a008865.a]
    rw [hsub]
    ring
  · have hdiff :
        OMA.S_oeis_a008865.upperEndpointGap (n + 1) - OMA.S_oeis_a008865.upperEndpointGap n =
          2 * (n : ℤ) - 1 := by
      dsimp [OMA.S_oeis_a008865.upperEndpointGap]
      ring
    omega
