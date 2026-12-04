import OMAStatements.S_mo_448993
import Mathlib

/-!
Take `f = 0`. For the second part, suppose the two-element group carried a module structure over the
opposite of the ring of 2x2 matrices over `ZMod 2`. An element `c` with `c * c = 0` must kill `1`
(otherwise `c • 1 = 1` and then `0 = (c * c) • 1 = c • (c • 1) = 1`). The two off-diagonal matrix units
square to zero and the two products of one with the other add up to the identity, so
`1 = 1 • 1 = 0`, which is absurd.
-/

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, fun x y => by simp, ⟨fun m => ?_⟩⟩
  let : Module OMA.S_mo_448993.Aᵐᵒᵖ OMA.S_mo_448993.K := m
  have hv : ∀ v : OMA.S_mo_448993.K, v = 0 ∨ v = 1 := by decide
  have key : ∀ c : OMA.S_mo_448993.Aᵐᵒᵖ, c * c = 0 → c • (1 : OMA.S_mo_448993.K) = 0 := by
    intro c hc
    have h2 : c • (c • (1 : OMA.S_mo_448993.K)) = 0 := by rw [← mul_smul, hc, zero_smul]
    rcases hv (c • (1 : OMA.S_mo_448993.K)) with h | h
    · exact h
    · rw [h] at h2
      exact h2
  have ha := key (MulOpposite.op (!![0, 1; 0, 0] : OMA.S_mo_448993.A)) (by decide)
  have hb := key (MulOpposite.op (!![0, 0; 1, 0] : OMA.S_mo_448993.A)) (by decide)
  have hsum : MulOpposite.op (!![0, 1; 0, 0] : OMA.S_mo_448993.A) *
        MulOpposite.op (!![0, 0; 1, 0] : OMA.S_mo_448993.A) +
      MulOpposite.op (!![0, 0; 1, 0] : OMA.S_mo_448993.A) *
        MulOpposite.op (!![0, 1; 0, 0] : OMA.S_mo_448993.A) = 1 := by decide
  have h1 : (1 : OMA.S_mo_448993.K) = 0 := by
    calc (1 : OMA.S_mo_448993.K)
        = (1 : OMA.S_mo_448993.Aᵐᵒᵖ) • (1 : OMA.S_mo_448993.K) := (one_smul _ _).symm
      _ = 0 := by
        rw [← hsum, add_smul, mul_smul, mul_smul, hb, ha, smul_zero, smul_zero, add_zero]
  exact absurd h1 (by decide)
