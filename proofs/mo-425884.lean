import OMAStatements.S_mo_425884
import Mathlib

open OMA.S_mo_425884

namespace OMA.P_mo_425884

theorem defect (d ω11 ω12 ω21 ω22 : Rat) (z m1 n1 n2 : Rat × Rat) :
    thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
      thetaExp d ω11 ω12 ω21 ω22 z n1 -
      thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
      2 * d * dot2 n2 m1 =
    d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1) := by
  simp only [thetaExp, latticeShift, bilin2, dot2]
  ring

end OMA.P_mo_425884

open OMA.P_mo_425884

theorem OMA.solution : type_of% @OMA.S_mo_425884.main := by
  refine ⟨⟨defect, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro d ω11 ω12 ω21 ω22 hd
    constructor
    · intro h
      have hz := h (0, 0) (0, 0) (1, 0) (0, 1)
      rw [defect] at hz
      have hp : d * (ω12 - ω21) = 0 := by simpa using hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hd)
    · intro h z m1 n1 n2
      rw [defect, h, sub_self, mul_zero, zero_mul]
  · intro g
    simp [thetaDim]
  · intro d g hd hg
    have hbase : 1 ≤ d := by omega
    have hpow : d ^ 1 ≤ d ^ g := pow_le_pow_right' hbase hg
    exact hd.trans (by simpa [thetaDim] using hpow)
  · decide +kernel
  · decide +kernel
  · intro ell sp g h
    constructor
    · omega
    · constructor <;> omega
  · decide +kernel
