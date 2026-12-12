import OMAStatements.S_mo_425884
import Mathlib

namespace OMA.Sol425884
open OMA.S_mo_425884

theorem ident (d ω11 ω12 ω21 ω22 : Rat) (z m1 n1 n2 : Rat × Rat) :
    thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
          thetaExp d ω11 ω12 ω21 ω22 z n1 -
          thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
          2 * d * dot2 n2 m1 =
        d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1) := by
  simp only [thetaExp, latticeShift, bilin2, dot2]; ring

end OMA.Sol425884

/-- The cocycle defect is `d·(ω₁₂ - ω₂₁)·det(n₁, n₂)` by `ring`, vanishing identically iff
`ω₁₂ = ω₂₁`; dimension facts are powers; the theta coefficients are finite computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_425884.main := by
  open OMA.S_mo_425884 OMA.Sol425884 in
  refine ⟨⟨ident, ?_⟩, ⟨?_, ?_, by decide, by decide⟩, ?_, ?_⟩
  · intro d ω11 ω12 ω21 ω22 hd
    constructor
    · intro h
      have := h (0, 0) (0, 0) (1, 0) (0, 1)
      rw [ident] at this
      norm_num at this
      rcases this with h1 | h1
      · exact absurd h1 hd
      · linarith
    · intro h z m1 n1 n2
      rw [ident, h, sub_self, mul_zero, zero_mul]
  · intro g; simp [thetaDim]
  · intro d g hd hg
    simp only [thetaDim]
    calc 3 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ g := Nat.pow_le_pow_right (by omega) hg
  · intro ell sp g h
    have : (ell : Int) = sp + 1 := by linarith
    omega
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
