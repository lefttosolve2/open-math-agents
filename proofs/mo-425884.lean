import OMAStatements.S_mo_425884
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_425884

theorem defect_eq (d ω11 ω12 ω21 ω22 : Rat) (z m1 n1 n2 : Rat × Rat) :
    thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
      thetaExp d ω11 ω12 ω21 ω22 z n1 -
      thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
      2 * d * dot2 n2 m1 =
    d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1) := by
  obtain ⟨z1, z2⟩ := z
  obtain ⟨a1, a2⟩ := m1
  obtain ⟨b1, b2⟩ := n1
  obtain ⟨c1, c2⟩ := n2
  simp only [thetaExp, latticeShift, bilin2, dot2]
  ring

theorem part1 :
    ((∀ d ω11 ω12 ω21 ω22 : Rat, ∀ z m1 n1 n2 : Rat × Rat,
        thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
          thetaExp d ω11 ω12 ω21 ω22 z n1 -
          thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
          2 * d * dot2 n2 m1 =
        d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1)) ∧
     (∀ d ω11 ω12 ω21 ω22 : Rat, d ≠ 0 →
        ((∀ z m1 n1 n2 : Rat × Rat,
          thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
            thetaExp d ω11 ω12 ω21 ω22 z n1 -
            thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
            2 * d * dot2 n2 m1 = 0) ↔ ω12 = ω21))) := by
  refine ⟨defect_eq, ?_⟩
  intro d ω11 ω12 ω21 ω22 hd
  constructor
  · intro h
    have h1 := h (0, 0) (0, 0) (1, 0) (0, 1)
    rw [defect_eq] at h1
    have h2 : d * (ω12 - ω21) = 0 := by simpa using h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hd
    · linarith
  · intro h z m1 n1 n2
    rw [defect_eq, h]
    ring

theorem part4 :
    (theta4Coeff 0 = 1 ∧
     theta4Coeff 1 = 8 * sumDivNot4 1 ∧
     theta4Coeff 2 = 8 * sumDivNot4 2 ∧
     theta4Coeff 3 = 8 * sumDivNot4 3 ∧
     theta4Coeff 4 = 8 * sumDivNot4 4 ∧
     theta4Coeff 5 = 8 * sumDivNot4 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem solution' :
    ((∀ d ω11 ω12 ω21 ω22 : Rat, ∀ z m1 n1 n2 : Rat × Rat,
        thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
          thetaExp d ω11 ω12 ω21 ω22 z n1 -
          thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
          2 * d * dot2 n2 m1 =
        d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1)) ∧
     (∀ d ω11 ω12 ω21 ω22 : Rat, d ≠ 0 →
        ((∀ z m1 n1 n2 : Rat × Rat,
          thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
            thetaExp d ω11 ω12 ω21 ω22 z n1 -
            thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
            2 * d * dot2 n2 m1 = 0) ↔ ω12 = ω21))) ∧
    ((∀ g : Nat, thetaDim 1 g = 1) ∧
     (∀ d g : Nat, 3 ≤ d → 1 ≤ g → 3 ≤ thetaDim d g) ∧
     thetaDim 3 1 - 1 = 2 ∧ thetaDim 3 2 - 1 = 8) ∧
    (∀ ell sp g : Nat,
      (ell : Int) - (sp : Int) = (g : Int) + 1 - (g : Int) →
      1 ≤ ell ∧ (ell = 1 ↔ sp = 0)) ∧
    (theta4Coeff 0 = 1 ∧
     theta4Coeff 1 = 8 * sumDivNot4 1 ∧
     theta4Coeff 2 = 8 * sumDivNot4 2 ∧
     theta4Coeff 3 = 8 * sumDivNot4 3 ∧
     theta4Coeff 4 = 8 * sumDivNot4 4 ∧
     theta4Coeff 5 = 8 * sumDivNot4 5) := by
  refine ⟨part1, ⟨?_, ?_, ?_, ?_⟩, ?_, part4⟩
  · intro g
    simp [thetaDim]
  · intro d g hd hg
    simp only [thetaDim]
    exact le_trans hd (Nat.le_self_pow (by omega) d)
  · decide
  · decide
  · intro ell sp g h
    omega

end OMA.S_mo_425884

theorem OMA.solution : type_of% @OMA.S_mo_425884.main := OMA.S_mo_425884.solution'
