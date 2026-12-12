-- Upstream: statements/mo-251138.lean (declaration OMA.S_mo_251138.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_251138
import Mathlib

open OMA.S_mo_251138

theorem OMA.solution : type_of% @OMA.S_mo_251138.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [tauPlane, Prod.mk.injEq]
    constructor <;> intro h <;> omega
  · intro u v
    simp only [a1Quot, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring⟩, by ring⟩
  · intro u s
    refine ⟨?_, ?_, ?_⟩
    · simp [blowupChart1, tauChart1, tauPlane]
    · simp [tauChart1] <;> omega
    · simp [smoothQuot1, tauChart1]
  · intro r v
    refine ⟨?_, ?_, ?_⟩
    · simp [blowupChart2, tauChart2, tauPlane]
    · simp [tauChart2] <;> omega
    · simp [smoothQuot2, tauChart2]
  · intro D
    obtain ⟨a, b⟩ := D
    simp only [pairX, fiberX]
    have hs : (2 * b 0 - a) ^ 2 + (2 * b 1 - a) ^ 2 + (2 * b 2 - a) ^ 2 + (2 * b 3 - a) ^ 2 =
        -2 * ((-2) * a * a + a * (b 0 + b 1 + b 2 + b 3) + a * (b 0 + b 1 + b 2 + b 3) -
          2 * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 3 * b 3)) := by ring
    refine ⟨⟨-a * a + a * (b 0 + b 1 + b 2 + b 3) - (b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 3 * b 3),
      by ring⟩, ?_, ?_, ?_, by ring⟩
    · nlinarith [sq_nonneg (2 * b 0 - a), sq_nonneg (2 * b 1 - a), sq_nonneg (2 * b 2 - a),
        sq_nonneg (2 * b 3 - a)]
    · intro h
      have h2 : (-1 : ℤ) = 2 * (-a * a + a * (b 0 + b 1 + b 2 + b 3) -
          (b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 3 * b 3)) := by rw [← h]; ring
      generalize (-a * a + a * (b 0 + b 1 + b 2 + b 3) -
          (b 0 * b 0 + b 1 * b 1 + b 2 * b 2 + b 3 * b 3)) = q at h2
      omega
    · constructor
      · intro h
        rw [h] at hs
        have h0 : (2 * b 0 - a) ^ 2 = 0 := by
          nlinarith [sq_nonneg (2 * b 0 - a), sq_nonneg (2 * b 1 - a), sq_nonneg (2 * b 2 - a),
            sq_nonneg (2 * b 3 - a)]
        have h1 : (2 * b 1 - a) ^ 2 = 0 := by
          nlinarith [sq_nonneg (2 * b 0 - a), sq_nonneg (2 * b 1 - a), sq_nonneg (2 * b 2 - a),
            sq_nonneg (2 * b 3 - a)]
        have h2 : (2 * b 2 - a) ^ 2 = 0 := by
          nlinarith [sq_nonneg (2 * b 0 - a), sq_nonneg (2 * b 1 - a), sq_nonneg (2 * b 2 - a),
            sq_nonneg (2 * b 3 - a)]
        have h3 : (2 * b 3 - a) ^ 2 = 0 := by
          nlinarith [sq_nonneg (2 * b 0 - a), sq_nonneg (2 * b 1 - a), sq_nonneg (2 * b 2 - a),
            sq_nonneg (2 * b 3 - a)]
        simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h0 h1 h2 h3
        omega
      · rintro ⟨ha, h1, h2, h3⟩
        rw [ha, h1, h2, h3]
        ring
  · intro i
    fin_cases i <;> simp [pairX, outerX]
  · intro D1 D2
    simp only [pairY, pullDiv, pairX]
    ring
  · intro D
    simp only [pairY, fiberY]
    ring
  · intro i
    fin_cases i <;> simp [pairY, excY]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pairY, excY]
