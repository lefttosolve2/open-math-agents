import OMAStatements.S_mo_251138
import Mathlib

namespace OMA.Sol251138
open OMA.S_mo_251138

theorem idX (D : FiberDivX) : 2 * pairX D D =
    -(2 * D.a - (D.b 0 + D.b 1 + D.b 2 + D.b 3)) ^ 2 -
      ((D.b 0 - D.b 1) ^ 2 + (D.b 0 - D.b 2) ^ 2 + (D.b 0 - D.b 3) ^ 2 +
       (D.b 1 - D.b 2) ^ 2 + (D.b 1 - D.b 3) ^ 2 + (D.b 2 - D.b 3) ^ 2) := by
  simp only [pairX]; ring

end OMA.Sol251138

/-- Coordinate identities are `ring`/`omega`; `2·(D·D) = -(2a - Σb)² - Σ_{i<j}(b_i - b_j)²`
gives evenness, non-positivity and the equality case; the remaining pairings are `ring`. -/
theorem OMA.solution : type_of% @OMA.S_mo_251138.main := by
  open OMA.S_mo_251138 OMA.Sol251138 in
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u v; simp only [tauPlane, Prod.mk.injEq]; omega
  · intro u v; simp only [a1Quot, Prod.mk.injEq]; refine ⟨⟨by ring, by ring, by ring⟩, by ring⟩
  · intro u s
    refine ⟨by simp [blowupChart1, tauChart1, tauPlane], ?_, by simp [smoothQuot1, tauChart1]⟩
    simp only [tauChart1, Prod.mk.injEq, and_true]; omega
  · intro r v
    refine ⟨by simp [blowupChart2, tauChart2, tauPlane], ?_, by simp [smoothQuot2, tauChart2]⟩
    simp only [tauChart2, Prod.mk.injEq, true_and]; omega
  · intro D
    have h := idX D
    have hb : ∀ x : Int, 0 ≤ x ^ 2 := fun x => sq_nonneg x
    refine ⟨⟨-D.a ^ 2 + D.a * (D.b 0 + D.b 1 + D.b 2 + D.b 3) -
        (D.b 0 * D.b 0 + D.b 1 * D.b 1 + D.b 2 * D.b 2 + D.b 3 * D.b 3), by simp only [pairX]; ring⟩,
      ?_, ?_, ?_, ?_⟩
    · nlinarith [hb (2 * D.a - (D.b 0 + D.b 1 + D.b 2 + D.b 3)), hb (D.b 0 - D.b 1),
        hb (D.b 0 - D.b 2), hb (D.b 0 - D.b 3), hb (D.b 1 - D.b 2), hb (D.b 1 - D.b 3),
        hb (D.b 2 - D.b 3)]
    · intro h1
      have hq : pairX D D = 2 * (-D.a ^ 2 + D.a * (D.b 0 + D.b 1 + D.b 2 + D.b 3) -
        (D.b 0 * D.b 0 + D.b 1 * D.b 1 + D.b 2 * D.b 2 + D.b 3 * D.b 3)) := by
        simp only [pairX]; ring
      omega
    · constructor
      · intro h0
        rw [h0] at h
        have e1 : (2 * D.a - (D.b 0 + D.b 1 + D.b 2 + D.b 3)) ^ 2 = 0 := by
          nlinarith [hb (2 * D.a - (D.b 0 + D.b 1 + D.b 2 + D.b 3)), hb (D.b 0 - D.b 1),
            hb (D.b 0 - D.b 2), hb (D.b 0 - D.b 3), hb (D.b 1 - D.b 2), hb (D.b 1 - D.b 3),
            hb (D.b 2 - D.b 3)]
        have e2 : (D.b 0 - D.b 1) ^ 2 = 0 := by
          nlinarith [hb (2 * D.a - (D.b 0 + D.b 1 + D.b 2 + D.b 3)), hb (D.b 0 - D.b 1),
            hb (D.b 0 - D.b 2), hb (D.b 0 - D.b 3), hb (D.b 1 - D.b 2), hb (D.b 1 - D.b 3),
            hb (D.b 2 - D.b 3)]
        have e3 : (D.b 0 - D.b 2) ^ 2 = 0 := by
          nlinarith [hb (2 * D.a - (D.b 0 + D.b 1 + D.b 2 + D.b 3)), hb (D.b 0 - D.b 1),
            hb (D.b 0 - D.b 2), hb (D.b 0 - D.b 3), hb (D.b 1 - D.b 2), hb (D.b 1 - D.b 3),
            hb (D.b 2 - D.b 3)]
        have e4 : (D.b 0 - D.b 3) ^ 2 = 0 := by
          nlinarith [hb (2 * D.a - (D.b 0 + D.b 1 + D.b 2 + D.b 3)), hb (D.b 0 - D.b 1),
            hb (D.b 0 - D.b 2), hb (D.b 0 - D.b 3), hb (D.b 1 - D.b 2), hb (D.b 1 - D.b 3),
            hb (D.b 2 - D.b 3)]
        simp only [pow_eq_zero_iff (two_ne_zero), sub_eq_zero] at e1 e2 e3 e4
        omega
      · rintro ⟨h1, h2, h3, h4⟩
        simp only [pairX]; rw [h1, h2, h3, h4]; ring
    · simp only [pairX, fiberX]; ring
  · intro i; fin_cases i <;> simp [pairX, outerX]
  · intro D1 D2; simp only [pairY, pairX, pullDiv]; ring
  · intro D; simp only [pairY, fiberY]; ring
  · intro i; fin_cases i <;> simp [pairY, excY]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [pairY, excY]
