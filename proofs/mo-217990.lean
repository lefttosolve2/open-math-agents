import OMAStatements.S_mo_217990

namespace OMA.P_mo_217990

open OMA.S_mo_217990

theorem solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    dsimp only [flux3, fluxThreeHalves]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, if_pos (mul_nonneg hx hx), Real.sqrt_mul_self hx]
    · have hmul : x * |x| = -((-x) * (-x)) := by rw [abs_of_nonpos hx]; ring
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hnegx : 0 < -x := by
          have : x < 0 := lt_of_le_of_ne hx hx0
          linarith
        have hneg : x * |x| < 0 := by
          have : 0 < (-x) * (-x) := mul_pos hnegx hnegx
          linarith
        rw [if_neg (not_le.mpr hneg), hmul, neg_neg, Real.sqrt_mul_self hnegx.le]
        ring
  · intro y
    dsimp only [flux3, fluxThreeHalves]
    by_cases hy : 0 ≤ y
    · rw [if_pos hy, abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
    · rw [if_neg hy, abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-y)), neg_mul,
        Real.mul_self_sqrt (by linarith)]
      ring

end OMA.P_mo_217990

theorem OMA.solution : type_of% @OMA.S_mo_217990.main :=
  OMA.P_mo_217990.solution
