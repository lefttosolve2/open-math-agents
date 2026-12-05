import OMAStatements.S_mo_273664
import Mathlib

/-!
Change of variables J = m + v, G = m - v (midpoint and half chord): the two conic equations
become the half sum and half difference, the chord length condition becomes |v|^2 = d^2/4,
and the two collinearity conditions are solved by Cramer's rule, giving X = meet A B J G.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273664.main := by
  intro a h b e f c d ⟨A1, A2⟩ ⟨B1, B2⟩ ⟨X1, X2⟩ _
  simp only [OMA.S_mo_273664.F, OMA.S_mo_273664.det, OMA.S_mo_273664.sub,
    OMA.S_mo_273664.meet, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨J1, J2⟩, ⟨G1, G2⟩, hJ, hG, hd, hD, h1, h2⟩
    dsimp only at hJ hG hd hD h1 h2
    have e1 : (J1 + G1) / 2 + (J1 - G1) / 2 = J1 := by ring
    have e2 : (J2 + G2) / 2 + (J2 - G2) / 2 = J2 := by ring
    have e3 : (J1 + G1) / 2 - (J1 - G1) / 2 = G1 := by ring
    have e4 : (J2 + G2) / 2 - (J2 - G2) / 2 = G2 := by ring
    refine ⟨((J1 + G1) / 2, (J2 + G2) / 2), ((J1 - G1) / 2, (J2 - G2) / 2),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · linear_combination hd / 4
    · linear_combination (1 / 2) * hJ - (1 / 2) * hG
    · linear_combination (1 / 2) * hJ + (1 / 2) * hG
    · rw [e1, e2, e3, e4]
      exact hD
    · rw [e1, e2, e3, e4, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hD]
      linear_combination (J1 - A1) * h2 - (G1 - B1) * h1
    · rw [e1, e2, e3, e4, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hD]
      linear_combination (J2 - A2) * h2 - (G2 - B2) * h1
  · rintro ⟨⟨m1, m2⟩, ⟨v1, v2⟩, hv, hl, hq, hD, hX1, hX2⟩
    dsimp only at hv hl hq hD hX1 hX2
    subst hX1 hX2
    refine ⟨(m1 + v1, m2 + v2), (m1 - v1, m2 - v2), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · linear_combination hq + hl
    · linear_combination hq - hl
    · linear_combination 4 * hv
    · exact hD
    · ring
    · linear_combination ((B1 - A1) * (m2 - v2 - B2) - (B2 - A2) * (m1 - v1 - B1)) *
        (mul_inv_cancel₀ hD)
