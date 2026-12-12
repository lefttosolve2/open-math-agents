import OMAStatements.S_mo_475797
import Mathlib
open OMA.S_mo_475797

theorem OMA.S_mo_475797.Jconj (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N 0 0 + N 1 1 = 0) :
    JMat * conjMatrix N * JMatInv = -N.conjTranspose := by
  have hN' : N 1 1 = -N 0 0 := by linear_combination hN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, JMatInv, conjMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hN']

theorem OMA.S_mo_475797.cond (A : Sl2Laurent)
    (hX : A.X 0 0 + A.X 1 1 = 0) (hY : A.Y 0 0 + A.Y 1 1 = 0) (hZ : A.Z 0 0 + A.Z 1 1 = 0)
    (lam : ℂ) :
    JMat * conjMatrix (A.eval (antipodal lam)) * JMatInv =
      -((-lam) • A.X.conjTranspose + A.Y.conjTranspose + (-lam⁻¹) • A.Z.conjTranspose) := by
  have ht : (A.eval (antipodal lam)) 0 0 + (A.eval (antipodal lam)) 1 1 = 0 := by
    simp only [Sl2Laurent.eval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (antipodal lam)⁻¹ * hX + hY + antipodal lam * hZ
  rw [OMA.S_mo_475797.Jconj _ ht]
  have s1 : star (antipodal lam)⁻¹ = -lam := by simp [antipodal]
  have s2 : star (antipodal lam) = -lam⁻¹ := by simp [antipodal]
  rw [Sl2Laurent.eval, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, s1, s2]

set_option maxHeartbeats 2000000 in
/-- Everything is explicit algebra over ℂ: determinants of 2×2 matrices, solving the two quadrics
for β and δγ (the product of the four linear factors equals (C²−B²−α²)² − 4α²B²), conjugating by
diagonal gauges; the antipodal map is an involution, the reality conditions follow by comparing the
identity at λ = ±1, ±2 (J-conjugation of a traceless matrix is minus its conjugate transpose), and
the residue relations are the λ⁻² coefficients, extracted by Lagrange interpolation at λ = ±1, ±2, ±3. -/
theorem OMA.solution : type_of% @OMA.S_mo_475797.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro α β γ δ B C
    refine ⟨⟨?_, ?_, ?_⟩, fun hα => ⟨?_, ?_⟩⟩
    · simp [diagSl2, Matrix.det_fin_two]
      try ring
    · simp [sl2Matrix, Matrix.det_fin_two]
      try ring
    · simp [diagSl2, sl2Matrix, Matrix.det_fin_two]
      try ring
    · rintro ⟨E1, E2⟩
      refine ⟨?_, ?_⟩
      · rw [eq_div_iff (mul_ne_zero two_ne_zero hα)]
        linear_combination E2 - E1
      · rw [eq_div_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hα))]
        linear_combination 4 * α ^ 2 * E1 - (2 * α * β + C ^ 2 - B ^ 2 - α ^ 2) * (E2 - E1)
    · rintro ⟨hb, hd⟩
      refine ⟨?_, ?_⟩
      · rw [hb, hd]
        field_simp
        ring
      · rw [hb, hd]
        field_simp
        ring
  · intro α β γ δ u hu
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagGauge, diagSl2, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagGauge, sl2Matrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp
    · calc (u⁻¹ ^ 2 * δ) * (u ^ 2 * γ) = (u⁻¹ * u) ^ 2 * (δ * γ) := by ring
        _ = δ * γ := by rw [inv_mul_cancel₀ hu, one_pow, one_mul]
  · intro lam _
    simp [antipodal]
  · intro f
    constructor
    · intro h
      have a1 : antipodal 1 = -1 := by simp [antipodal]
      have am1 : antipodal (-1) = 1 := by simp [antipodal]
      have a2 : antipodal 2 = -(1 / 2) := by simp [antipodal, map_ofNat]
      have am2 : antipodal (-2) = 1 / 2 := by simp [antipodal, map_ofNat]
      have h1 : f.cNeg1 + f.c0 + f.c1 =
          -starRingEnd ℂ f.cNeg1 + starRingEnd ℂ f.c0 - starRingEnd ℂ f.c1 := by
        have := h 1 one_ne_zero
        rw [a1] at this
        simp [SimpleLaurent.eval] at this
        linear_combination this
      have hm1 : -f.cNeg1 + f.c0 - f.c1 =
          starRingEnd ℂ f.cNeg1 + starRingEnd ℂ f.c0 + starRingEnd ℂ f.c1 := by
        have := h (-1) (by norm_num)
        rw [am1] at this
        simp [SimpleLaurent.eval] at this
        linear_combination this
      have h2 : f.cNeg1 / 2 + f.c0 + 2 * f.c1 =
          -2 * starRingEnd ℂ f.cNeg1 + starRingEnd ℂ f.c0 - starRingEnd ℂ f.c1 / 2 := by
        have := h 2 (by norm_num)
        rw [a2] at this
        simp [SimpleLaurent.eval, map_ofNat] at this
        linear_combination this
      have hm2 : -f.cNeg1 / 2 + f.c0 - 2 * f.c1 =
          2 * starRingEnd ℂ f.cNeg1 + starRingEnd ℂ f.c0 + starRingEnd ℂ f.c1 / 2 := by
        have := h (-2) (by norm_num)
        rw [am2] at this
        simp [SimpleLaurent.eval, map_ofNat] at this
        linear_combination this
      exact ⟨by linear_combination (h2 - hm2) / 3 - (h1 - hm1) / 6,
        by linear_combination -(h1 + hm1) / 2⟩
    · rintro ⟨h1, h0⟩ lam hlam
      simp [SimpleLaurent.eval, antipodal, h1, h0]
      try ring
  · intro A hX hY hZ
    simp only [OMA.S_mo_475797.cond A hX hY hZ]
    constructor
    · intro h
      have c1 := h 1 one_ne_zero
      have cm1 := h (-1) (by norm_num)
      have c2 := h 2 (by norm_num)
      have cm2 := h (-2) (by norm_num)
      refine ⟨?_, ?_⟩
      · ext i j
        have e1 := congrFun (congrFun c1 i) j
        have em1 := congrFun (congrFun cm1 i) j
        have e2 := congrFun (congrFun c2 i) j
        have em2 := congrFun (congrFun cm2 i) j
        simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.conjTranspose_apply, Sl2Laurent.eval] at e1 em1 e2 em2 ⊢
        linear_combination (-(1 : ℂ) / 3) * (e2 - em2) + (1 / 6) * (e1 - em1)
      · ext i j
        have e1 := congrFun (congrFun c1 i) j
        have em1 := congrFun (congrFun cm1 i) j
        simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.conjTranspose_apply, Sl2Laurent.eval] at e1 em1 ⊢
        linear_combination (-(1 : ℂ) / 2) * (e1 + em1)
    · rintro ⟨hZ', hY'⟩ lam _
      have hYH : A.Y.conjTranspose = -A.Y := neg_eq_iff_eq_neg.mp hY'.symm
      rw [hZ', Matrix.conjTranspose_conjTranspose, hYH]
      ext i j
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Sl2Laurent.eval, Matrix.conjTranspose_apply, hZ']
      ring
  · intro α β γ δ B C hα h
    obtain ⟨p1, q1⟩ := h 1 one_ne_zero
    obtain ⟨pm1, qm1⟩ := h (-1) (by norm_num)
    obtain ⟨p2, q2⟩ := h 2 (by norm_num)
    obtain ⟨pm2, qm2⟩ := h (-2) (by norm_num)
    obtain ⟨p3, q3⟩ := h 3 (by norm_num)
    obtain ⟨pm3, qm3⟩ := h (-3) (by norm_num)
    simp only [SimpleLaurent.eval] at p1 q1 pm1 qm1 p2 q2 pm2 qm2 p3 q3 pm3 qm3
    have E1 : β.cNeg1 ^ 2 + δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 := by
      linear_combination (3 / 4 : ℂ) * (p1 + pm1) - (6 / 5 : ℂ) * (p2 + pm2) +
        (9 / 20 : ℂ) * (p3 + pm3)
    have E2 : (α.cNeg1 + β.cNeg1) ^ 2 + δ.cNeg1 * γ.cNeg1 = C.cNeg1 ^ 2 := by
      linear_combination (3 / 4 : ℂ) * (q1 + qm1) - (6 / 5 : ℂ) * (q2 + qm2) +
        (9 / 20 : ℂ) * (q3 + qm3)
    refine ⟨?_, by linear_combination E1⟩
    rw [eq_div_iff (mul_ne_zero two_ne_zero hα)]
    linear_combination E2 - E1
