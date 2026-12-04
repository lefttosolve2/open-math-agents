import OMAStatements.S_arxiv_2202_09920
import Mathlib

open OMA.S_arxiv_2202_09920

namespace OMA.P_arxiv_2202_09920

theorem dist_eq' (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q = Real.sqrt ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  congr 1; ring

theorem sq_le_of_dist_le {d : ℝ} (P Q : EuclideanSpace ℝ (Fin 2)) (h : dist P Q ≤ d) :
    (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 ≤ d ^ 2 := by
  rw [dist_eq'] at h
  have h0 : 0 ≤ (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by positivity
  have := Real.sq_sqrt h0
  have := Real.sqrt_nonneg ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2)
  nlinarith

theorem shoelace (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadArea A B C D = |(C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)| / 2 := by
  unfold quadArea; congr 2; ring

theorem lagrange (p0 p1 q0 q1 : ℝ) :
    (p0 * q1 - p1 * q0) ^ 2 + (p0 * q0 + p1 * q1) ^ 2 = (p0 ^ 2 + p1 ^ 2) * (q0 ^ 2 + q1 ^ 2) := by
  ring

theorem eq_of_prod (P Q D2 : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPD : P ≤ D2) (hQD : Q ≤ D2)
    (h : P * Q = D2 * D2) : P = D2 ∧ Q = D2 := by
  rcases (hP.trans hPD).lt_or_eq with hD | hD
  · have h1 : D2 * D2 ≤ P * D2 := by rw [← h]; exact mul_le_mul_of_nonneg_left hQD hP
    have h2 : D2 * D2 ≤ D2 * Q := by rw [← h]; exact mul_le_mul_of_nonneg_right hPD hQ
    have h1' : D2 ≤ P := le_of_mul_le_mul_right h1 hD
    have h2' : D2 ≤ Q := le_of_mul_le_mul_left h2 hD
    exact ⟨le_antisymm hPD h1', le_antisymm hQD h2'⟩
  · subst hD; exact ⟨le_antisymm hPD hP, le_antisymm hQD hQ⟩

end OMA.P_arxiv_2202_09920

open OMA.P_arxiv_2202_09920 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_09920.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d A B C D h
    obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := h
    have hd : 0 ≤ d := le_trans dist_nonneg hAB
    have hp := sq_le_of_dist_le A C hAC
    have hq := sq_le_of_dist_le B D hBD
    rw [shoelace]
    have hL := lagrange (C 0 - A 0) (C 1 - A 1) (D 0 - B 0) (D 1 - B 1)
    have hX : ((C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)) ^ 2 ≤ (d ^ 2) ^ 2 := by
      have h1 : 0 ≤ (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by positivity
      have h2 : 0 ≤ (D 0 - B 0) ^ 2 + (D 1 - B 1) ^ 2 := by positivity
      nlinarith [sq_nonneg ((C 0 - A 0) * (D 0 - B 0) + (C 1 - A 1) * (D 1 - B 1)),
        mul_le_mul hp hq h2 (by positivity)]
    have := abs_le_of_sq_le_sq' hX (by positivity)
    have := abs_le.mpr this
    linarith
  · intro d hd
    have h1 : √((d / 2) ^ 2 + (d / 2) ^ 2) ≤ d := by
      rw [Real.sqrt_le_left]
      · nlinarith
      · exact hd.le
    have h2 : √((-(d / 2) - d / 2) ^ 2) = d := by
      rw [show -(d / 2) - d / 2 = -d by ring, neg_sq, Real.sqrt_sq hd.le]
    refine ⟨!₂[d / 2, 0], !₂[0, d / 2], !₂[-(d / 2), 0], !₂[0, -(d / 2)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [LeftTurn, DiamLe, quadArea, dist_eq']
    all_goals simp
    all_goals first
      | exact hd.ne'
      | exact ⟨h1, h2.le, h1, h2.le, h1⟩
      | exact h2
      | (rw [abs_of_pos (by positivity)]; ring)
  · intro d A B C D h harea
    obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := h
    have hd : 0 ≤ d := le_trans dist_nonneg hAB
    have hp := sq_le_of_dist_le A C hAC
    have hq := sq_le_of_dist_le B D hBD
    rw [shoelace] at harea
    have hL := lagrange (C 0 - A 0) (C 1 - A 1) (D 0 - B 0) (D 1 - B 1)
    set p0 := C 0 - A 0
    set p1 := C 1 - A 1
    set q0 := D 0 - B 0
    set q1 := D 1 - B 1
    have hX : (p0 * q1 - p1 * q0) ^ 2 = (d ^ 2) ^ 2 := by
      have : |p0 * q1 - p1 * q0| = d ^ 2 := by linarith
      rw [← sq_abs, this]
    have h1 : 0 ≤ p0 ^ 2 + p1 ^ 2 := by positivity
    have h2 : 0 ≤ q0 ^ 2 + q1 ^ 2 := by positivity
    have hprod : (p0 ^ 2 + p1 ^ 2) * (q0 ^ 2 + q1 ^ 2) ≤ d ^ 2 * d ^ 2 :=
      mul_le_mul hp hq h2 (by positivity)
    have hin : p0 * q0 + p1 * q1 = 0 := by
      have : (p0 * q0 + p1 * q1) ^ 2 ≤ 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
    have hPQ : (p0 ^ 2 + p1 ^ 2) * (q0 ^ 2 + q1 ^ 2) = d ^ 2 * d ^ 2 := by
      rw [← hL, hin, hX]; ring
    obtain ⟨hpe, hqe⟩ := eq_of_prod _ _ _ h1 h2 hp hq hPQ
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_eq', hpe, Real.sqrt_sq hd]
    · rw [dist_eq', hqe, Real.sqrt_sq hd]
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      linarith [hin]
