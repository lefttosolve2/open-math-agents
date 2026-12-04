import OMAStatements.S_arxiv_2202_09920
import Mathlib

open OMA.S_arxiv_2202_09920


lemma dist2 (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q = Real.sqrt ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma dist2_le {P Q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (h : dist P Q ≤ d) :
    (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 ≤ d ^ 2 := by
  have hd : 0 ≤ d := le_trans dist_nonneg h
  rw [dist2] at h
  have := Real.sq_sqrt (show 0 ≤ (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 by positivity)
  nlinarith [Real.sqrt_nonneg ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2)]

lemma shoelace (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadArea A B C D = |(C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)| / 2 := by
  unfold quadArea; congr 2; ring

lemma inner2 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (C - A) (D - B) = (C 0 - A 0) * (D 0 - B 0) + (C 1 - A 1) * (D 1 - B 1) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma key4 : ∀ p q c t D : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ D → p ≤ D → q ≤ D → c ^ 2 + t ^ 2 = p * q → c ^ 2 = D ^ 2 →
    p = D ∧ q = D ∧ t = 0 := by
  intro p q c t D hp hq hD hpD hqD hl hcD
  have e1 : D ^ 2 ≤ p * q := by nlinarith [sq_nonneg t]
  have e2 : p * q ≤ p * D := mul_le_mul_of_nonneg_left hqD hp
  have e3 : p * q ≤ D * q := mul_le_mul_of_nonneg_right hpD hq
  have hpD' : p = D := by
    rcases eq_or_lt_of_le hD with h0 | h0
    · subst h0; linarith
    · nlinarith
  have hqD' : q = D := by
    rcases eq_or_lt_of_le hD with h0 | h0
    · subst h0; linarith
    · nlinarith
  refine ⟨hpD', hqD', ?_⟩
  subst hpD' hqD'
  have : t ^ 2 = 0 := by nlinarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

lemma sqle (x d : ℝ) (hd : 0 ≤ d) (h : x ≤ d ^ 2) : Real.sqrt x ≤ d := by
  calc Real.sqrt x ≤ Real.sqrt (d ^ 2) := Real.sqrt_le_sqrt h
    _ = d := Real.sqrt_sq hd

theorem X_main :
    (∀ (d : ℝ) (A B C D : EuclideanSpace ℝ (Fin 2)),
        DiamLe A B C D d → quadArea A B C D ≤ d ^ 2 / 2) ∧
    (∀ d : ℝ, 0 < d → ∃ A B C D : EuclideanSpace ℝ (Fin 2),
        LeftTurn A B C ∧ LeftTurn B C D ∧ LeftTurn C D A ∧ LeftTurn D A B ∧
        DiamLe A B C D d ∧ dist A C = d ∧ quadArea A B C D = d ^ 2 / 2) ∧
    (∀ (d : ℝ) (A B C D : EuclideanSpace ℝ (Fin 2)), DiamLe A B C D d →
        quadArea A B C D = d ^ 2 / 2 →
        dist A C = d ∧ dist B D = d ∧ inner ℝ (C - A) (D - B) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d A B C D h
    obtain ⟨-, hAC, -, -, hBD, -⟩ := h
    have h1 := dist2_le hAC
    have h2 := dist2_le hBD
    rw [shoelace]
    set u0 := C 0 - A 0; set u1 := C 1 - A 1; set v0 := D 0 - B 0; set v1 := D 1 - B 1
    have hu : u0 ^ 2 + u1 ^ 2 ≤ d ^ 2 := by simp only [u0, u1]; nlinarith [h1]
    have hv : v0 ^ 2 + v1 ^ 2 ≤ d ^ 2 := by simp only [v0, v1]; nlinarith [h2]
    have lag : (u0 * v1 - u1 * v0) ^ 2 + (u0 * v0 + u1 * v1) ^ 2 = (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
    have hsq : (u0 * v1 - u1 * v0) ^ 2 ≤ (d ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (u0 * v0 + u1 * v1), mul_le_mul hu hv (by positivity) (by positivity)]
    have : |u0 * v1 - u1 * v0| ≤ d ^ 2 := abs_le_of_sq_le_sq' hsq (by positivity) |>.2 |> fun h2 =>
      abs_le.mpr ⟨(abs_le_of_sq_le_sq' hsq (by positivity)).1, h2⟩
    linarith
  · intro d hd
    refine ⟨!₂[-d/2, 0], !₂[0, -d/2], !₂[d/2, 0], !₂[0, d/2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [LeftTurn, DiamLe, quadArea, dist2]
    all_goals norm_num
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · refine ⟨sqle _ _ hd.le (by nlinarith), sqle _ _ hd.le (by nlinarith), sqle _ _ hd.le (by nlinarith),
        sqle _ _ hd.le (by nlinarith), sqle _ _ hd.le (by nlinarith), sqle _ _ hd.le (by nlinarith)⟩
    · rw [show (-d / 2 - d / 2) ^ 2 = d ^ 2 by ring, Real.sqrt_sq hd.le]
    · rw [show -d / 2 * (-d / 2) + -(d / 2 * (-d / 2)) + d / 2 * (d / 2) + -(-d / 2 * (d / 2)) = d ^ 2 by ring]
      exact abs_of_pos (by positivity)
  · intro d A B C D h harea
    obtain ⟨hAB, hAC, -, -, hBD, -⟩ := h
    have hd : 0 ≤ d := le_trans dist_nonneg hAB
    have h1 := dist2_le hAC
    have h2 := dist2_le hBD
    rw [shoelace] at harea
    rw [inner2, dist2, dist2]
    set u0 := C 0 - A 0 with hu0; set u1 := C 1 - A 1 with hu1
    set v0 := D 0 - B 0 with hv0; set v1 := D 1 - B 1 with hv1
    have hu : u0 ^ 2 + u1 ^ 2 ≤ d ^ 2 := by simp only [u0, u1]; nlinarith [h1]
    have hv : v0 ^ 2 + v1 ^ 2 ≤ d ^ 2 := by simp only [v0, v1]; nlinarith [h2]
    have lag : (u0 * v1 - u1 * v0) ^ 2 + (u0 * v0 + u1 * v1) ^ 2 = (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
    have hc : (u0 * v1 - u1 * v0) ^ 2 = (d ^ 2) ^ 2 := by
      have : |u0 * v1 - u1 * v0| = d ^ 2 := by linarith
      rw [← sq_abs, this]
    have hp0 : 0 ≤ u0 ^ 2 + u1 ^ 2 := by positivity
    have hq0 : 0 ≤ v0 ^ 2 + v1 ^ 2 := by positivity
    obtain ⟨hp, hq, ht⟩ := key4 _ _ _ _ _ hp0 hq0 (sq_nonneg d) hu hv lag hc
    refine ⟨?_, ?_, ?_⟩
    · have : (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 = d ^ 2 := by rw [← hp]; ring
      rw [this, Real.sqrt_sq hd]
    · have : (B 0 - D 0) ^ 2 + (B 1 - D 1) ^ 2 = d ^ 2 := by rw [← hq]; ring
      rw [this, Real.sqrt_sq hd]
    · exact ht


theorem OMA.solution : type_of% @OMA.S_arxiv_2202_09920.main := X_main
