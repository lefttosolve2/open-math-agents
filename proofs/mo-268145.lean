import OMAStatements.S_mo_268145
open OMA.S_mo_268145

namespace MO268145
abbrev O := SplitOctonion
def cj (x : O) : O := (x.2.2.2, -x.2.1, -x.2.2.1, x.1)
def pol (x y : O) : ℝ := x.1 * y.2.2.2 + x.2.2.2 * y.1 - dot3 x.2.1 y.2.2.1 - dot3 y.2.1 x.2.2.1
def dl (x : O) : O := (x.2.2.2, -x.2.2.1, -x.2.1, x.1)

theorem I1 (w u v : O) : octMul (octMul w v) (cj u) + octMul (octMul w u) (cj v) = pol u v • w := by
  ext i <;> (try fin_cases i) <;> simp [octMul, cj, pol, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem I2 (w u v : O) : octMul (octMul w (cj v)) u + octMul (octMul w (cj u)) v = pol u v • w := by
  ext i <;> (try fin_cases i) <;> simp [octMul, cj, pol, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem I3 (w v : O) : octMul (cj w) (octMul w v) = octNorm w • v := by
  ext i <;> (try fin_cases i) <;> simp [octMul, cj, octNorm, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem I3r (w v : O) : octMul (octMul v (cj w)) w = octNorm w • v := by
  ext i <;> (try fin_cases i) <;> simp [octMul, cj, octNorm, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem I6 (w v : O) : octMul (octMul w v) (cj v) = octNorm v • w := by
  ext i <;> (try fin_cases i) <;> simp [octMul, cj, octNorm, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem I4 (a b v : O) : octMul a (octMul (cj b) v) + octMul b (octMul (cj a) v) = pol a b • v := by
  ext i <;> (try fin_cases i) <;> simp [octMul, cj, pol, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem I4r (a b v : O) : octMul (octMul v (cj b)) a + octMul (octMul v (cj a)) b = pol a b • v := by
  ext i <;> (try fin_cases i) <;> simp [octMul, cj, pol, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem I5 (a b : O) : octNorm (octMul a b) = octNorm a * octNorm b := by
  simp [octMul, octNorm, dot3, cross3, Matrix.vecHead, Matrix.vecTail]; ring
theorem I7 (a b : O) : cj (octMul a b) = octMul (cj b) (cj a) := by
  ext i <;> (try fin_cases i) <;> simp [octMul, cj, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem norm_add (u v : O) : octNorm (u + v) = octNorm u + octNorm v + pol u v := by
  simp [octNorm, pol, dot3]; ring
theorem norm_cj (u : O) : octNorm (cj u) = octNorm u := by
  simp [octNorm, cj, dot3]; ring
theorem mul_add' (w a b : O) : octMul w (a + b) = octMul w a + octMul w b := by
  ext i <;> (try fin_cases i) <;> simp [octMul, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem mul_smul' (w : O) (c : ℝ) (a : O) : octMul w (c • a) = c • octMul w a := by
  ext i <;> (try fin_cases i) <;> simp [octMul, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem add_mul' (w a b : O) : octMul (a + b) w = octMul a w + octMul b w := by
  ext i <;> (try fin_cases i) <;> simp [octMul, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem smul_mul' (w : O) (c : ℝ) (a : O) : octMul (c • a) w = c • octMul a w := by
  ext i <;> (try fin_cases i) <;> simp [octMul, dot3, cross3, Matrix.vecHead, Matrix.vecTail] <;> ring
theorem cj_add (a b : O) : cj (a + b) = cj a + cj b := by
  ext i <;> (try fin_cases i) <;> simp [cj] <;> ring
theorem cj_smul (c : ℝ) (a : O) : cj (c • a) = c • cj a := by
  ext i <;> (try fin_cases i) <;> simp [cj]
theorem cj_cj (a : O) : cj (cj a) = a := by
  ext i <;> (try fin_cases i) <;> simp [cj]
theorem cj_zero : cj (0 : O) = 0 := by
  ext i <;> (try fin_cases i) <;> simp [cj]
theorem mul_zero' (w : O) : octMul w 0 = 0 := by
  ext i <;> (try fin_cases i) <;> simp [octMul, dot3, cross3, Matrix.vecHead, Matrix.vecTail]
theorem zero_mul' (w : O) : octMul 0 w = 0 := by
  ext i <;> (try fin_cases i) <;> simp [octMul, dot3, cross3, Matrix.vecHead, Matrix.vecTail]
theorem pol_dl_pos (x : O) (hx : x ≠ 0) : 0 < pol x (dl x) := by
  have e : pol x (dl x) = x.1 ^ 2 + x.2.2.2 ^ 2 + (x.2.1 0 ^ 2 + x.2.1 1 ^ 2 + x.2.1 2 ^ 2)
      + (x.2.2.1 0 ^ 2 + x.2.2.1 1 ^ 2 + x.2.2.1 2 ^ 2) := by
    simp [pol, dl, dot3]; ring
  by_contra hneg
  apply hx
  rw [e] at hneg
  ext i <;> (try fin_cases i) <;> simp <;>
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.2.2, sq_nonneg (x.2.1 0), sq_nonneg (x.2.1 1),
      sq_nonneg (x.2.1 2), sq_nonneg (x.2.2.1 0), sq_nonneg (x.2.2.1 1), sq_nonneg (x.2.2.1 2)]
def Minors (x y : O) : Prop :=
  (x.1) * (y.2.1 0) = (x.2.1 0) * (y.1) ∧
  (x.1) * (y.2.1 1) = (x.2.1 1) * (y.1) ∧
  (x.1) * (y.2.1 2) = (x.2.1 2) * (y.1) ∧
  (x.1) * (y.2.2.1 0) = (x.2.2.1 0) * (y.1) ∧
  (x.1) * (y.2.2.1 1) = (x.2.2.1 1) * (y.1) ∧
  (x.1) * (y.2.2.1 2) = (x.2.2.1 2) * (y.1) ∧
  (x.1) * (y.2.2.2) = (x.2.2.2) * (y.1) ∧
  (x.2.1 0) * (y.2.1 1) = (x.2.1 1) * (y.2.1 0) ∧
  (x.2.1 0) * (y.2.1 2) = (x.2.1 2) * (y.2.1 0) ∧
  (x.2.1 0) * (y.2.2.1 0) = (x.2.2.1 0) * (y.2.1 0) ∧
  (x.2.1 0) * (y.2.2.1 1) = (x.2.2.1 1) * (y.2.1 0) ∧
  (x.2.1 0) * (y.2.2.1 2) = (x.2.2.1 2) * (y.2.1 0) ∧
  (x.2.1 0) * (y.2.2.2) = (x.2.2.2) * (y.2.1 0) ∧
  (x.2.1 1) * (y.2.1 2) = (x.2.1 2) * (y.2.1 1) ∧
  (x.2.1 1) * (y.2.2.1 0) = (x.2.2.1 0) * (y.2.1 1) ∧
  (x.2.1 1) * (y.2.2.1 1) = (x.2.2.1 1) * (y.2.1 1) ∧
  (x.2.1 1) * (y.2.2.1 2) = (x.2.2.1 2) * (y.2.1 1) ∧
  (x.2.1 1) * (y.2.2.2) = (x.2.2.2) * (y.2.1 1) ∧
  (x.2.1 2) * (y.2.2.1 0) = (x.2.2.1 0) * (y.2.1 2) ∧
  (x.2.1 2) * (y.2.2.1 1) = (x.2.2.1 1) * (y.2.1 2) ∧
  (x.2.1 2) * (y.2.2.1 2) = (x.2.2.1 2) * (y.2.1 2) ∧
  (x.2.1 2) * (y.2.2.2) = (x.2.2.2) * (y.2.1 2) ∧
  (x.2.2.1 0) * (y.2.2.1 1) = (x.2.2.1 1) * (y.2.2.1 0) ∧
  (x.2.2.1 0) * (y.2.2.1 2) = (x.2.2.1 2) * (y.2.2.1 0) ∧
  (x.2.2.1 0) * (y.2.2.2) = (x.2.2.2) * (y.2.2.1 0) ∧
  (x.2.2.1 1) * (y.2.2.1 2) = (x.2.2.1 2) * (y.2.2.1 1) ∧
  (x.2.2.1 1) * (y.2.2.2) = (x.2.2.2) * (y.2.2.1 1) ∧
  (x.2.2.1 2) * (y.2.2.2) = (x.2.2.2) * (y.2.2.1 2)
set_option maxHeartbeats 8000000 in
theorem minorsL (x y : O) (h1 : ∀ z : O, octMul (cj y) (octMul x z) = 0) (h2 : ∀ z : O, octMul (cj x) (octMul y z) = 0) : Minors x y := by
  have a0 := h1 (1, 0, 0, 0)
  have b0 := h2 (1, 0, 0, 0)
  have a1 := h1 (0, ![1,0,0], 0, 0)
  have b1 := h2 (0, ![1,0,0], 0, 0)
  have a2 := h1 (0, ![0,1,0], 0, 0)
  have b2 := h2 (0, ![0,1,0], 0, 0)
  have a3 := h1 (0, ![0,0,1], 0, 0)
  have b3 := h2 (0, ![0,0,1], 0, 0)
  have a4 := h1 (0, 0, ![1,0,0], 0)
  have b4 := h2 (0, 0, ![1,0,0], 0)
  have a5 := h1 (0, 0, ![0,1,0], 0)
  have b5 := h2 (0, 0, ![0,1,0], 0)
  have a6 := h1 (0, 0, ![0,0,1], 0)
  have b6 := h2 (0, 0, ![0,0,1], 0)
  have a7 := h1 (0, 0, 0, 1)
  have b7 := h2 (0, 0, 0, 1)
  simp [-mul_eq_zero, octMul, cj, dot3, cross3, Prod.ext_iff, funext_iff, Fin.forall_fin_succ, Matrix.vecHead, Matrix.vecTail] at a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
  casesm* _ ∧ _
  unfold Minors
  repeat' apply And.intro
  all_goals linarith
set_option maxHeartbeats 8000000 in
theorem minorsR (x y : O) (h1 : ∀ z : O, octMul (octMul z x) (cj y) = 0) (h2 : ∀ z : O, octMul (octMul z y) (cj x) = 0) : Minors x y := by
  have a0 := h1 (1, 0, 0, 0)
  have b0 := h2 (1, 0, 0, 0)
  have a1 := h1 (0, ![1,0,0], 0, 0)
  have b1 := h2 (0, ![1,0,0], 0, 0)
  have a2 := h1 (0, ![0,1,0], 0, 0)
  have b2 := h2 (0, ![0,1,0], 0, 0)
  have a3 := h1 (0, ![0,0,1], 0, 0)
  have b3 := h2 (0, ![0,0,1], 0, 0)
  have a4 := h1 (0, 0, ![1,0,0], 0)
  have b4 := h2 (0, 0, ![1,0,0], 0)
  have a5 := h1 (0, 0, ![0,1,0], 0)
  have b5 := h2 (0, 0, ![0,1,0], 0)
  have a6 := h1 (0, 0, ![0,0,1], 0)
  have b6 := h2 (0, 0, ![0,0,1], 0)
  have a7 := h1 (0, 0, 0, 1)
  have b7 := h2 (0, 0, 0, 1)
  simp [-mul_eq_zero, octMul, cj, dot3, cross3, Prod.ext_iff, funext_iff, Fin.forall_fin_succ, Matrix.vecHead, Matrix.vecTail] at a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
  casesm* _ ∧ _
  unfold Minors
  repeat' apply And.intro
  all_goals linarith
theorem prop_of_minors (x y : O) (hM : Minors x y) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ c : ℝ, c ≠ 0 ∧ y = c • x := by
  obtain ⟨m01, m02, m03, m04, m05, m06, m07, m12, m13, m14, m15, m16, m17, m23, m24, m25, m26, m27, m34, m35, m36, m37, m45, m46, m47, m56, m57, m67⟩ := hM
  have hs := pol_dl_pos x hx
  have e : pol x (dl x) = (x.1) ^ 2 + (x.2.1 0) ^ 2 + (x.2.1 1) ^ 2 + (x.2.1 2) ^ 2 + (x.2.2.1 0) ^ 2 + (x.2.2.1 1) ^ 2 + (x.2.2.1 2) ^ 2 + (x.2.2.2) ^ 2 := by
    simp [pol, dl, dot3]; ring
  rw [e] at hs
  have hne := hs.ne'
  have key : ∀ t : ℝ, t = ((x.1) * (y.1) + (x.2.1 0) * (y.2.1 0) + (x.2.1 1) * (y.2.1 1) + (x.2.1 2) * (y.2.1 2) + (x.2.2.1 0) * (y.2.2.1 0) + (x.2.2.1 1) * (y.2.2.1 1) + (x.2.2.1 2) * (y.2.2.1 2) + (x.2.2.2) * (y.2.2.2)) / ((x.1) ^ 2 + (x.2.1 0) ^ 2 + (x.2.1 1) ^ 2 + (x.2.1 2) ^ 2 + (x.2.2.1 0) ^ 2 + (x.2.2.1 1) ^ 2 + (x.2.2.1 2) ^ 2 + (x.2.2.2) ^ 2) → y = t • x := by
    intro t ht
    rw [eq_div_iff hne] at ht
    have c0 : (y.1) = t * (x.1) := by
      apply mul_left_cancel₀ hne
      linear_combination (-(x.1)) * ht + (-(x.2.1 0)) * m01 + (-(x.2.1 1)) * m02 + (-(x.2.1 2)) * m03 + (-(x.2.2.1 0)) * m04 + (-(x.2.2.1 1)) * m05 + (-(x.2.2.1 2)) * m06 + (-(x.2.2.2)) * m07
    have c1 : (y.2.1 0) = t * (x.2.1 0) := by
      apply mul_left_cancel₀ hne
      linear_combination (-(x.2.1 0)) * ht + (x.1) * m01 + (-(x.2.1 1)) * m12 + (-(x.2.1 2)) * m13 + (-(x.2.2.1 0)) * m14 + (-(x.2.2.1 1)) * m15 + (-(x.2.2.1 2)) * m16 + (-(x.2.2.2)) * m17
    have c2 : (y.2.1 1) = t * (x.2.1 1) := by
      apply mul_left_cancel₀ hne
      linear_combination (-(x.2.1 1)) * ht + (x.1) * m02 + (x.2.1 0) * m12 + (-(x.2.1 2)) * m23 + (-(x.2.2.1 0)) * m24 + (-(x.2.2.1 1)) * m25 + (-(x.2.2.1 2)) * m26 + (-(x.2.2.2)) * m27
    have c3 : (y.2.1 2) = t * (x.2.1 2) := by
      apply mul_left_cancel₀ hne
      linear_combination (-(x.2.1 2)) * ht + (x.1) * m03 + (x.2.1 0) * m13 + (x.2.1 1) * m23 + (-(x.2.2.1 0)) * m34 + (-(x.2.2.1 1)) * m35 + (-(x.2.2.1 2)) * m36 + (-(x.2.2.2)) * m37
    have c4 : (y.2.2.1 0) = t * (x.2.2.1 0) := by
      apply mul_left_cancel₀ hne
      linear_combination (-(x.2.2.1 0)) * ht + (x.1) * m04 + (x.2.1 0) * m14 + (x.2.1 1) * m24 + (x.2.1 2) * m34 + (-(x.2.2.1 1)) * m45 + (-(x.2.2.1 2)) * m46 + (-(x.2.2.2)) * m47
    have c5 : (y.2.2.1 1) = t * (x.2.2.1 1) := by
      apply mul_left_cancel₀ hne
      linear_combination (-(x.2.2.1 1)) * ht + (x.1) * m05 + (x.2.1 0) * m15 + (x.2.1 1) * m25 + (x.2.1 2) * m35 + (x.2.2.1 0) * m45 + (-(x.2.2.1 2)) * m56 + (-(x.2.2.2)) * m57
    have c6 : (y.2.2.1 2) = t * (x.2.2.1 2) := by
      apply mul_left_cancel₀ hne
      linear_combination (-(x.2.2.1 2)) * ht + (x.1) * m06 + (x.2.1 0) * m16 + (x.2.1 1) * m26 + (x.2.1 2) * m36 + (x.2.2.1 0) * m46 + (x.2.2.1 1) * m56 + (-(x.2.2.2)) * m67
    have c7 : (y.2.2.2) = t * (x.2.2.2) := by
      apply mul_left_cancel₀ hne
      linear_combination (-(x.2.2.2)) * ht + (x.1) * m07 + (x.2.1 0) * m17 + (x.2.1 1) * m27 + (x.2.1 2) * m37 + (x.2.2.1 0) * m47 + (x.2.2.1 1) * m57 + (x.2.2.1 2) * m67
    refine Prod.ext c0 (Prod.ext ?_ (Prod.ext ?_ c7))
    · funext i; fin_cases i
      · exact c1
      · exact c2
      · exact c3
    · funext i; fin_cases i
      · exact c4
      · exact c5
      · exact c6
  refine ⟨_, ?_, key _ rfl⟩
  intro h0
  apply hy
  have := key _ rfl
  rw [h0, zero_smul] at this
  exact this
set_option maxHeartbeats 8000000 in
theorem part2core (x y : O) (h1 : ∀ z : O, octMul (cj x) (octMul z y) = 0) (h2 : ∀ z : O, octMul (octMul x z) (cj y) = 0) (hx : x ≠ 0) : y = 0 := by
  have a0 := h1 (1, 0, 0, 0)
  have b0 := h2 (1, 0, 0, 0)
  have a1 := h1 (0, ![1,0,0], 0, 0)
  have b1 := h2 (0, ![1,0,0], 0, 0)
  have a2 := h1 (0, ![0,1,0], 0, 0)
  have b2 := h2 (0, ![0,1,0], 0, 0)
  have a3 := h1 (0, ![0,0,1], 0, 0)
  have b3 := h2 (0, ![0,0,1], 0, 0)
  have a4 := h1 (0, 0, ![1,0,0], 0)
  have b4 := h2 (0, 0, ![1,0,0], 0)
  have a5 := h1 (0, 0, ![0,1,0], 0)
  have b5 := h2 (0, 0, ![0,1,0], 0)
  have a6 := h1 (0, 0, ![0,0,1], 0)
  have b6 := h2 (0, 0, ![0,0,1], 0)
  have a7 := h1 (0, 0, 0, 1)
  have b7 := h2 (0, 0, 0, 1)
  simp [-mul_eq_zero, octMul, cj, dot3, cross3, Prod.ext_iff, funext_iff, Fin.forall_fin_succ, Matrix.vecHead, Matrix.vecTail] at a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
  casesm* _ ∧ _
  have hs := pol_dl_pos x hx
  have e : pol x (dl x) = (x.1) ^ 2 + (x.2.1 0) ^ 2 + (x.2.1 1) ^ 2 + (x.2.1 2) ^ 2 + (x.2.2.1 0) ^ 2 + (x.2.2.1 1) ^ 2 + (x.2.2.1 2) ^ 2 + (x.2.2.2) ^ 2 := by
    simp [pol, dl, dot3]; ring
  rw [e] at hs
  have hne := hs.ne'
  have p00 : (x.1) * (y.1) = 0 := by linarith
  have p10 : (x.2.1 0) * (y.1) = 0 := by linarith
  have p20 : (x.2.1 1) * (y.1) = 0 := by linarith
  have p30 : (x.2.1 2) * (y.1) = 0 := by linarith
  have p40 : (x.2.2.1 0) * (y.1) = 0 := by linarith
  have p50 : (x.2.2.1 1) * (y.1) = 0 := by linarith
  have p60 : (x.2.2.1 2) * (y.1) = 0 := by linarith
  have p70 : (x.2.2.2) * (y.1) = 0 := by linarith
  have c0 : (y.1) = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination (x.1) * p00 + (x.2.1 0) * p10 + (x.2.1 1) * p20 + (x.2.1 2) * p30 + (x.2.2.1 0) * p40 + (x.2.2.1 1) * p50 + (x.2.2.1 2) * p60 + (x.2.2.2) * p70
  have p01 : (x.1) * (y.2.1 0) = 0 := by linarith
  have p11 : (x.2.1 0) * (y.2.1 0) = 0 := by linarith
  have p21 : (x.2.1 1) * (y.2.1 0) = 0 := by linarith
  have p31 : (x.2.1 2) * (y.2.1 0) = 0 := by linarith
  have p41 : (x.2.2.1 0) * (y.2.1 0) = 0 := by linarith
  have p51 : (x.2.2.1 1) * (y.2.1 0) = 0 := by linarith
  have p61 : (x.2.2.1 2) * (y.2.1 0) = 0 := by linarith
  have p71 : (x.2.2.2) * (y.2.1 0) = 0 := by linarith
  have c1 : (y.2.1 0) = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination (x.1) * p01 + (x.2.1 0) * p11 + (x.2.1 1) * p21 + (x.2.1 2) * p31 + (x.2.2.1 0) * p41 + (x.2.2.1 1) * p51 + (x.2.2.1 2) * p61 + (x.2.2.2) * p71
  have p02 : (x.1) * (y.2.1 1) = 0 := by linarith
  have p12 : (x.2.1 0) * (y.2.1 1) = 0 := by linarith
  have p22 : (x.2.1 1) * (y.2.1 1) = 0 := by linarith
  have p32 : (x.2.1 2) * (y.2.1 1) = 0 := by linarith
  have p42 : (x.2.2.1 0) * (y.2.1 1) = 0 := by linarith
  have p52 : (x.2.2.1 1) * (y.2.1 1) = 0 := by linarith
  have p62 : (x.2.2.1 2) * (y.2.1 1) = 0 := by linarith
  have p72 : (x.2.2.2) * (y.2.1 1) = 0 := by linarith
  have c2 : (y.2.1 1) = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination (x.1) * p02 + (x.2.1 0) * p12 + (x.2.1 1) * p22 + (x.2.1 2) * p32 + (x.2.2.1 0) * p42 + (x.2.2.1 1) * p52 + (x.2.2.1 2) * p62 + (x.2.2.2) * p72
  have p03 : (x.1) * (y.2.1 2) = 0 := by linarith
  have p13 : (x.2.1 0) * (y.2.1 2) = 0 := by linarith
  have p23 : (x.2.1 1) * (y.2.1 2) = 0 := by linarith
  have p33 : (x.2.1 2) * (y.2.1 2) = 0 := by linarith
  have p43 : (x.2.2.1 0) * (y.2.1 2) = 0 := by linarith
  have p53 : (x.2.2.1 1) * (y.2.1 2) = 0 := by linarith
  have p63 : (x.2.2.1 2) * (y.2.1 2) = 0 := by linarith
  have p73 : (x.2.2.2) * (y.2.1 2) = 0 := by linarith
  have c3 : (y.2.1 2) = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination (x.1) * p03 + (x.2.1 0) * p13 + (x.2.1 1) * p23 + (x.2.1 2) * p33 + (x.2.2.1 0) * p43 + (x.2.2.1 1) * p53 + (x.2.2.1 2) * p63 + (x.2.2.2) * p73
  have p04 : (x.1) * (y.2.2.1 0) = 0 := by linarith
  have p14 : (x.2.1 0) * (y.2.2.1 0) = 0 := by linarith
  have p24 : (x.2.1 1) * (y.2.2.1 0) = 0 := by linarith
  have p34 : (x.2.1 2) * (y.2.2.1 0) = 0 := by linarith
  have p44 : (x.2.2.1 0) * (y.2.2.1 0) = 0 := by linarith
  have p54 : (x.2.2.1 1) * (y.2.2.1 0) = 0 := by linarith
  have p64 : (x.2.2.1 2) * (y.2.2.1 0) = 0 := by linarith
  have p74 : (x.2.2.2) * (y.2.2.1 0) = 0 := by linarith
  have c4 : (y.2.2.1 0) = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination (x.1) * p04 + (x.2.1 0) * p14 + (x.2.1 1) * p24 + (x.2.1 2) * p34 + (x.2.2.1 0) * p44 + (x.2.2.1 1) * p54 + (x.2.2.1 2) * p64 + (x.2.2.2) * p74
  have p05 : (x.1) * (y.2.2.1 1) = 0 := by linarith
  have p15 : (x.2.1 0) * (y.2.2.1 1) = 0 := by linarith
  have p25 : (x.2.1 1) * (y.2.2.1 1) = 0 := by linarith
  have p35 : (x.2.1 2) * (y.2.2.1 1) = 0 := by linarith
  have p45 : (x.2.2.1 0) * (y.2.2.1 1) = 0 := by linarith
  have p55 : (x.2.2.1 1) * (y.2.2.1 1) = 0 := by linarith
  have p65 : (x.2.2.1 2) * (y.2.2.1 1) = 0 := by linarith
  have p75 : (x.2.2.2) * (y.2.2.1 1) = 0 := by linarith
  have c5 : (y.2.2.1 1) = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination (x.1) * p05 + (x.2.1 0) * p15 + (x.2.1 1) * p25 + (x.2.1 2) * p35 + (x.2.2.1 0) * p45 + (x.2.2.1 1) * p55 + (x.2.2.1 2) * p65 + (x.2.2.2) * p75
  have p06 : (x.1) * (y.2.2.1 2) = 0 := by linarith
  have p16 : (x.2.1 0) * (y.2.2.1 2) = 0 := by linarith
  have p26 : (x.2.1 1) * (y.2.2.1 2) = 0 := by linarith
  have p36 : (x.2.1 2) * (y.2.2.1 2) = 0 := by linarith
  have p46 : (x.2.2.1 0) * (y.2.2.1 2) = 0 := by linarith
  have p56 : (x.2.2.1 1) * (y.2.2.1 2) = 0 := by linarith
  have p66 : (x.2.2.1 2) * (y.2.2.1 2) = 0 := by linarith
  have p76 : (x.2.2.2) * (y.2.2.1 2) = 0 := by linarith
  have c6 : (y.2.2.1 2) = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination (x.1) * p06 + (x.2.1 0) * p16 + (x.2.1 1) * p26 + (x.2.1 2) * p36 + (x.2.2.1 0) * p46 + (x.2.2.1 1) * p56 + (x.2.2.1 2) * p66 + (x.2.2.2) * p76
  have p07 : (x.1) * (y.2.2.2) = 0 := by linarith
  have p17 : (x.2.1 0) * (y.2.2.2) = 0 := by linarith
  have p27 : (x.2.1 1) * (y.2.2.2) = 0 := by linarith
  have p37 : (x.2.1 2) * (y.2.2.2) = 0 := by linarith
  have p47 : (x.2.2.1 0) * (y.2.2.2) = 0 := by linarith
  have p57 : (x.2.2.1 1) * (y.2.2.2) = 0 := by linarith
  have p67 : (x.2.2.1 2) * (y.2.2.2) = 0 := by linarith
  have p77 : (x.2.2.2) * (y.2.2.2) = 0 := by linarith
  have c7 : (y.2.2.2) = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination (x.1) * p07 + (x.2.1 0) * p17 + (x.2.1 1) * p27 + (x.2.1 2) * p37 + (x.2.2.1 0) * p47 + (x.2.2.1 1) * p57 + (x.2.2.1 2) * p67 + (x.2.2.2) * p77
  refine Prod.ext c0 (Prod.ext ?_ (Prod.ext ?_ c7))
  · funext i; fin_cases i
    · exact c1
    · exact c2
    · exact c3
  · funext i; fin_cases i
    · exact c4
    · exact c5
    · exact c6
def LA (w : O) : O →ₗ[ℝ] O where
  toFun := octMul w
  map_add' := mul_add' w
  map_smul' := fun c a => mul_smul' w c a
def LB (w : O) : O →ₗ[ℝ] O where
  toFun := fun v => octMul w (cj v)
  map_add' := fun a b => by rw [cj_add, mul_add']
  map_smul' := fun c a => by rw [cj_smul, mul_smul']; rfl
def RA (w : O) : O →ₗ[ℝ] O where
  toFun := fun v => octMul v w
  map_add' := fun a b => add_mul' w a b
  map_smul' := fun c a => smul_mul' w c a
theorem LA_apply (w v : O) : LA w v = octMul w v := rfl
theorem LB_apply (w v : O) : LB w v = octMul w (cj v) := rfl
theorem RA_apply (w v : O) : RA w v = octMul v w := rfl

def Goal (V : Submodule ℝ O) : Prop :=
  (∃ w : O, w ≠ 0 ∧ ∀ v ∈ V, octMul w v = 0) ∨ (∃ w : O, w ≠ 0 ∧ ∀ v ∈ V, octMul w (cj v) = 0)

theorem polV (V : Submodule ℝ O) (hV : ∀ v ∈ V, octNorm v = 0) :
    ∀ u ∈ V, ∀ v ∈ V, pol u v = 0 := by
  intro u hu v hv
  have h := norm_add u v
  rw [hV _ (V.add_mem hu hv), hV u hu, hV v hv] at h
  linarith

theorem stepA (V : Submodule ℝ O) (hV : ∀ v ∈ V, octNorm v = 0) (w : O)
    (h : ¬ ∀ v ∈ V, octMul w v = 0) :
    ∃ w' : O, w' ≠ 0 ∧ V ⊓ LinearMap.ker (LA w) < V ⊓ LinearMap.ker (LB w') := by
  push_neg at h
  obtain ⟨v, hv, hwv⟩ := h
  refine ⟨octMul w v, hwv, ?_⟩
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, v, ?_, ?_⟩
  · intro u hu
    rw [Submodule.mem_inf, LinearMap.mem_ker, LA_apply] at hu
    rw [Submodule.mem_inf, LinearMap.mem_ker, LB_apply]
    refine ⟨hu.1, ?_⟩
    have h1 := I1 w u v
    rw [hu.2, polV V hV u hu.1 v hv, zero_mul', zero_smul, add_zero] at h1
    exact h1
  · rw [Submodule.mem_inf, LinearMap.mem_ker, LB_apply]
    refine ⟨hv, ?_⟩
    rw [I6, hV v hv, zero_smul]
  · intro hmem
    rw [Submodule.mem_inf, LinearMap.mem_ker, LA_apply] at hmem
    exact hwv hmem.2

theorem stepB (V : Submodule ℝ O) (hV : ∀ v ∈ V, octNorm v = 0) (w : O)
    (h : ¬ ∀ v ∈ V, octMul w (cj v) = 0) :
    ∃ w' : O, w' ≠ 0 ∧ V ⊓ LinearMap.ker (LB w) < V ⊓ LinearMap.ker (LA w') := by
  push_neg at h
  obtain ⟨v, hv, hwv⟩ := h
  refine ⟨octMul w (cj v), hwv, ?_⟩
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, v, ?_, ?_⟩
  · intro u hu
    rw [Submodule.mem_inf, LinearMap.mem_ker, LB_apply] at hu
    rw [Submodule.mem_inf, LinearMap.mem_ker, LA_apply]
    refine ⟨hu.1, ?_⟩
    have h1 := I2 w u v
    rw [hu.2, polV V hV u hu.1 v hv, zero_mul', zero_smul, add_zero] at h1
    exact h1
  · rw [Submodule.mem_inf, LinearMap.mem_ker, LA_apply]
    refine ⟨hv, ?_⟩
    have h1 := I6 w (cj v)
    rw [cj_cj, norm_cj, hV v hv, zero_smul] at h1
    exact h1
  · intro hmem
    rw [Submodule.mem_inf, LinearMap.mem_ker, LB_apply] at hmem
    exact hwv hmem.2

theorem chain (V : Submodule ℝ O) (hV : ∀ v ∈ V, octNorm v = 0) :
    ∀ n : ℕ, ∀ w : O, w ≠ 0 →
      ((Module.finrank ℝ V ≤ Module.finrank ℝ ↥(V ⊓ LinearMap.ker (LA w)) + n → Goal V) ∧
       (Module.finrank ℝ V ≤ Module.finrank ℝ ↥(V ⊓ LinearMap.ker (LB w)) + n → Goal V)) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    constructor
    · intro hle
      by_cases h : ∀ v ∈ V, octMul w v = 0
      · exact Or.inl ⟨w, hw, h⟩
      · obtain ⟨w', hw', hlt⟩ := stepA V hV w h
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 : Module.finrank ℝ ↥(V ⊓ LinearMap.ker (LB w')) ≤ Module.finrank ℝ V :=
          Submodule.finrank_mono inf_le_left
        omega
    · intro hle
      by_cases h : ∀ v ∈ V, octMul w (cj v) = 0
      · exact Or.inr ⟨w, hw, h⟩
      · obtain ⟨w', hw', hlt⟩ := stepB V hV w h
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 : Module.finrank ℝ ↥(V ⊓ LinearMap.ker (LA w')) ≤ Module.finrank ℝ V :=
          Submodule.finrank_mono inf_le_left
        omega
  | succ n ih =>
    intro w hw
    constructor
    · intro hle
      by_cases h : ∀ v ∈ V, octMul w v = 0
      · exact Or.inl ⟨w, hw, h⟩
      · obtain ⟨w', hw', hlt⟩ := stepA V hV w h
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        exact (ih w' hw').2 (by omega)
    · intro hle
      by_cases h : ∀ v ∈ V, octMul w (cj v) = 0
      · exact Or.inr ⟨w, hw, h⟩
      · obtain ⟨w', hw', hlt⟩ := stepB V hV w h
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        exact (ih w' hw').1 (by omega)

theorem one_ne : ((1, 0, 0, 0) : O) ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp at this

theorem goal_of_iso (V : Submodule ℝ O) (hV : ∀ v ∈ V, octNorm v = 0) : Goal V :=
  (chain V hV (Module.finrank ℝ V) (1, 0, 0, 0) one_ne).1 (Nat.le_add_left _ _)

theorem exists_ne (V : Submodule ℝ O) (hV : IsMaxTotallyIsotropic V) : ∃ v ∈ V, v ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hbot : V = ⊥ := by
    rw [Submodule.eq_bot_iff]; exact hcon
  have hW := hV.2 (Submodule.span ℝ {((1, 0, 0, 0) : O)}) (by rw [hbot]; exact bot_le) (by
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [octNorm, dot3])
  have hmem : ((1, 0, 0, 0) : O) ∈ V := by
    rw [← hW]; exact Submodule.mem_span_singleton_self _
  exact one_ne (hcon _ hmem)

theorem cj_ne (w : O) (hw : w ≠ 0) : cj w ≠ 0 := by
  intro h
  apply hw
  rw [← cj_cj w, h, cj_zero]

theorem leftSet_eq (x : O) : ((LinearMap.range (LA x) : Submodule ℝ O) : Set O) = leftMulSet x := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
theorem rightSet_eq (x : O) : ((LinearMap.range (RA x) : Submodule ℝ O) : Set O) = rightMulSet x := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

theorem left_kill (x y : O) (hy : octNorm y = 0) (h : leftMulSet x = leftMulSet y) :
    ∀ z : O, octMul (cj y) (octMul x z) = 0 := by
  intro z
  have hz : octMul x z ∈ leftMulSet y := by rw [← h]; exact ⟨z, rfl⟩
  obtain ⟨z', hz'⟩ := hz
  rw [hz', I3, hy, zero_smul]
theorem right_kill (x y : O) (hy : octNorm y = 0) (h : rightMulSet x = rightMulSet y) :
    ∀ z : O, octMul (octMul z x) (cj y) = 0 := by
  intro z
  have hz : octMul z x ∈ rightMulSet y := by rw [← h]; exact ⟨z, rfl⟩
  obtain ⟨z', hz'⟩ := hz
  rw [hz', I6, hy, zero_smul]

theorem left_case (V : Submodule ℝ O) (hV : IsMaxTotallyIsotropic V) (w : O) (hw : w ≠ 0)
    (hk : ∀ v ∈ V, octMul w v = 0) :
    ∃ x : O, x ≠ 0 ∧ octNorm x = 0 ∧ (V : Set O) = leftMulSet x := by
  obtain ⟨v0, hv0, hv0ne⟩ := exists_ne V hV
  have hNw : octNorm w = 0 := by
    have h := I3 w v0
    rw [hk v0 hv0, mul_zero'] at h
    rcases smul_eq_zero.mp h.symm with h | h
    · exact h
    · exact absurd h hv0ne
  refine ⟨cj w, cj_ne w hw, by rw [norm_cj, hNw], ?_⟩
  have hle : V ≤ LinearMap.range (LA (cj w)) := by
    intro v hv
    have h := I4 (cj w) (dl (cj w)) v
    rw [cj_cj, hk v hv, mul_zero', add_zero] at h
    have hp := (pol_dl_pos (cj w) (cj_ne w hw)).ne'
    refine ⟨(pol (cj w) (dl (cj w)))⁻¹ • octMul (cj (dl (cj w))) v, ?_⟩
    rw [LA_apply, mul_smul', h, smul_smul, inv_mul_cancel₀ hp, one_smul]
  have hEq := hV.2 _ hle (by
    rintro _ ⟨y, rfl⟩
    rw [LA_apply, I5, norm_cj, hNw, zero_mul])
  rw [← leftSet_eq, hEq]

theorem right_case (V : Submodule ℝ O) (hV : IsMaxTotallyIsotropic V) (w : O) (hw : w ≠ 0)
    (hk : ∀ v ∈ V, octMul w (cj v) = 0) :
    ∃ x : O, x ≠ 0 ∧ octNorm x = 0 ∧ (V : Set O) = rightMulSet x := by
  obtain ⟨v0, hv0, hv0ne⟩ := exists_ne V hV
  have hk' : ∀ v ∈ V, octMul v (cj w) = 0 := by
    intro v hv
    have h := I7 w (cj v)
    rw [hk v hv, cj_zero, cj_cj] at h
    exact h.symm
  have hNw : octNorm w = 0 := by
    have h := I3r w v0
    rw [hk' v0 hv0, zero_mul'] at h
    rcases smul_eq_zero.mp h.symm with h | h
    · exact h
    · exact absurd h hv0ne
  refine ⟨w, hw, hNw, ?_⟩
  have hle : V ≤ LinearMap.range (RA w) := by
    intro v hv
    have h := I4r w (dl w) v
    rw [hk' v hv, zero_mul', add_zero] at h
    have hp := (pol_dl_pos w hw).ne'
    refine ⟨(pol w (dl w))⁻¹ • octMul v (cj (dl w)), ?_⟩
    rw [RA_apply, smul_mul', h, smul_smul, inv_mul_cancel₀ hp, one_smul]
  have hEq := hV.2 _ hle (by
    rintro _ ⟨y, rfl⟩
    rw [RA_apply, I5, hNw, mul_zero])
  rw [← rightSet_eq, hEq]

end MO268145

open MO268145 in
theorem OMA.solution : type_of% @OMA.S_mo_268145.main := by
  refine ⟨?_, ?_⟩
  · intro V hV
    rcases goal_of_iso V hV.1 with ⟨w, hw, hk⟩ | ⟨w, hw, hk⟩
    · obtain ⟨x, hx, hNx, hVx⟩ := left_case V hV w hw hk
      refine ⟨x, hx, hNx, Or.inl ⟨hVx, ?_⟩⟩
      intro y hy hNy hVy
      have hxy : leftMulSet x = leftMulSet y := by rw [← hVx, hVy]
      exact prop_of_minors x y (minorsL x y (left_kill x y hNy hxy) (left_kill y x hNx hxy.symm)) hx hy
    · obtain ⟨x, hx, hNx, hVx⟩ := right_case V hV w hw hk
      refine ⟨x, hx, hNx, Or.inr ⟨hVx, ?_⟩⟩
      intro y hy hNy hVy
      have hxy : rightMulSet x = rightMulSet y := by rw [← hVx, hVy]
      exact prop_of_minors x y (minorsR x y (right_kill x y hNy hxy) (right_kill y x hNx hxy.symm)) hx hy
  · intro x y hx hNx hy hNy hEq
    apply hy
    apply part2core x y _ _ hx
    · intro z
      have hz : octMul z y ∈ leftMulSet x := by rw [hEq]; exact ⟨z, rfl⟩
      obtain ⟨z', hz'⟩ := hz
      rw [hz', I3, hNx, zero_smul]
    · intro z
      have hz : octMul x z ∈ rightMulSet y := by rw [← hEq]; exact ⟨z, rfl⟩
      obtain ⟨z', hz'⟩ := hz
      rw [hz', I6, hNy, zero_smul]
