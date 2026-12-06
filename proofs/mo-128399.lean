import OMAStatements.S_mo_128399
import Mathlib

open OMA.S_mo_128399


private lemma termBound (t b μ : ℝ) (ht : 0 ≤ t)
    (hs : t + b ≤ 1 := by linarith) :
    t / (1 + t - b) ≤ 1 / 2 - μ * (1 - t - b) +
      μ ^ 2 / 2 * ((1 - t - b) * (1 + t - b)) := by
  rcases eq_or_lt_of_le (show 0 ≤ 1 + t - b by linarith) with h | h
  · obtain rfl : t = 0 := by linarith
    obtain rfl : b = 1 := by linarith
    norm_num
  · rw [div_le_iff₀ h]
    nlinarith [mul_nonneg (show 0 ≤ 1 - t - b by linarith)
      (sq_nonneg (1 - μ * (1 + t - b)))]

private lemma edgeBound (t p q y : ℝ) (ht : 0 ≤ t)
    (hp : t ≤ p := by linarith)
    (hq : t ≤ q := by linarith)
    (hs : 1 + t - y = p + q := by linarith) :
    t / (1 + t - y) ≤ t * (1 / (4 * p)) + t * (1 / (4 * q)) := by
  rw [hs]
  rcases eq_or_lt_of_le ht with h | h
  · simp [← h]
  · have pp : 0 < p := by linarith
    have qq : 0 < q := by linarith
    have k : 1 / (p + q) ≤ 1 / (4 * p) + 1 / (4 * q) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (p - q)]
    calc
      t / (p + q) = t * (1 / (p + q)) := by ring
      _ ≤ t * (1 / (4 * p) + 1 / (4 * q)) := mul_le_mul_of_nonneg_left k ht
      _ = _ := by ring

private lemma vertexBound (d : ℝ) : d * (1 / (4 * d)) ≤ 1 / 4 := by
  rcases eq_or_ne d 0 with h | h
  · norm_num [h]
  · rw [show d * (1 / (4 * d)) = 1 / 4 by field_simp]

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_128399.main := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx hs
  all_goals
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
  · norm_num [f1]
    linarith [termBound _ (x 5) 1 h0, termBound _ (x 4) 1 h1,
      termBound _ (x 3) 1 h2, termBound _ (x 2) 1 h3,
      termBound _ (x 1) 1 h4, termBound _ (x 0) 1 h5]
  all_goals
    have h6 := hx 6
    have h7 := hx 7
    have h8 := hx 8
    have h9 := hx 9
  · have tri (i j k l : Fin 10) (h : x i + x j + x k + x l ≤ 1) :=
      termBound (x i + x j + x k) (x l) (5 / 6) (by linarith [hx i, hx j, hx k]) h
    have square (i j k l : Fin 10) := sq_nonneg (x i + x j + x k + x l - 2 / 5)
    norm_num [f2]
    simp only [add_assoc] at tri ⊢
    linarith [tri 0 1 2 9 (by linarith), tri 0 3 4 8 (by linarith),
      tri 1 3 5 7 (by linarith), tri 2 4 5 6 (by linarith),
      tri 0 6 7 5 (by linarith), tri 1 6 8 4 (by linarith),
      tri 2 7 8 3 (by linarith), tri 3 6 9 2 (by linarith),
      tri 4 7 9 1 (by linarith), tri 5 8 9 0 (by linarith),
      square 0 1 3 6, square 0 2 4 7, square 1 2 5 8, square 3 4 5 9, square 6 7 8 9]
  · let a := x 0 + x 1 + x 2 + x 3
    let b := x 0 + x 4 + x 5 + x 6
    let c := x 1 + x 4 + x 7 + x 8
    let d := x 2 + x 5 + x 7 + x 9
    let e := x 3 + x 6 + x 8 + x 9
    have ha : a = x 0 + x 1 + x 2 + x 3 := rfl
    have hb : b = x 0 + x 4 + x 5 + x 6 := rfl
    have hc : c = x 1 + x 4 + x 7 + x 8 := rfl
    have hd : d = x 2 + x 5 + x 7 + x 9 := rfl
    have he : e = x 3 + x 6 + x 8 + x 9 := rfl
    have t0 := edgeBound _ a b (x 7 + x 8 + x 9) h0
    have t1 := edgeBound _ a c (x 5 + x 6 + x 9) h1
    have t2 := edgeBound _ a d (x 4 + x 6 + x 8) h2
    have t3 := edgeBound _ a e (x 4 + x 5 + x 7) h3
    have t4 := edgeBound _ b c (x 2 + x 3 + x 9) h4
    have t5 := edgeBound _ b d (x 1 + x 3 + x 8) h5
    have t6 := edgeBound _ b e (x 1 + x 2 + x 7) h6
    have t7 := edgeBound _ c d (x 0 + x 3 + x 6) h7
    have t8 := edgeBound _ c e (x 0 + x 2 + x 5) h8
    have t9 := edgeBound _ d e (x 0 + x 1 + x 4) h9
    have va := vertexBound a
    have vb := vertexBound b
    have vc := vertexBound c
    have vd := vertexBound d
    have ve := vertexBound e
    simp only [ha, hb, hc, hd, he] at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 va vb vc vd ve
    norm_num [f3]
    linarith
