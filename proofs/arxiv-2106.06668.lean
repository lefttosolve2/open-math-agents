import OMAStatements.S_arxiv_2106_06668

namespace OMA.X_arxiv_2106_06668
open OMA.S_arxiv_2106_06668

lemma key (a a' b b' z q : ℝ) (h1 : a ^ 2 + b ^ 2 = 16 / 9) (h2 : a' ^ 2 + b' ^ 2 = 16 / 9)
    (ha : 2 + 2 * z ^ 2 ≤ a + a') (hb : q ≤ (b - b') ^ 2) (hq : 32 / 9 ≤ 4 * z ^ 2 + q / 2) :
    False := by
  have e1 : (a + a') ^ 2 ≤ 2 * (a ^ 2 + a' ^ 2) := by nlinarith [sq_nonneg (a - a')]
  have e2 : (b - b') ^ 2 ≤ 2 * (b ^ 2 + b' ^ 2) := by nlinarith [sq_nonneg (b + b')]
  have e3 : (2 + 2 * z ^ 2) ^ 2 ≤ (a + a') ^ 2 := by
    have : 0 ≤ 2 + 2 * z ^ 2 := by positivity
    nlinarith
  nlinarith [sq_nonneg z]

lemma sep (x j k : ℝ) (hd : 1 ≤ (j - k) ^ 2) : 2 ≤ (x + 2 * j) ^ 2 + (x + 2 * k) ^ 2 := by
  nlinarith [sq_nonneg (2 * x + 2 * j + 2 * k)]

lemma dsq {j k : ℤ} (h : j ≠ k) : 1 ≤ ((j : ℝ) - k) ^ 2 := by
  have : (1 : ℤ) ≤ (j - k) ^ 2 := by
    have : j - k ≠ 0 := sub_ne_zero.mpr h
    nlinarith [Int.one_le_abs this, sq_abs (j - k)]
  exact_mod_cast this

lemma w_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma plus_disj (j k : ℤ) (hjk : j ≠ k) : Disjoint (plusSphere j) (plusSphere k) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y, t, u⟩ hj hk
  simp only [plusSphere, Set.mem_setOf_eq] at hj hk
  obtain ⟨hu, hj⟩ := hj
  obtain ⟨-, hk⟩ := hk
  have hd := dsq hjk
  set w := 1 / Real.sqrt 3 with hw
  have hw2 : w ^ 2 = 1 / 3 := w_sq
  have r1 : 8 * (j : ℝ) / Real.sqrt 3 = 8 * j * w := by rw [hw]; ring
  have r2 : 8 * (k : ℝ) / Real.sqrt 3 = 8 * k * w := by rw [hw]; ring
  rw [r1] at hj; rw [r2] at hk
  apply key _ _ _ _ y ((8 * w + 4 * y) ^ 2) hj hk
  · nlinarith [sep x j k hd]
  · have : (t - 8 * j * w - 4 * j * y - (t - 8 * k * w - 4 * k * y)) ^ 2 =
        ((j : ℝ) - k) ^ 2 * (8 * w + 4 * y) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg (8 * w + 4 * y)]
  · nlinarith [sq_nonneg (3 * y + 4 * w)]

lemma minus_disj (j k : ℤ) (hjk : j ≠ k) : Disjoint (minusSphere j) (minusSphere k) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y, t, u⟩ hj hk
  simp only [minusSphere, Set.mem_setOf_eq] at hj hk
  obtain ⟨hu, hj⟩ := hj
  obtain ⟨-, hk⟩ := hk
  have hd := dsq hjk
  set w := 1 / Real.sqrt 3 with hw
  have hw2 : w ^ 2 = 1 / 3 := w_sq
  have r0 : 2 / Real.sqrt 3 = 2 * w := by rw [hw]; ring
  have r1 : 4 * x / Real.sqrt 3 = 4 * x * w := by rw [hw]; ring
  rw [r0, r1] at hj hk
  apply key _ _ _ _ (y + 2 * w) (16 * y ^ 2) hj hk
  · nlinarith [sep x j k hd]
  · have : (t - 4 * j * y + 4 * x * w - (t - 4 * k * y + 4 * x * w)) ^ 2 =
        ((j : ℝ) - k) ^ 2 * (16 * y ^ 2) := by ring
    rw [this]
    nlinarith [sq_nonneg y]
  · nlinarith [sq_nonneg (3 * y + 2 * w)]

end OMA.X_arxiv_2106_06668

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main :=
  ⟨fun j k h => OMA.X_arxiv_2106_06668.plus_disj j k h,
   fun j k h => OMA.X_arxiv_2106_06668.minus_disj j k h⟩
