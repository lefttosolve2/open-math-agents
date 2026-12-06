import OMAStatements.S_arxiv_2012_05118
import Mathlib

namespace HarmX

lemma log_step {a : ℝ} (ha : 0 < a) : Real.log (1 + a⁻¹) ≤ (1 / a + 1 / (a + 1)) / 2 := by
  set t : ℝ := 1 / (2 * a + 1) with ht
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  have t2 : t ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (by positivity) t2).mul_left (2 * t)
  have hle := hasSum_le (fun k : ℕ => ?_) (Real.hasSum_log_one_add_inv ha) hg
  · refine hle.trans (le_of_eq ?_)
    have : (2 * a + 1) ≠ 0 := by linarith
    have h1 : 1 - t ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by rw [ht]; field_simp; ring
    rw [h1, ht]
    have : a + 1 ≠ 0 := by linarith
    field_simp
    ring
  · have hk : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have : t ^ (2 * k + 1) = t * (t ^ 2) ^ k := by rw [← pow_mul, pow_succ]; ring
    rw [this]
    have hp : 0 ≤ t * (t ^ 2) ^ k := by positivity
    nlinarith

lemma sum_bound (n : ℕ) (hn : 1 ≤ n) : ∀ d : ℕ,
    Real.log ((n : ℝ) + d) - Real.log n ≤
      (harmonic (n + d) : ℝ) - (harmonic n : ℝ) + 1 / (2 * (n : ℝ)) - 1 / (2 * ((n : ℝ) + d)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hk : (0 : ℝ) < n + d := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    have hs := log_step hk
    have hlog : Real.log ((n : ℝ) + (d + 1 : ℕ)) = Real.log ((n : ℝ) + d) + Real.log (1 + ((n:ℝ) + d)⁻¹) := by
      rw [← Real.log_mul hk.ne' (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    rw [hlog, show n + (d + 1) = (n + d) + 1 by ring, harmonic_succ]
    push_cast

    have e1 : (1 : ℝ) / ((n : ℝ) + d + 1) = ((n : ℝ) + d + 1)⁻¹ := one_div _
    have e2 : - (1 : ℝ) / (2 * ((n : ℝ) + (d + 1))) + 1 / (2 * ((n : ℝ) + d)) + ((n : ℝ) + d + 1)⁻¹
        = (1 / ((n : ℝ) + d) + 1 / ((n : ℝ) + d + 1)) / 2 := by
      field_simp
      ring
    have e3 : - (1 : ℝ) / (2 * ((n : ℝ) + (d + 1))) = - (1 / (2 * ((n : ℝ) + (d + 1)))) := by ring
    linarith

end HarmX

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05118.main := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    norm_num
  · simp only [h, iff_true, gt_iff_lt]
    have hb := HarmX.sum_bound n hn n
    have hx : (2 : ℝ) ≤ n := by exact_mod_cast h
    have hl : Real.log ((n : ℝ) + n) - Real.log n = Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    rw [hl, ← two_mul] at hb
    rw [harmonic_succ]
    push_cast
    set x : ℝ := (n : ℝ) with hxdef
    set a : ℝ := (harmonic (2 * n) : ℝ) - harmonic n
    set L := Real.log 2
    have hL := Real.log_two_gt_d9
    have hb' : x * L ≤ x * a + 1 / 4 := by
      have e : 1 / (2 * x) - 1 / (2 * (x + x)) = 1 / (4 * x) := by field_simp; ring
      have : L ≤ a + 1 / (4 * x) := by
        have := hb; simp only [a]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ x)
      have e2 : x * (a + 1 / (4 * x)) = x * a + 1 / 4 := by field_simp
      linarith
    have key : x * ((x - 1) * L) < x * ((x + 1) * (a - (x + 1)⁻¹)) := by
      have e3 : x * ((x + 1) * (a - (x + 1)⁻¹)) = (x + 1) * (x * a) - x := by
        field_simp
      rw [e3]
      have h4 := mul_le_mul_of_nonneg_left hb' (by linarith : (0:ℝ) ≤ x + 1)
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x - 2) (by norm_num at hL; linarith : (0:ℝ) ≤ L - 0.69)]
    have : (harmonic (2 * n) : ℝ) - (harmonic n + ((n : ℝ) + 1)⁻¹) = a - (x + 1)⁻¹ := by
      simp only [a, x]; ring
    rw [this]
    exact lt_of_mul_lt_mul_left key (by linarith)
