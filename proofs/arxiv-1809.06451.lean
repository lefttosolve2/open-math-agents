import OMAStatements.S_arxiv_1809_06451
import Mathlib

open OMA.S_arxiv_1809_06451 in
theorem OMA.key1809 (q k : ℝ) (hq : 3 ≤ q) (hk : q ≤ k) :
    target q k = (q - 1) * k ^ 2 / (q * (k ^ 2 - 2 * k + q - 1)) := by
  have hk0 : k ≠ 0 := by intro h; linarith
  have hq0 : q ≠ 0 := by intro h; linarith
  have hD : k ^ 2 - 2 * k + q - 1 ≠ 0 := by nlinarith
  have h1 : k - k / q = k * (q - 1) / q := by field_simp
  have h2 : k - (k - q + 1) / k - 1 = (k ^ 2 - 2 * k + q - 1) / k := by
    field_simp; ring
  unfold target
  rw [h1, h2, div_div_div_eq, div_eq_div_iff (mul_ne_zero hq0 hD) (mul_ne_zero hq0 hD)]
  ring

open OMA.S_arxiv_1809_06451 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := by
  intro q hq
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    rw [OMA.key1809 q a hq' ha, OMA.key1809 q b hq' hb,
      div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_pos (sub_pos.mpr hab) (by nlinarith : (0:ℝ) < a*(b-(q-1)) + b*(a-(q-1))),
      mul_pos (by linarith : (0:ℝ) < q) (by linarith : (0:ℝ) < q-1),
      mul_pos (mul_pos (sub_pos.mpr hab) (by nlinarith : (0:ℝ) < a*(b-(q-1)) + b*(a-(q-1))))
        (mul_pos (by linarith : (0:ℝ) < q) (by linarith : (0:ℝ) < q-1))]
  · rw [OMA.key1809 q q hq' le_rfl]
    have hq0 : (q : ℝ) ≠ 0 := by intro h; linarith
    have hE : (q : ℝ) ^ 2 - q - 1 ≠ 0 := by nlinarith
    have hD : (q : ℝ) ^ 2 - 2 * q + q - 1 ≠ 0 := by nlinarith
    rw [show (1:ℝ) + 1 / ((q:ℝ) ^ 2 - q - 1) = ((q:ℝ) ^ 2 - q) / ((q:ℝ) ^ 2 - q - 1) by
      rw [eq_div_iff hE, add_mul, div_mul_cancel₀ _ hE]; ring]
    rw [div_eq_div_iff (mul_ne_zero hq0 hD) hE]
    ring
