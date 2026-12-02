import OMAStatements.S_mo_356279
import Mathlib

-- Problem: fair bisectors of planar convex regions (MathOverflow 356279)
-- Upstream: formal-conjectures statements/mo-356279.lean (declaration OMA.S_mo_356279.main)
-- Witness: the 3-4-5 right triangle A = (0,0), B = (3,0), C = (0,4). Cutting at fractions u, v
-- along AB, AC removes area fraction u v and boundary fraction (3u + 4v)/12; these agree when
-- v = 3u/(12u - 4), and for u in (2/3, 1) the fraction t = u v = 3u^2/(12u - 4) is strictly
-- increasing, so u = 1 - 1/(i + 4) gives n distinct fractions.

namespace OMA.P356279

theorem t_inj {a b : ℝ} (ha : 2 / 3 < a) (hb : 2 / 3 < b)
    (h : a * (3 * a / (12 * a - 4)) = b * (3 * b / (12 * b - 4))) : a = b := by
  have ha' : 12 * a - 4 ≠ 0 := by intro e; linarith
  have hb' : 12 * b - 4 ≠ 0 := by intro e; linarith
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff ha' hb'] at h
  have key : (a - b) * (3 * a * b - a - b) = 0 := by linear_combination h / 12
  rcases mul_eq_zero.1 key with e | e
  · linarith
  · nlinarith [mul_pos (by linarith : (0:ℝ) < a - 2 / 3) (by linarith : (0:ℝ) < b - 2 / 3)]

end OMA.P356279

open OMA.P356279 OMA.S_mo_356279 in
theorem OMA.solution : type_of% @OMA.S_mo_356279.main := by
  refine ⟨(0, 0), (3, 0), (0, 4), by norm_num [area], fun n => ?_⟩
  have hu : ∀ i : Fin n, 3 / 4 ≤ 1 - 1 / ((i : ℝ) + 4) ∧ 1 - 1 / ((i : ℝ) + 4) < 1 := by
    intro i
    have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    constructor
    · rw [le_sub_comm, div_le_iff₀ (by linarith)]
      linarith
    · have : 0 < 1 / ((i : ℝ) + 4) := by positivity
      linarith
  refine ⟨fun i => (1 - 1 / ((i : ℝ) + 4)) *
      (3 * (1 - 1 / ((i : ℝ) + 4)) / (12 * (1 - 1 / ((i : ℝ) + 4)) - 4)), ?_, fun i => ?_⟩
  · intro i j h
    have e := t_inj (by linarith [(hu i).1]) (by linarith [(hu j).1]) h
    have e2 : (1 : ℝ) / ((i : ℝ) + 4) = 1 / ((j : ℝ) + 4) := by linarith
    have hi : (0 : ℝ) < (i : ℝ) + 4 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 4 := by positivity
    rw [div_eq_div_iff hi.ne' hj.ne'] at e2
    have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  · obtain ⟨h1, h2⟩ := hu i
    beta_reduce
    generalize 1 - 1 / ((i : ℝ) + 4) = w at h1 h2 ⊢
    have hd : 0 < 12 * w - 4 := by linarith
    have hv0 : 0 < 3 * w / (12 * w - 4) := by positivity
    have hv1 : 3 * w / (12 * w - 4) < 1 := by
      rw [div_lt_one hd]
      linarith
    have hvv : 3 * w / (12 * w - 4) * (12 * w - 4) = 3 * w := div_mul_cancel₀ _ hd.ne'
    generalize 3 * w / (12 * w - 4) = v at hv0 hv1 hvv ⊢
    refine ⟨by positivity, by nlinarith, w, v, by linarith, h2, hv0, hv1, ?_⟩
    have s5 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have s3 : Real.sqrt ((3 * w) ^ 2) = 3 * w := Real.sqrt_sq (by linarith)
    have s4 : Real.sqrt ((4 * v) ^ 2) = 4 * v := Real.sqrt_sq (by linarith)
    simp only [area, sideLength, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    norm_num
    refine ⟨?_, ?_⟩
    · simp only [abs_of_pos hv0, abs_of_pos (show (0 : ℝ) < w by linarith)]
      ring
    · have e3 : Real.sqrt (w ^ 2 * 9) = 3 * w := by rw [← s3]; ring_nf
      have e4 : Real.sqrt (v ^ 2 * 16) = 4 * v := by rw [← s4]; ring_nf
      have e16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have e9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)]
      linear_combination (-1 : ℝ) * hvv
