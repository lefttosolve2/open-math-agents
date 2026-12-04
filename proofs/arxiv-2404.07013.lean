import OMAStatements.S_arxiv_2404_07013
import Mathlib

lemma OMA.aux_pow_diff (H T t s : ℝ) (hH : 0 < H) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (H ≤ 1 / 2 → |t ^ (2 * H) - s ^ (2 * H)| ≤ |t - s| ^ (2 * H)) ∧
    (1 / 2 < H → |t ^ (2 * H) - s ^ (2 * H)| ≤ 2 * H * T ^ (2 * H - 1) * |t - s|) := by
  have hp : 0 < 2 * H := by linarith
  have hmono : s ^ (2 * H) ≤ t ^ (2 * H) := Real.rpow_le_rpow hs hst hp.le
  have habs1 : |t ^ (2 * H) - s ^ (2 * H)| = t ^ (2 * H) - s ^ (2 * H) :=
    abs_of_nonneg (by linarith)
  have habs2 : |t - s| = t - s := abs_of_nonneg (by linarith)
  rw [habs1, habs2]
  refine ⟨fun hH1 => ?_, fun hH1 => ?_⟩
  · have h := Real.rpow_add_le_add_rpow hs (sub_nonneg.2 hst) hp.le (by linarith : 2 * H ≤ 1)
    rw [add_sub_cancel] at h
    linarith
  · have hp1 : 0 < 2 * H - 1 := by linarith
    have h := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le
      (f := fun x : ℝ => x ^ (2 * H)) (C := 2 * H * T ^ (2 * H - 1))
      (Real.continuous_rpow_const hp.le).continuousOn
      (Real.differentiable_rpow_const (by linarith)).differentiableOn
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [Real.deriv_rpow_const]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2.le hp1.le) hp.le)
      s ⟨hs, le_trans hst htT⟩ t ⟨le_trans hs hst, htT⟩ hst
    exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013.main := by
  intro H T t s hH ht hs
  rcases le_total s t with h | h
  · exact OMA.aux_pow_diff H T t s hH hs.1 h ht.2
  · have key := OMA.aux_pow_diff H T s t hH ht.1 h hs.2
    rw [abs_sub_comm (t ^ (2 * H)), abs_sub_comm t s]
    exact key
