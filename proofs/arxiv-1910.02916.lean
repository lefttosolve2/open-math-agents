import OMAStatements.S_arxiv_1910_02916
import Mathlib

namespace OMA.S_arxiv_1910_02916

/-- If the objective `v = 3a + 3t² + w` is at most `3`, then `3 * gain ≤ 6v + v²`. -/
lemma key_small (a t w : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hv : 3 * a + 3 * t ^ 2 + w ≤ 3) :
    3 * (6 * a + 3 * a ^ 2 + 4 * t ^ 3 + 3 * t ^ 4 + w ^ 2) ≤
      6 * (3 * a + 3 * t ^ 2 + w) + (3 * a + 3 * t ^ 2 + w) ^ 2 := by
  have ht1 : t ≤ 1 := by nlinarith
  have hw3 : w ≤ 3 := by nlinarith [sq_nonneg t]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr ht1),
    mul_nonneg hw (sub_nonneg.mpr hw3), mul_nonneg ha (mul_nonneg ht ht), mul_nonneg ha hw,
    mul_nonneg (mul_nonneg ht ht) hw, sq_nonneg t]

/-- If the objective `v = 3a + 3t² + w` is at least `3`, then `gain ≤ v²`. -/
lemma key_large (a t w : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hv : 3 ≤ 3 * a + 3 * t ^ 2 + w) :
    6 * a + 3 * a ^ 2 + 4 * t ^ 3 + 3 * t ^ 4 + w ^ 2 ≤ (3 * a + 3 * t ^ 2 + w) ^ 2 := by
  have h1 : 0 ≤ 12 * a + 6 * t ^ 2 + 6 * w - 4 * t := by
    rcases le_total t 1 with h | h
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hv), mul_nonneg ha hw, mul_nonneg (sq_nonneg t) h1]

/-- Every feasible value of the objective is at least the claimed minimum. -/
lemma lower (δ c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (hg : δ ≤ gain c1 c2 c3) :
    min (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) ≤ vol c1 c2 c3 := by
  unfold gain at hg
  unfold vol
  have h6 : c3 ^ 6 = (c3 ^ 3) ^ 2 := by ring
  have hw : 0 ≤ c3 ^ 3 := pow_nonneg h3 3
  have hv0 : 0 ≤ 3 * c1 + 3 * c2 ^ 2 + c3 ^ 3 := by positivity
  rcases le_total (3 * c1 + 3 * c2 ^ 2 + c3 ^ 3) 3 with hv | hv
  · have hk := key_small c1 c2 (c3 ^ 3) h1 h2 hw hv
    apply min_le_of_left_le
    have : Real.sqrt (9 + 3 * δ) ≤ 3 * c1 + 3 * c2 ^ 2 + c3 ^ 3 + 3 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith
      · nlinarith
    linarith
  · have hk := key_large c1 c2 (c3 ^ 3) h1 h2 hw hv
    apply min_le_of_right_le
    rw [Real.sqrt_le_iff]
    constructor
    · exact hv0
    · nlinarith

end OMA.S_arxiv_1910_02916

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  have hs0 : 0 ≤ Real.sqrt (9 + 3 * δ) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (9 + 3 * δ) ^ 2 = 9 + 3 * δ := Real.sq_sqrt (by linarith)
  have hs3 : 3 ≤ Real.sqrt (9 + 3 * δ) := by nlinarith
  have hc0 : 0 ≤ δ ^ ((1:ℝ) / 6) := Real.rpow_nonneg hδ.le _
  have hc6 : (δ ^ ((1:ℝ) / 6)) ^ 6 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  have hc3 : (δ ^ ((1:ℝ) / 6)) ^ 3 = Real.sqrt δ := by
    have e : ((δ ^ ((1:ℝ) / 6)) ^ 3) ^ 2 = (δ ^ ((1:ℝ) / 6)) ^ 6 := by ring
    have h := Real.sqrt_sq (pow_nonneg hc0 3)
    rw [e, hc6] at h
    exact h.symm
  have hg1 : δ ≤ OMA.S_arxiv_1910_02916.gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 := by
    unfold OMA.S_arxiv_1910_02916.gain
    nlinarith
  have hv1 : OMA.S_arxiv_1910_02916.vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 =
      Real.sqrt (9 + 3 * δ) - 3 := by
    unfold OMA.S_arxiv_1910_02916.vol
    ring
  have hg2 : δ ≤ OMA.S_arxiv_1910_02916.gain 0 0 (δ ^ ((1:ℝ) / 6)) := by
    unfold OMA.S_arxiv_1910_02916.gain
    rw [hc6]
    norm_num
  have hv2 : OMA.S_arxiv_1910_02916.vol 0 0 (δ ^ ((1:ℝ) / 6)) = Real.sqrt δ := by
    unfold OMA.S_arxiv_1910_02916.vol
    rw [hc3]
    norm_num
  refine ⟨?_, ⟨hg1, hv1⟩, ⟨hg2, hv2⟩⟩
  apply IsLeast.csInf_eq
  constructor
  · rcases le_total (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) with h | h
    · rw [min_eq_left h]
      exact ⟨(Real.sqrt (9 + 3 * δ) - 3) / 3, 0, 0, by linarith, le_refl _, le_refl _, hg1,
        hv1.symm⟩
    · rw [min_eq_right h]
      exact ⟨0, 0, δ ^ ((1:ℝ) / 6), le_refl _, le_refl _, hc0, hg2, hv2.symm⟩
  · rintro v ⟨c1, c2, c3, h1, h2, h3, hg, rfl⟩
    exact OMA.S_arxiv_1910_02916.lower δ c1 c2 c3 h1 h2 h3 hg
