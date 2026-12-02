import OMAStatements.S_arxiv_2504_14457
import Mathlib

namespace OMA.S_arxiv_2504_14457

private lemma part1 (H t : ℝ) (hH0 : 0 < H) (_hH1 : H < 1) (_ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) = t ^ (2 * H) / (2 * H) := by
  have hr : -1 < 2 * H - 1 := by linarith
  rw [integral_rpow (Or.inl hr)]
  have h2H : 2 * H - 1 + 1 = 2 * H := by ring
  rw [h2H, Real.zero_rpow (by linarith : 2 * H ≠ 0), sub_zero]

private lemma inner_integrable (H t s : ℝ) (hH0 : 1 / 2 < H) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume 0 t := by
  have hr : -1 < 2 * H - 2 := by linarith
  have hleft : IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume 0 s := by
    have hbase : IntervalIntegrable (fun u : ℝ => u ^ (2 * H - 2)) MeasureTheory.volume (s - 0) (s - s) :=
      intervalIntegral.intervalIntegrable_rpow' hr
    have hcomp : IntervalIntegrable (fun r : ℝ => (s - r) ^ (2 * H - 2)) MeasureTheory.volume 0 s := by
      simpa using hbase.comp_sub_left s
    refine hcomp.congr fun r hr' => ?_
    rw [Set.uIoc_of_le hs.1] at hr'
    simp only [abs_of_nonneg (sub_nonneg.2 hr'.2)]
  have hright : IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume s t := by
    have hbase : IntervalIntegrable (fun u : ℝ => u ^ (2 * H - 2)) MeasureTheory.volume (s - s) (t - s) :=
      intervalIntegral.intervalIntegrable_rpow' hr
    have hcomp : IntervalIntegrable (fun r : ℝ => (r - s) ^ (2 * H - 2)) MeasureTheory.volume s t := by
      simpa using hbase.comp_sub_right s
    refine hcomp.congr fun r hr' => ?_
    rw [Set.uIoc_of_le hs.2] at hr'
    simp only [abs_sub_comm s r, abs_of_nonneg (sub_nonneg.2 hr'.1.le)]
  exact hleft.trans hright

private lemma inner_right (H t s : ℝ) (hH0 : 1 / 2 < H) (_hs : s ≤ t) :
    ∫ r in s..t, (r - s) ^ (2 * H - 2) = (t - s) ^ (2 * H - 1) / (2 * H - 1) := by
  have hr : -1 < 2 * H - 2 := by linarith
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (2 * H - 2)) s, sub_self,
    integral_rpow (Or.inl hr)]
  have he : 2 * H - 2 + 1 = 2 * H - 1 := by ring
  rw [he, Real.zero_rpow (by linarith : 2 * H - 1 ≠ 0), sub_zero]

private lemma inner_total (H t s : ℝ) (hH0 : 1 / 2 < H) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2) =
      s ^ (2 * H - 1) / (2 * H - 1) + (t - s) ^ (2 * H - 1) / (2 * H - 1) := by
  have hr : -1 < 2 * H - 2 := by linarith
  have h1 : IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume 0 s :=
    (inner_integrable H t s hH0 hs).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hs.1 hs.2))
  have h2 : IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume s t :=
    (inner_integrable H t s hH0 hs).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hs.1 hs.2))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hleft_eq : ∫ r in (0 : ℝ)..s, |s - r| ^ (2 * H - 2) = s ^ (2 * H - 1) / (2 * H - 1) := by
    have hcongr : ∫ r in (0 : ℝ)..s, |s - r| ^ (2 * H - 2) = ∫ r in (0 : ℝ)..s, (s - r) ^ (2 * H - 2) := by
      refine intervalIntegral.integral_congr fun r hr' => ?_
      rw [Set.uIcc_of_le hs.1] at hr'
      rw [abs_of_nonneg (sub_nonneg.2 hr'.2)]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (2 * H - 2)) s,
      sub_self, sub_zero, integral_rpow (Or.inl hr)]
    have he : 2 * H - 2 + 1 = 2 * H - 1 := by ring
    rw [he, Real.zero_rpow (by linarith : 2 * H - 1 ≠ 0), sub_zero]
  have hright_eq : ∫ r in s..t, |s - r| ^ (2 * H - 2) = (t - s) ^ (2 * H - 1) / (2 * H - 1) := by
    have hcongr : ∫ r in s..t, |s - r| ^ (2 * H - 2) = ∫ r in s..t, (r - s) ^ (2 * H - 2) := by
      refine intervalIntegral.integral_congr fun r hr' => ?_
      rw [Set.uIcc_of_le hs.2] at hr'
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hr'.1)]
    rw [hcongr, inner_right H t s hH0 hs.2]
  rw [hleft_eq, hright_eq]

private lemma part2 (H t : ℝ) (hH0 : 1 / 2 < H) (hH1 : H < 1) (ht : 0 < t) :
    (∀ s ∈ Set.Icc (0 : ℝ) t,
      IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume 0 t) ∧
    (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2)) =
      2 * ∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2) ∧
    2 * (∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2)) =
      t ^ (2 * H) / (H * (2 * H - 1)) := by
  have hr1 : -1 < 2 * H - 1 := by linarith
  have hhalf_int : ∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2) =
      t ^ (2 * H) / (2 * H * (2 * H - 1)) := by
    have hcongr : ∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2) =
        ∫ s in (0 : ℝ)..t, (t - s) ^ (2 * H - 1) / (2 * H - 1) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.le] at hs
      exact inner_right H t s hH0 hs.2
    rw [hcongr, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (2 * H - 1)) t,
      sub_self, sub_zero, part1 H t (by linarith) hH1 ht, div_div]
  have hfull_int : ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2) =
      2 * (t ^ (2 * H) / (2 * H * (2 * H - 1))) := by
    have hcongr : ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2) =
        ∫ s in (0 : ℝ)..t, (s ^ (2 * H - 1) / (2 * H - 1) + (t - s) ^ (2 * H - 1) / (2 * H - 1)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.le] at hs
      exact inner_total H t s hH0 hs
    have hi1 : IntervalIntegrable (fun s : ℝ => s ^ (2 * H - 1) / (2 * H - 1)) MeasureTheory.volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' hr1).div_const _
    have hi2 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (2 * H - 1) / (2 * H - 1)) MeasureTheory.volume 0 t := by
      have hb : IntervalIntegrable (fun u : ℝ => u ^ (2 * H - 1)) MeasureTheory.volume (t - 0) (t - t) :=
        intervalIntegral.intervalIntegrable_rpow' hr1
      simpa using (hb.comp_sub_left t).div_const (2 * H - 1)
    rw [hcongr, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (2 * H - 1)) t,
      sub_self, sub_zero, part1 H t (by linarith) hH1 ht, div_div]
    ring
  refine ⟨fun s hs => inner_integrable H t s hH0 hs, ?_, ?_⟩
  · rw [hfull_int, hhalf_int]
  · rw [hhalf_int]
    have hHne : H ≠ 0 := by linarith
    have h2Hne : 2 * H - 1 ≠ 0 := by linarith
    field_simp [hHne, h2Hne]

end OMA.S_arxiv_2504_14457

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457.main :=
  ⟨OMA.S_arxiv_2504_14457.part1, OMA.S_arxiv_2504_14457.part2⟩
