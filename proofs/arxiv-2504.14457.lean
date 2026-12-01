import OMAStatements.S_arxiv_2504_14457
import Mathlib

open MeasureTheory Set intervalIntegral

namespace OMA.P_arxiv_2504_14457

lemma int_pow (b t : ℝ) (hb : 0 < b) (_ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, s ^ (b - 1) = t ^ b / b := by
  rw [integral_rpow (Or.inl (by linarith))]
  have : b - 1 + 1 = b := by ring
  rw [this, Real.zero_rpow hb.ne', sub_zero]

lemma ii_right (s t a : ℝ) (ha : -1 < a) :
    IntervalIntegrable (fun r : ℝ => (r - s) ^ a) volume s t := by
  have := (intervalIntegral.intervalIntegrable_rpow' ha (a := 0) (b := t - s)).comp_sub_right s
  simpa using this

lemma ii_left (s a : ℝ) (ha : -1 < a) :
    IntervalIntegrable (fun r : ℝ => (s - r) ^ a) volume 0 s := by
  have := (intervalIntegral.intervalIntegrable_rpow' ha (a := s) (b := 0)).comp_sub_left s
  simpa using this

lemma inner_right (s t b : ℝ) (hb : 0 < b) (hst : s ≤ t) :
    ∫ r in s..t, (r - s) ^ (b - 1) = (t - s) ^ b / b := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (b - 1)), sub_self]
  exact int_pow b (t - s) hb (by linarith)

lemma inner_left (s b : ℝ) (hb : 0 < b) (hs : 0 ≤ s) :
    ∫ r in (0:ℝ)..s, (s - r) ^ (b - 1) = s ^ b / b := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (b - 1)), sub_self, sub_zero]
  exact int_pow b s hb hs

lemma abs_left (s b : ℝ) (hs : 0 ≤ s) :
    EqOn (fun r : ℝ => |s - r| ^ (b - 1)) (fun r => (s - r) ^ (b - 1)) (uIcc 0 s) := by
  intro r hr
  rw [uIcc_of_le hs] at hr
  simp only
  rw [abs_of_nonneg (by linarith [hr.2])]

lemma abs_right (s t b : ℝ) (hst : s ≤ t) :
    EqOn (fun r : ℝ => |s - r| ^ (b - 1)) (fun r => (r - s) ^ (b - 1)) (uIcc s t) := by
  intro r hr
  rw [uIcc_of_le hst] at hr
  simp only
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]

lemma ii_abs (s t b : ℝ) (hb : 0 < b) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ => |s - r| ^ (b - 1)) volume 0 t := by
  have h1 : IntervalIntegrable (fun r : ℝ => |s - r| ^ (b - 1)) volume 0 s :=
    (ii_left s (b - 1) (by linarith)).congr (fun r hr => (abs_left s b hs (uIoc_subset_uIcc hr)).symm)
  have h2 : IntervalIntegrable (fun r : ℝ => |s - r| ^ (b - 1)) volume s t :=
    (ii_right s t (b - 1) (by linarith)).congr
      (fun r hr => (abs_right s t b hst (uIoc_subset_uIcc hr)).symm)
  exact h1.trans h2

lemma inner_abs (s t b : ℝ) (hb : 0 < b) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ r in (0:ℝ)..t, |s - r| ^ (b - 1) = (s ^ b + (t - s) ^ b) / b := by
  have h1 : IntervalIntegrable (fun r : ℝ => |s - r| ^ (b - 1)) volume 0 s :=
    (ii_left s (b - 1) (by linarith)).congr (fun r hr => (abs_left s b hs (uIoc_subset_uIcc hr)).symm)
  have h2 : IntervalIntegrable (fun r : ℝ => |s - r| ^ (b - 1)) volume s t :=
    (ii_right s t (b - 1) (by linarith)).congr
      (fun r hr => (abs_right s t b hst (uIoc_subset_uIcc hr)).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_congr (abs_left s b hs),
    intervalIntegral.integral_congr (abs_right s t b hst),
    inner_left s b hb hs, inner_right s t b hb hst]
  ring

lemma outer_right (t b : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, (t - s) ^ b = t ^ (b + 1) / (b + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ b), sub_self, sub_zero]
  have := int_pow (b + 1) t (by linarith) ht
  simpa using this

lemma outer_left (t b : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, s ^ b = t ^ (b + 1) / (b + 1) := by
  have := int_pow (b + 1) t (by linarith) ht
  simpa using this

lemma ci_right (t b : ℝ) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ b) volume 0 t := by
  have := (intervalIntegral.intervalIntegrable_rpow' (r := b) (by linarith) (a := t) (b := 0)).comp_sub_left t
  simpa using this

lemma ci_left (t b : ℝ) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => s ^ b) volume 0 t :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

lemma double_abs (t b : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..t, |s - r| ^ (b - 1) = 2 * t ^ (b + 1) / ((b + 1) * b) := by
  have e : EqOn (fun s => ∫ r in (0:ℝ)..t, |s - r| ^ (b - 1))
      (fun s => (s ^ b + (t - s) ^ b) / b) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact inner_abs s t b hb hs.1 hs.2
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div,
    intervalIntegral.integral_add (ci_left t b hb) (ci_right t b hb),
    outer_left t b hb ht, outer_right t b hb ht]
  field_simp
  ring

lemma double_right (t b : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, ∫ r in s..t, (r - s) ^ (b - 1) = t ^ (b + 1) / ((b + 1) * b) := by
  have e : EqOn (fun s => ∫ r in s..t, (r - s) ^ (b - 1))
      (fun s => (t - s) ^ b / b) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact inner_right s t b hb hs.2
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div, outer_right t b hb ht]
  field_simp

end OMA.P_arxiv_2504_14457

open OMA.P_arxiv_2504_14457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457.main := by
  refine ⟨fun H t hH _ ht => int_pow (2 * H) t (by linarith) ht.le, fun H t hH _ ht => ?_⟩
  have hb : 0 < 2 * H - 1 := by linarith
  have e1 : 2 * H - 2 = (2 * H - 1) - 1 := by ring
  have e2 : 2 * H = (2 * H - 1) + 1 := by ring
  rw [e1]
  refine ⟨fun s hs => ii_abs s t (2 * H - 1) hb hs.1 hs.2, ?_, ?_⟩
  · rw [double_abs t _ hb ht.le, double_right t _ hb ht.le]; ring
  · rw [double_right t _ hb ht.le, ← e2]
    field_simp
