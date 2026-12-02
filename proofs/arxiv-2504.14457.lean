import OMAStatements.S_arxiv_2504_14457
import Mathlib

-- (1) is `integral_rpow`. (2) Put a = 2H - 2 in (-1, 0). For s in [0, t] split the inner
-- integral at s: it equals (s^(a+1) + (t-s)^(a+1))/(a+1), while the inner integral over [s, t]
-- is (t-s)^(a+1)/(a+1). Both outer integrals then give 2 t^(a+2)/((a+1)(a+2)).

namespace OMA.Proof_arxiv_2504_14457

open MeasureTheory

theorem main_proof :
    (∀ H t : ℝ, 0 < H → H < 1 → 0 < t →
      ∫ s in (0 : ℝ)..t, s ^ (2 * H - 1) = t ^ (2 * H) / (2 * H)) ∧
    (∀ H t : ℝ, 1 / 2 < H → H < 1 → 0 < t →
      (∀ s ∈ Set.Icc (0 : ℝ) t,
        IntervalIntegrable (fun r : ℝ => |s - r| ^ (2 * H - 2)) MeasureTheory.volume 0 t) ∧
      (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ (2 * H - 2)) =
        2 * ∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2) ∧
      2 * (∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ (2 * H - 2)) =
        t ^ (2 * H) / (H * (2 * H - 1))) := by
  refine ⟨?_, ?_⟩
  · intro H t hH hH1 ht
    rw [integral_rpow (Or.inl (by linarith))]
    have h1 : 2 * H - 1 + 1 = 2 * H := by ring
    rw [h1, Real.zero_rpow (by linarith)]
    ring
  · intro H t hH hH1 ht
    set a := 2 * H - 2 with ha
    have ha1 : -1 < a := by linarith
    have ha1' : a + 1 ≠ 0 := by linarith
    have ha2 : a + 1 + 1 = a + 2 := by ring
    have ha2' : a + 2 ≠ 0 := by linarith
    have hL : ∀ s : ℝ, IntervalIntegrable (fun r : ℝ => (s - r) ^ a) volume 0 s := by
      intro s
      have := (intervalIntegral.intervalIntegrable_rpow' (a := s) (b := 0) ha1).comp_sub_left s
      rw [sub_self, sub_zero] at this
      exact this
    have hR : ∀ s : ℝ, IntervalIntegrable (fun r : ℝ => (r - s) ^ a) volume s t := by
      intro s
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - s) ha1).comp_sub_right s
      rw [zero_add, sub_add_cancel] at this
      exact this
    have hA : ∀ s ∈ Set.Icc (0 : ℝ) t,
        IntervalIntegrable (fun r : ℝ => |s - r| ^ a) volume 0 s := by
      intro s hs
      have := hL s
      rw [intervalIntegrable_iff] at this ⊢
      refine this.congr_fun (fun r hr => ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le hs.1] at hr
      show (s - r) ^ a = |s - r| ^ a
      rw [abs_of_nonneg (by linarith [hr.2])]
    have hB : ∀ s ∈ Set.Icc (0 : ℝ) t,
        IntervalIntegrable (fun r : ℝ => |s - r| ^ a) volume s t := by
      intro s hs
      have := hR s
      rw [intervalIntegrable_iff] at this ⊢
      refine this.congr_fun (fun r hr => ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le hs.2] at hr
      show (r - s) ^ a = |s - r| ^ a
      rw [abs_of_nonpos (by linarith [hr.1]), neg_sub]
    have hInt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        IntervalIntegrable (fun r : ℝ => |s - r| ^ a) volume 0 t :=
      fun s hs => (hA s hs).trans (hB s hs)
    have hRint : ∀ s : ℝ, ∫ r in s..t, (r - s) ^ a = (t - s) ^ (a + 1) / (a + 1) := by
      intro s
      have := intervalIntegral.integral_comp_sub_right (a := s) (b := t) (fun x : ℝ => x ^ a) s
      rw [this, sub_self, integral_rpow (Or.inl ha1), Real.zero_rpow ha1', sub_zero]
    have hLint : ∀ s : ℝ, ∫ r in (0 : ℝ)..s, (s - r) ^ a = s ^ (a + 1) / (a + 1) := by
      intro s
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := s) (fun x : ℝ => x ^ a) s
      rw [this, sub_self, sub_zero, integral_rpow (Or.inl ha1), Real.zero_rpow ha1', sub_zero]
    have hInner : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ∫ r in (0 : ℝ)..t, |s - r| ^ a = (s ^ (a + 1) + (t - s) ^ (a + 1)) / (a + 1) := by
      intro s hs
      rw [← intervalIntegral.integral_add_adjacent_intervals (hA s hs) (hB s hs)]
      have e1 : ∫ r in (0 : ℝ)..s, |s - r| ^ a = ∫ r in (0 : ℝ)..s, (s - r) ^ a := by
        refine intervalIntegral.integral_congr (fun r hr => ?_)
        rw [Set.uIcc_of_le hs.1] at hr
        show |s - r| ^ a = (s - r) ^ a
        rw [abs_of_nonneg (by linarith [hr.2])]
      have e2 : ∫ r in s..t, |s - r| ^ a = ∫ r in s..t, (r - s) ^ a := by
        refine intervalIntegral.integral_congr (fun r hr => ?_)
        rw [Set.uIcc_of_le hs.2] at hr
        show |s - r| ^ a = (r - s) ^ a
        rw [abs_of_nonpos (by linarith [hr.1]), neg_sub]
      rw [e1, e2, hLint, hRint, add_div]
    have hb : -1 < a + 1 := by linarith
    have IL : ∫ s in (0 : ℝ)..t, s ^ (a + 1) = t ^ (a + 2) / (a + 2) := by
      rw [integral_rpow (Or.inl hb), ha2, Real.zero_rpow ha2', sub_zero]
    have IR : ∫ s in (0 : ℝ)..t, (t - s) ^ (a + 1) = t ^ (a + 2) / (a + 2) := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (fun x : ℝ => x ^ (a + 1)) t
      rw [this, sub_self, sub_zero, IL]
    have iL : IntervalIntegrable (fun s : ℝ => s ^ (a + 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' hb
    have iR : IntervalIntegrable (fun s : ℝ => (t - s) ^ (a + 1)) volume 0 t := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0) hb).comp_sub_left t
      rw [sub_self, sub_zero] at this
      exact this
    have LHS : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, |s - r| ^ a) =
        2 * (t ^ (a + 2) / (a + 2) / (a + 1)) := by
      rw [intervalIntegral.integral_congr (g := fun s => (s ^ (a + 1) + (t - s) ^ (a + 1)) / (a + 1))
        (fun s hs => hInner s (by rwa [Set.uIcc_of_le ht.le] at hs))]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add iL iR, IL, IR]
      ring
    have MID : (∫ s in (0 : ℝ)..t, ∫ r in s..t, (r - s) ^ a) = t ^ (a + 2) / (a + 2) / (a + 1) := by
      simp only [hRint]
      rw [intervalIntegral.integral_div, IR]
    refine ⟨hInt, ?_, ?_⟩
    · rw [LHS, MID]
    · rw [MID]
      have e : a + 2 = 2 * H := by rw [ha]; ring
      have e' : a + 1 = 2 * H - 1 := by rw [ha]; ring
      rw [e, e']
      have h0 : H ≠ 0 := by linarith
      have h1 : 2 * H - 1 ≠ 0 := by linarith
      field_simp

end OMA.Proof_arxiv_2504_14457

open OMA.Proof_arxiv_2504_14457 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457.main := main_proof
