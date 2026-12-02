import OMAStatements.S_mo_354779
import Mathlib

open OMA.S_mo_354779

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aP aM c hpos
  constructor
  · intro h u v hu hv
    have h1 := h (u - v)
    have h2 : ∑ i, (if 0 ≤ (u - v) i then aP i else aM i) * ((u - v) i) ^ 2
        ≤ ∑ i, (aP i * (u i) ^ 2 + aM i * (v i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hui := hu i
      have hvi := hv i
      obtain ⟨hp, hm⟩ := hpos i
      simp only [Pi.sub_apply]
      split_ifs with hs
      · have h3 : (u i - v i) ^ 2 ≤ (u i) ^ 2 := by
          nlinarith [mul_nonneg hvi hs, mul_nonneg hvi hui]
        have h4 := mul_le_mul_of_nonneg_left h3 hp.le
        nlinarith [mul_nonneg hm.le (sq_nonneg (v i))]
      · push_neg at hs
        have h3 : (u i - v i) ^ 2 ≤ (v i) ^ 2 := by
          nlinarith [mul_nonneg hui (sub_nonneg.2 (le_of_lt (sub_neg.1 hs))), mul_nonneg hui hvi]
        have h4 := mul_le_mul_of_nonneg_left h3 hm.le
        nlinarith [mul_nonneg hp.le (sq_nonneg (u i))]
    linarith
  · intro h x
    have h1 := h (fun i => max (x i) 0) (fun i => max (-x i) 0)
      (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    have hx : (fun i => max (x i) 0) - (fun i => max (-x i) 0) = x := by
      funext i
      simp only [Pi.sub_apply]
      rcases le_total 0 (x i) with hs | hs
      · rw [max_eq_left hs, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right hs, max_eq_left (by linarith)]
        ring
    rw [hx] at h1
    beta_reduce at h1
    have h2 : ∑ i, (aP i * (max (x i) 0) ^ 2 + aM i * (max (-x i) 0) ^ 2)
        = ∑ i, (if 0 ≤ x i then aP i else aM i) * (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hs
      · rw [max_eq_left hs, max_eq_right (by linarith)]
        ring
      · push_neg at hs
        rw [max_eq_right hs.le, max_eq_left (by linarith)]
        ring
    rw [← h2]
    exact h1
