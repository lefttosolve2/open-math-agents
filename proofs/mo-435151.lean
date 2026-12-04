import OMAStatements.S_mo_435151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu_norm, hu_ge⟩
    have hex : ∃ j : Fin (k + 1), u j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : (∑ j : Fin (k + 1), u j ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hall j]
      linarith
    obtain ⟨j, hj⟩ := hex
    have habs_pos : 0 < |u j| := abs_pos.mpr hj
    refine ⟨j, fun l => u l / |u j|, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hneg | hpos
      · right
        rw [abs_of_neg hneg, div_neg, div_self (ne_of_lt hneg)]
      · left
        rw [abs_of_pos hpos, div_self (ne_of_gt hpos)]
    · intro i hi
      have hsum : (∑ l : Fin (k + 1), (u l / |u j|) * x i l) =
          (∑ l : Fin (k + 1), u l * x i l) / |u j| := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [hsum]
      exact div_nonneg (hu_ge i hi) (le_of_lt habs_pos)
  · rintro ⟨j, v, hvj, hv_ge⟩
    have hvj_sq : v j ^ 2 = 1 := by
      rcases hvj with h | h <;> rw [h] <;> norm_num
    set s : ℝ := ∑ l : Fin (k + 1), v l ^ 2
    have hs_ge1 : 1 ≤ s := by
      rw [← hvj_sq]
      exact Finset.single_le_sum (f := fun l => v l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
    have hs_pos : 0 < s := by linarith
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    refine ⟨fun l => v l / Real.sqrt s, ?_, ?_⟩
    · have hsum : (∑ l : Fin (k + 1), (v l / Real.sqrt s) ^ 2) = s / (Real.sqrt s) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [div_pow]
      rw [hsum, Real.sq_sqrt (le_of_lt hs_pos), div_self (ne_of_gt hs_pos)]
    · intro i hi
      have hsum : (∑ l : Fin (k + 1), (v l / Real.sqrt s) * x i l) =
          (∑ l : Fin (k + 1), v l * x i l) / Real.sqrt s := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [hsum]
      exact div_nonneg (hv_ge i hi) (le_of_lt hsqrt_pos)
