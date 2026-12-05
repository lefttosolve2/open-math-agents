import OMAStatements.S_mo_435151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu, hS⟩
    have : ∃ j, u j ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hu
    obtain ⟨j, hj⟩ := this
    have ha : 0 < |u j| := abs_pos.mpr hj
    refine ⟨j, fun l => u l / |u j|, ?_, fun i hi => ?_⟩
    · rcases lt_or_gt_of_ne hj with h | h
      · right; rw [abs_of_neg h]; field_simp
      · left; rw [abs_of_pos h]; field_simp
    · have : ∑ l, u l / |u j| * x i l = (∑ l, u l * x i l) / |u j| := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      rw [this]
      exact div_nonneg (hS i hi) ha.le
  · rintro ⟨j, v, hv, hS⟩
    set s := ∑ l, v l ^ 2 with hs
    have hvj : v j ^ 2 = 1 := by rcases hv with h | h <;> rw [h] <;> norm_num
    have hpos : 0 < s := by
      have : v j ^ 2 ≤ s := Finset.single_le_sum (f := fun l => v l ^ 2) (fun l _ => sq_nonneg (v l))
        (Finset.mem_univ j)
      linarith
    have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hpos
    refine ⟨fun l => v l / Real.sqrt s, ?_, fun i hi => ?_⟩
    · have : ∑ l, (v l / Real.sqrt s) ^ 2 = s / (Real.sqrt s) ^ 2 := by
        rw [hs, Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      rw [this, Real.sq_sqrt hpos.le, div_self hpos.ne']
    · have : ∑ l, v l / Real.sqrt s * x i l = (∑ l, v l * x i l) / Real.sqrt s := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_; ring
      rw [this]
      exact div_nonneg (hS i hi) hr.le
