import OMAStatements.S_mo_435151
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-435151`

Proves the closed-hemisphere feasibility equivalence by positive rescaling: any unit normal has a
nonzero coordinate whose absolute value rescales it to a vector with a coordinate in `{1, -1}`, and
any vector with a coordinate in `{1, -1}` has positive Euclidean norm and rescales to a unit normal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu, hS⟩
    have hex : ∃ j : Fin (k + 1), u j ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : (∑ j : Fin (k + 1), u j ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [h j]; norm_num
      linarith
    obtain ⟨j, hj⟩ := hex
    have habs : 0 < |u j| := abs_pos.mpr hj
    refine ⟨j, fun l => u l / |u j|, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hneg | hpos
      · right
        dsimp only
        rw [abs_of_neg hneg, div_neg, div_self hj]
      · left
        dsimp only
        rw [abs_of_pos hpos, div_self hj]
    · intro i hi
      have hrew : (∑ l : Fin (k + 1), u l / |u j| * x i l) =
          (∑ l : Fin (k + 1), u l * x i l) / |u j| := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [hrew]
      exact div_nonneg (hS i hi) habs.le
  · rintro ⟨j, v, hv, hS⟩
    let s : ℝ := ∑ l : Fin (k + 1), v l ^ 2
    have hvj : v j ^ 2 = 1 := by
      rcases hv with h | h <;> rw [h] <;> norm_num
    have hle : v j ^ 2 ≤ s :=
      Finset.single_le_sum (fun l _ => sq_nonneg (v l)) (Finset.mem_univ j)
    have hs : 0 < s := by linarith
    have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    refine ⟨fun l => v l / Real.sqrt s, ?_, ?_⟩
    · have hrew : (∑ l : Fin (k + 1), (v l / Real.sqrt s) ^ 2) = s / (Real.sqrt s) ^ 2 := by
        dsimp only [s]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [div_pow]
      rw [hrew, Real.sq_sqrt hs.le, div_self hs.ne']
    · intro i hi
      have hrew : (∑ l : Fin (k + 1), v l / Real.sqrt s * x i l) =
          (∑ l : Fin (k + 1), v l * x i l) / Real.sqrt s := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [hrew]
      exact div_nonneg (hS i hi) hsqrt.le
