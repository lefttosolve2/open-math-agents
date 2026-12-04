import OMAStatements.S_mo_220857
import Mathlib

/-!
Two closed balls of radius r are disjoint iff the distance of their centres exceeds 2 r, i.e. iff
the two indices are not adjacent in the conflict graph. A family T as on the left is an independent
set of the conflict graph inside the filter; conversely an independent set U of size at least K in
the filter contains a subset of size exactly K, which is again independent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220857.main := by
  intro n N K center p r R
  have hdisj : ∀ i j, Disjoint (Metric.closedBall (center i) (r : ℝ))
      (Metric.closedBall (center j) (r : ℝ)) ↔ 2 * (r : ℝ) < dist (center i) (center j) := by
    intro i j
    rw [disjoint_closedBall_closedBall_iff (NNReal.coe_nonneg r) (NNReal.coe_nonneg r), two_mul]
  constructor
  · rintro ⟨T, hcard, hpair, hsup⟩
    refine ⟨T, hcard.ge, fun i hi j hj hij hadj => ?_, fun i hi => ?_⟩
    · exact absurd (show i ≠ j ∧ dist (center i) (center j) ≤ 2 * (r : ℝ) from hadj).2
        (not_le.mpr ((hdisj i j).1 (hpair hi hj hij)))
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        le_trans (Finset.le_sup (f := fun i => nndist (center i) p) hi) hsup⟩
  · rintro ⟨U, hK, hind, hsub⟩
    obtain ⟨T, hTU, hTc⟩ := Finset.exists_subset_card_eq hK
    refine ⟨T, hTc, fun i hi j hj hij => ?_, Finset.sup_le fun i hi => ?_⟩
    · exact (hdisj i j).2 (lt_of_not_ge fun hle => hind (hTU hi) (hTU hj) hij
        (show i ≠ j ∧ dist (center i) (center j) ≤ 2 * (r : ℝ) from ⟨hij, hle⟩))
    · exact (Finset.mem_filter.mp (hsub (hTU hi))).2
