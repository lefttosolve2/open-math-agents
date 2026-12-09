import OMAStatements.S_mo_90314
import Mathlib
open Set MeasureTheory
open OMA.S_mo_90314
theorem OMA.solution : type_of% @OMA.S_mo_90314.main := by
  intro a b c
  have hc : (0 : ℝ) < c+1 := by positivity
  have cells (h : PP a b c) : MeasurableSet (cell h) ∧
      cell h ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) ∧
      volume (cell h) = ENNReal.ofReal ((1 / (c+1 : ℝ)) ^ (a*b)) := by
    refine ⟨MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico, fun x hx i _ =>
      ⟨(div_nonneg (by positivity) hc.le).trans (hx i trivial).1,
        (hx i trivial).2.le.trans ((div_le_one hc).2 (by exact_mod_cast (h.val i).isLt))⟩, ?_⟩
    rw [cell, Real.volume_pi_Ico]
    have he (i : Grid a b) : (((h.val i).val : ℝ) + 1) / (c+1) - (h.val i).val / (c+1) = 1 / (c+1) := by ring
    simp_rw [he]
    rw [Finset.prod_const, ← ENNReal.ofReal_pow]
    · simp [Grid, Fintype.card_prod]
    · positivity
  refine ⟨cells, fun h k hne => Set.disjoint_left.2 fun x hx hy =>
    hne (Subtype.ext (funext fun i => Fin.ext ?_)), ?_, ?_, fun h k => by rw [(cells h).2.2, (cells k).2.2]⟩
  · have h1 := (div_lt_div_iff_of_pos_right hc).1 ((hx i trivial).1.trans_lt (hy i trivial).2)
    have h2 := (div_lt_div_iff_of_pos_right hc).1 ((hy i trivial).1.trans_lt (hx i trivial).2)
    norm_cast at h1 h2
    omega
  · let z : PP a b c := ⟨fun _ => 0, fun _ _ _ _ => le_rfl⟩
    exact lt_of_lt_of_le (by rw [(cells z).2.2]; positivity) (measure_mono (Set.subset_iUnion _ z))
  · exact lt_of_le_of_lt (measure_mono (Set.iUnion_subset fun h => (cells h).2.1))
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
