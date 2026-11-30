import OMAStatements.S_mo_81933
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81933.main) := by
  intro h
  obtain ⟨U, hfin, -, -, hdense, -⟩ := h 1 one_pos
  have hsep : TopologicalSpace.IsSeparable
      (⋃ n, (U n : Set OMA.S_mo_81933.BoundedFuncs)) := by
    apply TopologicalSpace.IsSeparable.iUnion
    intro n
    have := hfin n
    have h1 := TopologicalSpace.isSeparable_range
      (f := (Subtype.val : U n → OMA.S_mo_81933.BoundedFuncs)) continuous_subtype_val
    simpa using h1
  have hsp : TopologicalSpace.SeparableSpace OMA.S_mo_81933.BoundedFuncs := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← hdense.closure_eq]
    exact hsep.closure
  let e : OMA.S_mo_81933.Interval → OMA.S_mo_81933.BoundedFuncs := fun x => lp.single ⊤ x (1 : ℝ)
  have hc := Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun x => Metric.ball (e x) (1 / 2)) (a := Set.univ) ?_
    (fun x _ => Metric.isOpen_ball) (fun x _ => ⟨e x, Metric.mem_ball_self (by norm_num)⟩)
  · rw [Set.countable_univ_iff] at hc
    have h1 : Cardinal.mk (Set.Icc (-1 : ℝ) 1) ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.mpr hc
    rw [Cardinal.mk_Icc_real (by norm_num)] at h1
    exact absurd h1 (not_le.mpr Cardinal.aleph0_lt_continuum)
  · intro x _ y _ hxy
    show Disjoint (Metric.ball (e x) (1 / 2)) (Metric.ball (e y) (1 / 2))
    rw [Set.disjoint_left]
    intro g hgx hgy
    rw [Metric.mem_ball, dist_eq_norm] at hgx hgy
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero (g - e x) x
    have h2 := lp.norm_apply_le_norm ENNReal.top_ne_zero (g - e y) x
    have ex : (e x) x = 1 := lp.single_apply_self _ _ _
    have ey : (e y) x = 0 := by
      simp [e, lp.single_apply, hxy]
    rw [lp.coeFn_sub, Pi.sub_apply, ex] at h1
    rw [lp.coeFn_sub, Pi.sub_apply, ey] at h2
    simp only [Real.norm_eq_abs, sub_zero] at h1 h2
    have a1 := abs_lt.mp (lt_of_le_of_lt h1 hgx)
    have a2 := abs_lt.mp (lt_of_le_of_lt h2 hgy)
    linarith [a1.1, a2.2]
