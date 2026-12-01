import OMAStatements.S_mo_393133

open Metric

private theorem sup_rpow_at_max {X : Type*} [MetricSpace X] {A B : Set X}
    {α : ℝ} (hα : 0 ≤ α) {b : X} (hb : b ∈ B)
    (hm : IsMaxOn (fun x => infDist x A) B b) :
    (⨆ x : B, infDist (x : X) A ^ α) = infDist b A ^ α := by
  haveI : Nonempty B := ⟨⟨b, hb⟩⟩
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro x
    exact Real.rpow_le_rpow infDist_nonneg (hm x.property) hα
  · intro w hw
    exact ⟨⟨b, hb⟩, hw⟩

private theorem inf_rpow {X : Type*} [MetricSpace X] {A : Set X}
    (hA : IsCompact A) (neA : A.Nonempty) {α : ℝ} (hα : 0 ≤ α) (x : X) :
    (⨅ a : A, dist (a : X) x ^ α) = infDist x A ^ α := by
  haveI : Nonempty A := neA.to_subtype
  obtain ⟨a, ha, he⟩ := hA.exists_infDist_eq_dist neA x
  apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · intro y
    apply Real.rpow_le_rpow infDist_nonneg _ hα
    simpa only [dist_comm] using (infDist_le_dist_of_mem y.property : infDist x A ≤ dist x (y : X))
  · intro w hw
    refine ⟨⟨a, ha⟩, ?_⟩
    simpa only [he, dist_comm] using hw

theorem OMA.solution : type_of% @OMA.S_mo_393133.main := by
  intro X _ _ α hα A B hA hB neA neB
  obtain ⟨a, ha, hma⟩ := hA.isCompact.exists_isMaxOn neA (continuous_infDist_pt B).continuousOn
  obtain ⟨b, hb, hmb⟩ := hB.isCompact.exists_isMaxOn neB (continuous_infDist_pt A).continuousOn
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded neA neB hA.isCompact.isBounded hB.isCompact.isBounded
  have hfin' := hausdorffEDist_ne_top_of_nonempty_of_bounded neB neA hB.isCompact.isBounded hA.isCompact.isBounded
  have hd : hausdorffDist A B = max (infDist b A) (infDist a B) := by
    apply le_antisymm
    · apply hausdorffDist_le_of_infDist (le_trans infDist_nonneg (le_max_left _ _))
      · intro x hx
        exact le_trans (hma hx) (le_max_right _ _)
      · intro x hx
        exact le_trans (hmb hx) (le_max_left _ _)
    · apply max_le
      · simpa only [hausdorffDist_comm] using infDist_le_hausdorffDist_of_mem hb hfin'
      · exact infDist_le_hausdorffDist_of_mem ha hfin
  constructor
  · unfold OMA.S_mo_393133.snowD
    rw [sup_rpow_at_max hα.le hb hmb, sup_rpow_at_max hα.le ha hma, hd,
      Real.rpow_max infDist_nonneg infDist_nonneg hα.le]
  · unfold OMA.S_mo_393133.snowD OMA.S_mo_393133.snowflakeHausdorff
    congr 1
    · apply iSup_congr
      intro b
      exact (inf_rpow hA.isCompact neA hα.le (b : X)).symm
    · apply iSup_congr
      intro a
      exact (inf_rpow hB.isCompact neB hα.le (a : X)).symm
