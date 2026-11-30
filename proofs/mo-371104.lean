import OMAStatements.S_mo_371104

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_371104.main := by
  intro X _ _ _ F _
  dsimp only
  constructor
  · constructor
    · apply lowerSemicontinuous_iff.mpr
      intro x a ha
      obtain ⟨b, hb, hab⟩ := lt_sSup_iff.mp ha
      have hn := isClosed_closure.isOpen_compl.mem_nhds hb
      filter_upwards [hn] with y hy
      exact hab.trans_le (le_sSup hy)
    · intro x
      apply sSup_le
      intro a ha
      exact le_of_not_ge fun h => ha (subset_closure h)
  · intro h hh x
    apply le_of_forall_lt
    intro a ha
    obtain ⟨b, hab, hbh⟩ := exists_between ha
    have hsub : {y | F ((toWeakSpace ℝ X).symm y) ≤ b} ⊆ {y | h y ≤ b} :=
      fun y hy => (hh.2 y).trans hy
    have hc : IsClosed {y | h y ≤ b} := (lowerSemicontinuous_iff_isClosed_preimage.mp hh.1) b
    have hmem : b ∈ {a : EReal | x ∉ closure {y | F ((toWeakSpace ℝ X).symm y) ≤ b}} :=
      fun hx => (not_le_of_gt hbh) (hc.closure_subset_iff.mpr hsub hx)
    exact hab.trans_le (le_sSup hmem)
