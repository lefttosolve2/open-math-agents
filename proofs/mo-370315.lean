import OMAStatements.S_mo_370315

theorem OMA.solution : type_of% @OMA.S_mo_370315.main := by
  intro R ι J _ _ _ _ ho ht hi
  refine ⟨fun f => ∑' i, f i, fun i g => ∑' j : J i, g j, fun h => ∑' z, h z,
    fun f => (ho f).hasSum, fun i g => (hi i g).hasSum, fun h => (ht h).hasSum, ?_⟩
  intro h
  exact (ht h).tsum_sigma' (fun i => hi i _)
