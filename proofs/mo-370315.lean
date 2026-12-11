import OMAStatements.S_mo_370315

theorem OMA.solution : type_of% @OMA.S_mo_370315.main := fun hι hS hJ =>
  ⟨fun f => ∑' i, f i, fun i g => ∑' j, g j, fun h => ∑' p, h p,
    fun f => (hι f).hasSum, fun i g => (hJ i g).hasSum, fun h => (hS h).hasSum, fun h => (hS h).tsum_sigma' fun i => hJ i _⟩
