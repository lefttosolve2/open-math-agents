import OMAStatements.S_mo_370315

theorem OMA.solution : type_of% @OMA.S_mo_370315.main := by
  intro R ι J _ _ _ _ hOuter hTotal hInner
  refine ⟨tsum, fun _ => tsum, tsum, fun f => (hOuter f).hasSum,
    fun i g => (hInner i g).hasSum, fun h => (hTotal h).hasSum, ?_⟩
  intro h
  exact (hTotal h).tsum_sigma' (fun i => hInner i (fun j => h ⟨i, j⟩))
