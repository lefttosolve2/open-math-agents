import OMAStatements.S_mo_199057

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ _ hN hF
  let B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  let : IsNoetherianRing B := hN
  let : Module.FaithfullyFlat A B := hF
  change IsNoetherian A A
  apply Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat (A := B)
  exact isNoetherian_of_linearEquiv (AlgebraTensorModule.rid A B B).symm
