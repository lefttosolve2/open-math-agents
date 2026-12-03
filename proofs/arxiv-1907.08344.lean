import OMAStatements.S_arxiv_1907_08344

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  let J : Ideal R := IsLocalRing.maximalIdeal R ^ N
  let f := I.mkQ.prod J.mkQ
  have hker : I ⊓ J = LinearMap.ker f := by
    simp [f, LinearMap.ker_prod, Submodule.ker_mkQ]
  have hinj := LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' (I ⊓ J) f hker)
  simpa only [Module.length_prod] using Module.length_le_of_injective _ hinj
