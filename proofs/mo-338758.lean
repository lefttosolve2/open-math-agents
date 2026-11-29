import OMAStatements.S_mo_338758

theorem OMA.solution : type_of% @OMA.S_mo_338758.main := by
  intro ι V W _ _ _ _ _ P _ _ _ i j hij hneg
  have hli : LinearIndependent ℝ ![P.root i, P.root j] :=
    RootPairing.IsReduced.linearIndependent P hij hneg
  have hsub : (P.chainBotCoeff i j : ℤ) - (P.chainTopCoeff i j : ℤ) = P.pairingIn ℤ j i :=
    P.chainBotCoeff_sub_chainTopCoeff hli
  have hp : P.pairing j i = (P.chainBotCoeff i j : ℝ) - (P.chainTopCoeff i j : ℝ) := by
    rw [← P.algebraMap_pairingIn ℤ j i, ← hsub]
    simp
  rw [map_add, map_nsmul, P.reflection_apply_root, P.reflection_apply_self, hp,
    ← Nat.cast_smul_eq_nsmul ℝ (P.chainTopCoeff i j),
    ← Nat.cast_smul_eq_nsmul ℝ (P.chainBotCoeff i j),
    smul_neg, sub_smul]
  abel
