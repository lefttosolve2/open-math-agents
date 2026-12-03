import OMAStatements.S_arxiv_2410_15167

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_15167.main := by
  intro R S A ι κ _ _ _ _ _ _ _ b a bDual aDual trSR trAS _ _ h1 h2
  refine ⟨b.smulTower a, fun i => ?_, fun i j => ?_⟩
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
  · rw [Module.Basis.smulTower_apply, Algebra.smul_def]
    have e : algebraMap S A (b i.1) * a i.2 * (algebraMap S A (bDual j.1) * aDual j.2) =
        (b i.1 * bDual j.1) • (a i.2 * aDual j.2) := by
      rw [Algebra.smul_def, map_mul]; ring
    rw [e, LinearMap.map_smul, h2, smul_eq_mul]
    by_cases h : i.2 = j.2
    · rw [if_pos h, mul_one, h1]
      by_cases h' : i.1 = j.1
      · rw [if_pos h', if_pos (Prod.ext h' h)]
      · rw [if_neg h', if_neg (fun hij => h' (congrArg Prod.fst hij))]
    · rw [if_neg h, mul_zero, map_zero, if_neg (fun hij => h (congrArg Prod.snd hij))]
