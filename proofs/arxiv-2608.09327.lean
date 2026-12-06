import OMAStatements.S_arxiv_2608_09327

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hconc : ConcaveOn ℝ Set.univ (OMA.S_arxiv_2608_09327.margin (d := d)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [OMA.S_arxiv_2608_09327.margin, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add]
    have htri : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ := by
      calc ‖a • x.1 + b • y.1‖
          ≤ ‖a • x.1‖ + ‖b • y.1‖ := norm_add_le _ _
        _ = a * ‖x.1‖ + b * ‖y.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith
  refine ⟨hconc, ?_, ?_⟩
  · have h1 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < U.1 0} :=
      isOpen_Ioi.preimage ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp continuous_fst)
    have h2 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ |
        0 < OMA.S_arxiv_2608_09327.margin U} :=
      isOpen_Ioi.preimage (continuous_snd.sub (continuous_norm.comp continuous_fst))
    simpa [OMA.S_arxiv_2608_09327.admissible, Set.ofPred_and] using h1.inter h2
  · intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    · have hle := hconc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hle
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
