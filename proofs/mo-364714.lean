import OMAStatements.S_mo_364714
open scoped Matrix
open OMA.S_mo_364714

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  let p : Fin 3 → Polynomial ℝ := fun i => Polynomial.C (e i 0) + Polynomial.C (e i 1) * Polynomial.X + Polynomial.C (e i 2) * Polynomial.X ^ 2
  have hp : ∀ i, p i ≠ 0 := by
    intro i hi
    have h0 := congrArg (Polynomial.eval (0 : ℝ)) hi
    have h1 := congrArg (Polynomial.eval (1 : ℝ)) hi
    have hn := congrArg (Polynomial.eval (-1 : ℝ)) hi
    simp [p] at h0 h1 hn
    have hh := he i
    simp [dotProduct, Fin.sum_univ_three] at hh
    have ha : e i 1 = 0 := by linarith
    have hb : e i 2 = 0 := by linarith
    simp [h0, ha, hb] at hh
  obtain ⟨t, ht⟩ := (Set.finite_iUnion fun i => Polynomial.finite_setOfPred_isRoot (hp i)).exists_notMem
  let w : Vec := ![1, t, t^2]
  have hw : ∀ i, dotProduct (e i) w ≠ 0 := by
    intro i hz
    apply ht
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    simpa [Polynomial.IsRoot, p, w, dotProduct, Fin.sum_univ_three] using hz
  have hpos : 0 < dotProduct w w := by
    simp [w, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg t, sq_nonneg (t^2)]
  let a : ℝ := (Real.sqrt (dotProduct w w))⁻¹
  have hs : Real.sqrt (dotProduct w w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have ha : a ≠ 0 := inv_ne_zero hs
  let u : Vec := a • w
  have hu : dotProduct u u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    dsimp [a]
    have hh := Real.sq_sqrt (le_of_lt hpos)
    field_simp
    nlinarith
  have heu : ∀ i, dotProduct (e i) u ≠ 0 := by
    intro i
    simpa [u, dotProduct_smul, smul_eq_mul] using mul_ne_zero ha (hw i)
  refine ⟨0, (0, u, 0), (0, -u, 0), ?_, ?_, ?_⟩
  · intro h
    have hh : u = -u := congrArg (fun x : ℝ × Vec × Vec => x.2.1) h
    have hz : u = 0 := by
      ext j
      have hj := congrFun hh j
      simp only [Pi.neg_apply] at hj
      simpa using (show u j = 0 by linarith)
    simp [hz] at hu
  · simp [IsSolution, hu, heu]
  · simp [IsSolution, hu, heu]
