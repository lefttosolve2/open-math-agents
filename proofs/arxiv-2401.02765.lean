import OMAStatements.S_arxiv_2401_02765

open OMA.S_arxiv_2401_02765

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_02765.main := by
  constructor
  · classical
    intro V _ G _ hn ⟨D, hD, hsize⟩
    let N (v : V) := insert v (G.neighborFinset v)
    have hcover : Finset.univ ⊆ D.biUnion N := by
      intro w _
      obtain ⟨v, hv, hw⟩ := hD w
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert.mpr
        (hw.imp id (fun h => G.mem_neighborFinset v w |>.mpr h))⟩
    have hcard (v : V) : (N v).card ≤ G.maxDegree + 1 := by
      have hnot : v ∉ G.neighborFinset v := by simp
      change (insert v (G.neighborFinset v)).card ≤ _
      rw [Finset.card_insert_of_notMem hnot]
      exact Nat.add_le_add_right (G.degree_le_maxDegree v) 1
    have hcount : Fintype.card V ≤ D.card * (G.maxDegree + 1) := by
      simpa only [Finset.card_univ] using
        (Finset.card_le_card hcover).trans
          (Finset.card_biUnion_le_card_mul D N (G.maxDegree + 1) (fun v _ => hcard v))
    have hsquare := Nat.sqrt_le' (Fintype.card V)
    have hpos : 0 < (Fintype.card V).sqrt := by
      have h : 1 ≤ (Fintype.card V).sqrt := Nat.le_sqrt.mpr (by omega)
      omega
    have hn' := hcount.trans (Nat.mul_le_mul_right (G.maxDegree + 1) hsize)
    have hle : (Fintype.card V).sqrt ≤ G.maxDegree + 1 := by
      apply Nat.le_of_mul_le_mul_left _ hpos
      simpa only [pow_two] using hsquare.trans hn'
    have hfinal : Fintype.card V ≤ (G.maxDegree + 1) ^ 2 := by
      rw [pow_two]
      exact hn'.trans (Nat.mul_le_mul_right _ hle)
    apply Int.ceil_le.mpr
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast hfinal⟩
  · refine ⟨{0, 2}, ?_, ?_, ?_⟩
    · intro w
      fin_cases w <;> first
        | exact ⟨0, by simp, by decide⟩
        | exact ⟨2, by simp, by decide⟩
    · rw [← (Nat.eq_sqrt'.mpr (by decide) : 2 = Nat.sqrt 5)]
      decide
    · have hregular : (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 :=
        fun v => SimpleGraph.cycleGraph_degree_three_le (n := 2) (v := v)
      rw [hregular.maxDegree_eq]
      norm_num
      apply Int.ceil_eq_iff.mpr
      constructor
      · norm_num
        exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num)
      · norm_num [Real.sqrt_le_iff]
