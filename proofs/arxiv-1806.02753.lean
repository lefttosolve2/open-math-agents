import OMAStatements.S_arxiv_1806_02753

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02753.main := by
  intro a b gap _
  let d : ℕ := max a b - min a b
  have hev : ∀ᶠ n : ℕ in atTop,
      ((OMA.S_arxiv_1806_02753.shiftedPairs a gap n ∩
        OMA.S_arxiv_1806_02753.shiftedPairs b gap n).card : ℝ) / n =
      1 - (d : ℝ) / n := by
    filter_upwards [eventually_ge_atTop (d + 1)] with n hn
    have hinter : OMA.S_arxiv_1806_02753.shiftedPairs a gap n ∩
        OMA.S_arxiv_1806_02753.shiftedPairs b gap n =
        (Finset.Ioc (max a b) (min a b + n)).map
          ⟨fun x => (x, x + gap), fun _ _ h => congrArg Prod.fst h⟩ := by
      ext ⟨x, y⟩
      simp only [OMA.S_arxiv_1806_02753.shiftedPairs, Finset.mem_inter, Finset.mem_map,
        Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨x1, ⟨hx1a, hx1b⟩, h1⟩, ⟨x2, ⟨hx2a, hx2b⟩, h2⟩⟩
        have h1x : x1 = x := congrArg Prod.fst h1
        have h1y : x1 + gap = y := congrArg Prod.snd h1
        have h2x : x2 = x := congrArg Prod.fst h2
        exact ⟨x1, ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
      · rintro ⟨x1, ⟨hx1a, hx1b⟩, h1⟩
        have h1x : x1 = x := congrArg Prod.fst h1
        have h1y : x1 + gap = y := congrArg Prod.snd h1
        exact ⟨⟨x1, ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩,
          ⟨x1, ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩⟩
    rw [hinter, Finset.card_map, Nat.card_Ioc]
    have hsub : min a b + n - max a b = n - d := by dsimp [d]; omega
    rw [hsub, Nat.cast_sub (by omega)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have h0 : Tendsto (fun n : ℕ => (d : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub h0
