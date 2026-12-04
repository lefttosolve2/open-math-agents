import OMAStatements.S_mo_315973

theorem OMA.solution : type_of% @OMA.S_mo_315973.main := by
  intro p hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n _ f
    have hex : ∀ i : Fin n, ∃ a : ZMod p,
        ∀ k : Fin (p - 1), a ≠ f (finProdFinEquiv (k, i)) := by
      intro i
      let S : Finset (ZMod p) :=
        (Finset.univ : Finset (Fin (p - 1))).image fun k => f (finProdFinEquiv (k, i))
      have hcard : S.card < (Finset.univ : Finset (ZMod p)).card := by
        calc S.card ≤ (Finset.univ : Finset (Fin (p - 1))).card := Finset.card_image_le
          _ = p - 1 := by simp
          _ < p := Nat.sub_lt hp.pos Nat.one_pos
          _ = (Finset.univ : Finset (ZMod p)).card := by simp [ZMod.card]
      obtain ⟨a, _, haS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨a, fun k hk => haS ?_⟩
      rw [hk]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    choose z hz using hex
    refine ⟨z, fun j => ?_⟩
    unfold OMA.S_mo_315973.basisFamily
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    have h := hz (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1
    simpa only [finProdFinEquiv.apply_symm_apply] using h
  · refine ⟨fun _ _ => 1, fun f => ?_⟩
    let S : Finset (ZMod p) := (Finset.univ : Finset (Fin (p - 1))).image f
    have hcard : S.card < (Finset.univ : Finset (ZMod p)).card := by
      calc S.card ≤ (Finset.univ : Finset (Fin (p - 1))).card := Finset.card_image_le
        _ = p - 1 := by simp
        _ < p := Nat.sub_lt hp.pos Nat.one_pos
        _ = (Finset.univ : Finset (ZMod p)).card := by simp [ZMod.card]
    obtain ⟨a, _, haS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨fun _ => a, fun j => ?_⟩
    simp only [Fin.sum_univ_one, one_mul]
    intro h
    apply haS
    rw [h]
    exact Finset.mem_image_of_mem f (Finset.mem_univ j)
  · intro N hNp v hstar
    let f : Fin N → ZMod p := fun j => v j 0 * (j.val : ZMod p)
    obtain ⟨z, hz⟩ := hstar f
    let j : Fin N := ⟨(z 0).val, lt_of_lt_of_le (ZMod.val_lt (z 0)) hNp⟩
    have hj := hz j
    simp only [Fin.sum_univ_one, f, j, ZMod.natCast_zmod_val] at hj
    exact hj rfl
