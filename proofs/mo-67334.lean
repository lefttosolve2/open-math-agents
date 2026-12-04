import OMAStatements.S_mo_67334

theorem OMA.solution : type_of% @OMA.S_mo_67334.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_67334.CoversPairs
    decide
  · intro F hF hcov
    let V := OMA.S_mo_67334.V
    have hV : V.card = 8 := by decide
    have hblocks (T : Finset (Finset ℕ)) (hT : T ⊆ F) :
        (∑ b ∈ T, b.card) = 5 * T.card := by
      calc
        _ = ∑ _b ∈ T, 5 := Finset.sum_congr rfl fun b hb => (hF b (hT hb)).1
        _ = _ := by simp [mul_comm]
    have hf (x : ℕ) (hx : x ∈ V) : 2 ≤ (F.filter (fun b => x ∈ b)).card := by
      let T := F.filter (fun b => x ∈ b)
      have hu : V.erase x ⊆ T.biUnion id := by
        intro y hy
        obtain ⟨b, hb, hxb, hyb⟩ := hcov x hx y (Finset.mem_of_mem_erase hy)
          (Finset.ne_of_mem_erase hy).symm
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hxb⟩, hyb⟩
      have hle : (V.erase x).card ≤ ∑ b ∈ T, b.card :=
        (Finset.card_le_card hu).trans (Finset.card_biUnion_le (s := T) (t := id))
      rw [Finset.card_erase_of_mem hx, hV, hblocks T (Finset.filter_subset _ _)] at hle
      change 2 ≤ T.card
      omega
    have count : (∑ x ∈ V, (F.filter (fun b => x ∈ b)).card) = ∑ b ∈ F, b.card := by
      calc
        _ = ∑ x ∈ V, ∑ b ∈ F, if x ∈ b then (1 : ℕ) else 0 := by
          simp
        _ = ∑ b ∈ F, ∑ x ∈ V, if x ∈ b then (1 : ℕ) else 0 := Finset.sum_comm
        _ = ∑ b ∈ F, b.card := by
          apply Finset.sum_congr rfl
          intro b hb
          calc
            _ = (V ∩ b).card := by simp
            _ = b.card := congrArg Finset.card (Finset.inter_eq_right.mpr (hF b hb).2)
    have hle : (∑ _x ∈ V, 2) ≤ ∑ x ∈ V, (F.filter (fun b => x ∈ b)).card :=
      Finset.sum_le_sum hf
    rw [count, hblocks F (fun _ h => h)] at hle
    simp [hV] at hle
    omega
  · unfold OMA.S_mo_67334.CoversPairs
    decide
