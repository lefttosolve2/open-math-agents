import OMAStatements.S_mo_389113

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389113.main) := by
  rintro ⟨γ, hγ, hmain⟩
  have hpos : (0 : ℝ) < 1 - 2 * γ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (1 - 2 * γ))
  have hm_ineq : (2 : ℝ) < (1 - 2 * γ) * (m : ℝ) := by
    have := (div_lt_iff₀ hpos).mp hm
    linarith
  let V := Bool × Fin m
  let D : Digraph V := ⟨fun x y => x.1 = false ∧ y.1 = true⟩
  obtain ⟨U, W, F, hUW, _, _, hcard, hF, hnoedge, l, _, hmem, hchain⟩ := hmain V D
  have hlen : l.length ≤ 2 := by
    match l, hchain with
    | [], _ => simp
    | [_], _ => simp
    | [_, _], _ => simp
    | a :: b :: c :: rest, hc =>
      rw [List.isChain_cons_cons] at hc
      rcases hc with ⟨hab, hbc⟩
      rw [List.isChain_cons_cons] at hbc
      have h1 : b.1 = true := hab.2
      have h2 : b.1 = false := hbc.1.1
      simp [h1] at h2
  have hside_card : ∀ b : Bool, (Finset.univ.filter (fun v : V => v.1 = b)).card = m := by
    intro b
    have heq : Finset.univ.filter (fun v : V => v.1 = b) =
        Finset.univ.image (fun i : Fin m => (b, i)) := by
      ext ⟨c, i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨i, by rw [h]⟩, fun ⟨_, h⟩ => (congrArg Prod.fst h).symm⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact congrArg Prod.snd hij
  have hUW_le : U.card + W.card ≤ m := by
    by_cases hU : U = ∅
    · subst hU
      have hW0 : W.card = 0 := by simpa using hcard.symm
      simp [hW0]
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
      have hWne : W.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hW
        subst hW
        have hU0 : U.card = 0 := by simpa using hcard
        exact hU (Finset.card_eq_zero.mp hU0)
      have hsame : ∀ v ∈ U ∪ W, v.1 = u₀.1 := by
        have hW_same : ∀ w ∈ W, w.1 = u₀.1 := by
          intro w hw
          have hne := hnoedge u₀ hu₀ w hw
          cases hu : u₀.1 <;> cases hwb : w.1
          · rfl
          · exact False.elim (hne.1 ⟨hu, hwb⟩)
          · exact False.elim (hne.2 ⟨hwb, hu⟩)
          · rfl
        obtain ⟨w₀, hw₀⟩ := hWne
        have hw₀_eq : w₀.1 = u₀.1 := hW_same w₀ hw₀
        have hU_same : ∀ u ∈ U, u.1 = u₀.1 := by
          intro u hu
          have hne := hnoedge u hu w₀ hw₀
          cases hub : u.1 <;> cases hu0 : u₀.1
          · rfl
          · exact False.elim (hne.1 ⟨hub, hw₀_eq.trans hu0⟩)
          · exact False.elim (hne.2 ⟨hw₀_eq.trans hu0, hub⟩)
          · rfl
        intro v hv
        rcases Finset.mem_union.mp hv with hvU | hvW
        · exact hU_same v hvU
        · exact hW_same v hvW
      have hsub : U ∪ W ⊆ Finset.univ.filter (fun v : V => v.1 = u₀.1) := by
        intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsame v hv⟩
      calc U.card + W.card = (U ∪ W).card := (Finset.card_union_of_disjoint hUW).symm
        _ ≤ (Finset.univ.filter (fun v : V => v.1 = u₀.1)).card := Finset.card_le_card hsub
        _ = m := hside_card u₀.1
  have hcover : (Finset.univ : Finset V) ⊆ ((U ∪ W) ∪ F) ∪ l.toFinset := by
    intro v _
    by_cases hvU : v ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvU))
    · by_cases hvW : v ∈ W
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hvW))
      · by_cases hvF : v ∈ F
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvF)
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ((hmem v).mpr ⟨hvU, hvW, hvF⟩))
  have hcardV : Fintype.card V = 2 * m := by
    simp [V]
  have htotal : 2 * m ≤ m + F.card + 2 := by
    have h1 : Fintype.card V ≤ (((U ∪ W) ∪ F) ∪ l.toFinset).card :=
      Finset.card_le_card hcover
    have h2 : (((U ∪ W) ∪ F) ∪ l.toFinset).card ≤
        U.card + W.card + F.card + l.toFinset.card := by
      have a := Finset.card_union_le ((U ∪ W) ∪ F) l.toFinset
      have b := Finset.card_union_le (U ∪ W) F
      have c := Finset.card_union_le U W
      omega
    have h3 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
    omega
  have hF_ge : (m : ℝ) - 2 ≤ (F.card : ℝ) := by
    have : m ≤ F.card + 2 := by omega
    have : (m : ℝ) ≤ (F.card : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hF_le : (F.card : ℝ) ≤ γ * (2 * (m : ℝ)) := by
    rw [hcardV] at hF
    push_cast at hF
    exact hF
  linarith
