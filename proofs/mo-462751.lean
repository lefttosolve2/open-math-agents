import OMAStatements.S_mo_462751

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_462751.main := by
  intro G inst regular common
  let v : Fin 24 := 0
  let N := G.neighborFinset
  let A := N v
  let B := (insert v A)ᶜ
  have degree (x : Fin 24) : (N x).card = 12 := regular.degree_eq x
  have hA : A.card = 12 := degree v
  have hvA : v ∉ A := G.notMem_neighborFinset_self v
  have hB : B.card = 11 := by
    change ((insert v A)ᶜ : Finset (Fin 24)).card = 11
    rw [Finset.card_compl, Finset.card_insert_of_notMem hvA, hA]
    simp
  have memB {x : Fin 24} (hx : x ∈ B) : x ≠ v ∧ x ∉ A := by
    simpa [B] using hx
  have cover {x : Fin 24} (hx : x ≠ v) : x ∈ A ∨ x ∈ B := by
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (by simp [B, hx, h])
  have split (s : Finset (Fin 24)) (hs : v ∉ s) :
      s.card = (s ∩ A).card + (s ∩ B).card := by
    have hu : (s ∩ A) ∪ (s ∩ B) = s := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hxv : x ≠ v := fun he => hs (he ▸ hx)
        rcases cover hxv with ha | hb
        · exact Or.inl ⟨hx, ha⟩
        · exact Or.inr ⟨hx, hb⟩
    have hd : Disjoint (s ∩ A) (s ∩ B) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (memB (Finset.mem_inter.mp hxB).2).2 (Finset.mem_inter.mp hxA).2
    rw [← Finset.card_union_of_disjoint hd, hu]
  have erase_inter (s t : Finset (Fin 24)) (ht : v ∉ t) :
      s.erase v ∩ t = s ∩ t := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hxt⟩
      exact ⟨hx, hxt⟩
    · rintro ⟨hx, hxt⟩
      exact ⟨⟨fun he => ht (he ▸ hxt), hx⟩, hxt⟩
  have hvB : v ∉ B := fun h => (memB h).1 rfl
  have upper (a : Fin 24) (ha : a ∈ A) : (N a ∩ B).card ≤ 4 := by
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp ha
    have hav : v ∈ N a := (G.mem_neighborFinset a v).mpr hva.symm
    have hcard := Finset.card_erase_add_one hav
    have hparts := split ((N a).erase v) (by simp)
    rw [erase_inter _ _ hvA, erase_inter _ _ hvB] at hparts
    have hcommon : 7 ≤ (N a ∩ A).card := by
      simpa only [Finset.inter_comm, A, N] using common v a hva
    have hdeg := degree a
    omega
  have lower (b : Fin 24) (hb : b ∈ B) : 5 ≤ (N b ∩ A).card := by
    have hvNb : v ∉ N b := by
      intro h
      have hbv := (G.mem_neighborFinset b v).mp h
      exact (memB hb).2 ((G.mem_neighborFinset v b).mpr hbv.symm)
    have hparts := split (N b) hvNb
    have hinside : (N b ∩ B).card ≤ B.card :=
      Finset.card_le_card (fun _ hx => (Finset.mem_inter.mp hx).2)
    have hdeg := degree b
    have hpos : 0 < (N b ∩ A).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    obtain ⟨hab', haA⟩ := Finset.mem_inter.mp ha
    have hab : G.Adj a b := ((G.mem_neighborFinset b a).mp hab').symm
    have hba' : b ∈ N a ∩ B :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hb⟩
    have hsub : N a ∩ N b ⊆ (N b ∩ A).erase a ∪ (N a ∩ B).erase b := by
      intro x hx
      obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
      have hxv : x ≠ v := fun he => hvNb (he ▸ hxb)
      rcases cover hxv with hxA | hxB
      · apply Finset.mem_union_left
        exact Finset.mem_erase.mpr
          ⟨fun he => G.notMem_neighborFinset_self a (he ▸ hxa),
            Finset.mem_inter.mpr ⟨hxb, hxA⟩⟩
      · apply Finset.mem_union_right
        exact Finset.mem_erase.mpr
          ⟨fun he => G.notMem_neighborFinset_self b (he ▸ hxb),
            Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩
    have hbound := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have heraseA := Finset.card_erase_add_one ha
    have heraseB := Finset.card_erase_add_one hba'
    have hupper := upper a haA
    have hcommon : 7 ≤ (N a ∩ N b).card := common a b hab
    omega
  have count (s : Finset (Fin 24)) (x : Fin 24) :
      (∑ y ∈ s, if G.Adj x y then 1 else 0) = (N x ∩ s).card := by
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter, Finset.mem_inter, N, G.mem_neighborFinset, and_comm]
  have doubleCount :
      (∑ a ∈ A, (N a ∩ B).card) = ∑ b ∈ B, (N b ∩ A).card := by
    simp only [← count]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl fun a _ => ?_)
    by_cases h : G.Adj a b
    · simp [h, h.symm]
    · have h' : ¬ G.Adj b a := fun hba => h hba.symm
      simp [h, h']
  have hsmall : (∑ a ∈ A, (N a ∩ B).card) ≤ 48 := by
    calc
      _ ≤ ∑ _a ∈ A, 4 := Finset.sum_le_sum upper
      _ = 48 := by simp [hA]
  have hlarge : 55 ≤ ∑ b ∈ B, (N b ∩ A).card := by
    calc
      55 = ∑ _b ∈ B, 5 := by simp [hB]
      _ ≤ _ := Finset.sum_le_sum lower
  omega
