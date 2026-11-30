import OMAStatements.S_arxiv_2206_10321

open Set Finset OMA.S_arxiv_2206_10321

-- Break a restricted inverse image into fibers and take cardinalities modulo two.
private lemma oddRestrictedPreimage {A B : Type*} [Finite A] [Finite B]
    (s : Set A) (f : A → B) (t : Set B) :
    Odd (s ∩ f ⁻¹' t).ncard ↔ Odd {b | b ∈ t ∧ Odd (s ∩ f ⁻¹' {b}).ncard}.ncard := by
  classical
  let S := (s ∩ f ⁻¹' t).toFinite.toFinset
  let T := t.toFinite.toFinset
  have maps : ∀ a ∈ S, f a ∈ T := by simp [S, T]
  rw [ncard_eq_toFinset_card (s ∩ _), card_eq_sum_card_fiberwise maps,
    Finset.odd_sum_iff_odd_card_odd, ncard_eq_toFinset_card]
  apply iff_of_eq
  congr 2
  ext b
  simp only [mem_filter, T, Finite.mem_toFinset, mem_ofPred_eq]
  apply and_congr_right
  intro hb
  rw [ncard_eq_toFinset_card]
  apply iff_of_eq
  congr 2
  ext a
  simp [S]
  grind

private lemma coverOdd {A B : Type*} [Finite A] [Finite B] {F : SimpleGraph A}
    {G : SimpleGraph B} {f : A → B} (h : IsOddCoveringMap F G f) : IsOddomorphism F G f := by
  obtain ⟨_, bij, fibers⟩ := h
  have allOdd (a) : IsOddVertex F G f a := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := (bij a).surjOn hv
    have singleton : F.neighborSet a ∩ f ⁻¹' {f b} = {b} := by
      ext c
      exact ⟨fun hc => (bij a).injOn hc.1 hb hc.2, fun (hcb : c = b) => hcb.symm ▸ ⟨hb, rfl⟩⟩
    simp [singleton]
  refine ⟨fun a _ hab => (bij a).mapsTo hab, fun a => Or.inl (allOdd a), ?_⟩
  simpa [allOdd, Set.preimage] using fibers

-- A nonempty odd neighbor fiber detects the parity class of its source vertex.
private lemma oddFiber {A B : Type*} [Finite A] [Finite B] {F : SimpleGraph A}
    {G : SimpleGraph B} {f : A → B} (h : IsOddomorphism F G f) (a b) :
    Odd (F.neighborSet a ∩ f ⁻¹' {b}).ncard ↔ G.Adj (f a) b ∧ IsOddVertex F G f a := by
  refine ⟨fun ho => ?_, fun ⟨hb, ha⟩ => ha b hb⟩
  obtain ⟨v, hv, eq⟩ := (Set.ncard_pos (s := F.neighborSet a ∩ f ⁻¹' {b})).mp ho.pos
  have hb : G.Adj (f a) b := (show f v = b from eq) ▸ h.1 a v hv
  exact ⟨hb, (h.2.1 a).resolve_right fun he => (Nat.not_odd_iff_even.mpr (he b hb)) ho⟩

private lemma compOdd {A B C : Type*} [Finite A] [Finite B] [Finite C]
    {F : SimpleGraph A} {G : SimpleGraph B} {H : SimpleGraph C} {f : A → B} {g : B → C}
    (hf : IsOddomorphism F G f) (hg : IsOddomorphism G H g) : IsOddomorphism F H (g ∘ f) := by
  have counts (a c) (hc : H.Adj (g (f a)) c) :
      Odd (F.neighborSet a ∩ (g ∘ f) ⁻¹' {c}).ncard ↔
      IsOddVertex F G f a ∧ IsOddVertex G H g (f a) := by
    change Odd (F.neighborSet a ∩ f ⁻¹' (g ⁻¹' {c})).ncard ↔ _
    rw [oddRestrictedPreimage]
    simp only [oddFiber hf]
    by_cases ha : IsOddVertex F G f a
    · simpa [ha, Set.inter_def, Set.preimage, and_comm, hc, SimpleGraph.mem_neighborSet]
        using oddFiber hg (f a) c
    · simp [ha]
  have verts (a) : IsOddVertex F H (g ∘ f) a ↔ IsOddVertex F G f a ∧ IsOddVertex G H g (f a) := by
    by_cases ha : ∃ c, H.Adj (g (f a)) c
    · obtain ⟨c, hc⟩ := ha
      exact ⟨fun ho => (counts a c hc).1 (ho c hc), fun ho c hc => (counts a c hc).2 ho⟩
    · exact ⟨fun _ => ⟨fun b hb => (ha ⟨_, hg.1 _ _ hb⟩).elim, fun c hc => (ha ⟨c,hc⟩).elim⟩,
        fun _ c hc => (ha ⟨c,hc⟩).elim⟩
  refine ⟨fun a b hab => hg.1 _ _ (hf.1 a b hab), fun a => ?_, fun c => ?_⟩
  · by_cases ha : IsOddVertex F H (g ∘ f) a
    · exact Or.inl ha
    · exact Or.inr fun c hc => Nat.not_odd_iff_even.mp (fun ho => ha ((verts a).2 ((counts a c hc).1 ho)))
  -- Over an odd vertex of the second graph, the first odd vertices form an odd fiber.
  · let S := {a | IsOddVertex F G f a}
    let T := {b | g b = c ∧ IsOddVertex G H g b}
    have eq : {a | (g ∘ f) a = c ∧ IsOddVertex F H (g ∘ f) a} = S ∩ f ⁻¹' T := by
      ext; simp [S, T, verts, and_left_comm]
    have fibers b : Odd (S ∩ f ⁻¹' {b}).ncard := by
      simpa [S, Set.inter_def, and_comm] using hf.2.2 b
    rw [eq, oddRestrictedPreimage]
    simpa [fibers, T] using hg.2.2 c

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10321.main := by
  intro A B C _ _ _ F G H
  refine ⟨coverOdd ⟨Function.surjective_id, fun _ => Set.bijOn_id _, by simp⟩,
    fun _ h => coverOdd h, fun f a _ ha => ?_, fun _ _ => compOdd⟩
  apply le_trans (Set.ncard_le_ncard (t := f '' F.neighborSet a) ?_) (Set.ncard_image_le (Set.toFinite _))
  intro v hv
  obtain ⟨b, hb, he⟩ := (Set.ncard_pos (s := F.neighborSet a ∩ f ⁻¹' {v})).mp (ha v hv).pos
  exact ⟨b, hb, he⟩
