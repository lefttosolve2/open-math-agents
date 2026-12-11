import OMAStatements.S_mo_230576

-- Crux: ∀ {M L : Type} {FM : Frame M} {FL : Frame L}
--   (f : FrameHom FM FL) (I : L → Prop),
--   (∀ y : L, ∃ u : M, f.toFun u = y) → IsRelIdeal f I → I (FL.sSup I).

open OMA.S_mo_230576

private theorem surjective_sSup_mem {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (I : L → Prop)
    (hf : ∀ y : L, ∃ u : M, f.toFun u = y) (hI : IsRelIdeal f I) :
    I (FL.sSup I) := by
  have himage : (fun y : L => ∃ u, I (f.toFun u) ∧ y = f.toFun u) = I := by
    funext y
    apply propext
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hy
      obtain ⟨u, hu⟩ := hf y
      exact ⟨u, hu.symm ▸ hy, hu.symm⟩
  have hmem := hI.2 FL.top (fun u => I (f.toFun u))
    (fun u hu => hI.1.2.1 (FL.inf_le_right FL.top (f.toFun u)) hu)
  rw [himage] at hmem
  exact hI.1.2.1 (FL.le_inf (FL.le_top _) (FL.le_refl _)) hmem

private theorem principal_isRelIdeal {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (b : L) : IsRelIdeal f (fun a => FL.le a b) := by
  refine ⟨⟨FL.bot_le b, ?_, ?_⟩, ?_⟩
  · intro a c hac hcb
    exact FL.le_trans hac hcb
  · intro a c hab hcb
    exact FL.sup_le hab hcb
  · intro x S h
    rw [FL.inf_sSup_eq]
    apply FL.sSup_le
    rintro z ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    exact h u hu

private theorem rel_le {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (a b : L) (hab : RelWayBelow f a b) : FL.le a b := by
  exact hab (fun z => FL.le z b) (principal_isRelIdeal f b) (FL.le_sSup (FL.le_refl b))

private theorem wayBelow_rel {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (a b : L) (hab : WayBelow FL a b) : RelWayBelow f a b :=
  fun I hI hb => hab I hI.1 hb

private theorem terminal_isRelIdeal {L : Type} (FL : Frame L)
    (I : L → Prop) (hI : IsIdeal FL I) : IsRelIdeal (terminalHom FL) I := by
  classical
  refine ⟨hI, ?_⟩
  intro x S h
  by_cases hex : ∃ p, S p ∧ p
  · obtain ⟨p, hp, htrue⟩ := hex
    have htop : (terminalHom FL).toFun p = FL.top := by
      apply FL.le_antisymm (FL.le_top _)
      exact FL.le_sSup ⟨htrue, rfl⟩
    refine hI.2.1 ?_ (h p hp)
    rw [htop]
    exact FL.le_inf (FL.inf_le_left _ _) (FL.le_top _)
  · refine hI.2.1 ?_ hI.1
    apply FL.le_trans (FL.inf_le_right _ _)
    apply FL.sSup_le
    rintro y ⟨p, hp, rfl⟩
    change FL.le (FL.sSup (fun z => p ∧ z = FL.top)) FL.bot
    exact FL.sSup_le (fun _ hz => (hex ⟨p, hp, hz.1⟩).elim)

private theorem comp_isRelIdeal {N M L : Type} {FN : Frame N} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (g : FrameHom FN FM)
    (I : L → Prop) (hI : IsRelIdeal f I) : IsRelIdeal (compHom f g) I := by
  refine ⟨hI.1, ?_⟩
  intro x S h
  let T : M → Prop := fun v => ∃ u, S u ∧ v = g.toFun u
  have himage : (fun y : L => ∃ v, T v ∧ y = f.toFun v) =
      (fun y : L => ∃ u, S u ∧ y = (compHom f g).toFun u) := by
    funext y
    apply propext
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, hy⟩
      exact ⟨u, hu, hy⟩
    · rintro ⟨u, hu, hy⟩
      exact ⟨g.toFun u, ⟨u, hu, rfl⟩, hy⟩
  rw [← himage]
  apply hI.2 x T
  rintro v ⟨u, hu, rfl⟩
  exact h u hu

private theorem ideal_list_bound {L : Type} (FL : Frame L) (I : L → Prop)
    (hI : IsIdeal FL I) (elems : List L) :
    ∃ b, I b ∧ ∀ a ∈ elems, I a → FL.le a b := by
  classical
  induction elems with
  | nil =>
    refine ⟨FL.bot, hI.1, ?_⟩
    intro a ha
    cases ha
  | cons c elems ih =>
    obtain ⟨b, hb, hbound⟩ := ih
    by_cases hc : I c
    · refine ⟨FL.sup c b, hI.2.2 hc hb, ?_⟩
      intro a ha hIa
      rcases List.mem_cons.mp ha with rfl | ha
      · exact FL.le_sup_left _ _
      · exact FL.le_trans (hbound a ha hIa) (FL.le_sup_right _ _)
    · refine ⟨b, hb, ?_⟩
      intro a ha hIa
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (hc hIa).elim
      · exact hbound a ha hIa

private theorem eq_sSup_of_refl_and_le {L : Type} (FL : Frame L) (R : L → L → Prop)
    (hrefl : ∀ x, R x x) (hle : ∀ a b, R a b → FL.le a b) (b : L) :
    b = FL.sSup (fun a => R a b) :=
  FL.le_antisymm (FL.le_sSup (hrefl b)) (FL.sSup_le (fun a ha => hle a b ha))

theorem OMA.solution : type_of% @OMA.S_mo_230576.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M L FM FL f
    refine ⟨rel_le f, ?_, ?_, ?_, ?_⟩
    · intro a' a b b' haa hab hbb I hI hb
      exact hI.1.2.1 haa (hab I hI (FL.le_trans hbb hb))
    · intro b I hI hb
      exact hI.1.1
    · intro a₁ a₂ b h₁ h₂ I hI hb
      exact hI.1.2.2 (h₁ I hI hb) (h₂ I hI hb)
    · intro x b S h I hI hb
      rw [f.map_sSup]
      exact hI.2 x S (fun u hu => h u hu I hI hb)
  · intro M L FM FL f
    exact wayBelow_rel f
  · intro L FL
    have hequiv (a b : L) : RelWayBelow (terminalHom FL) a b ↔ WayBelow FL a b :=
      ⟨fun h I hI hb => h I (terminal_isRelIdeal FL I hI) hb,
        wayBelow_rel (terminalHom FL) a b⟩
    refine ⟨hequiv, ?_⟩
    constructor
    · intro h b
      simpa only [hequiv] using h b
    · intro h b
      simpa only [hequiv] using h b
  · intro N M L FN FM FL f g a b hab I hI hb
    exact hab I (comp_isRelIdeal f g I hI) hb
  · intro M L FM FL f hf
    have hrefl (x : L) : RelWayBelow f x x :=
      fun I hI hx => hI.1.2.1 hx (surjective_sSup_mem f I hf hI)
    exact ⟨hrefl, eq_sSup_of_refl_and_le FL (RelWayBelow f) hrefl (rel_le f)⟩
  · intro M L FM FL f hfin
    obtain ⟨elems, hall⟩ := hfin
    have hrefl (x : L) : WayBelow FL x x := by
      intro I hI hx
      obtain ⟨b, hb, hbound⟩ := ideal_list_bound FL I hI elems
      exact hI.2.1 (FL.le_trans hx (FL.sSup_le (fun a ha => hbound a (hall a) ha))) hb
    refine ⟨hrefl, ?_, ?_⟩
    · apply eq_sSup_of_refl_and_le FL (WayBelow FL) hrefl
      intro a b hab
      exact rel_le (terminalHom FL) a b (wayBelow_rel (terminalHom FL) a b hab)
    · exact eq_sSup_of_refl_and_le FL (RelWayBelow f)
        (fun x => wayBelow_rel f x x (hrefl x)) (rel_le f)
