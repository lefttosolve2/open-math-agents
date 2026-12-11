import OMAStatements.S_mo_230576

open OMA.S_mo_230576
namespace OMA.P_mo_230576

lemma inf_top {L : Type} (F : Frame L) (x : L) :
    F.inf x F.top = x :=
  F.le_antisymm (F.inf_le_left _ _) (F.le_inf (F.le_refl _) (F.le_top _))

lemma top_inf {L : Type} (F : Frame L) (x : L) :
    F.inf F.top x = x :=
  F.le_antisymm (F.inf_le_right _ _) (F.le_inf (F.le_top _) (F.le_refl _))

lemma principal {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (b : L) : IsRelIdeal f (fun a => FL.le a b) := by
  refine ⟨⟨FL.bot_le _, ?_, ?_⟩, ?_⟩
  · intro a c h ac
    exact FL.le_trans h ac
  · intro a c ha hc
    exact FL.sup_le ha hc
  · intro x S h
    change FL.le (FL.inf x (FL.sSup _)) b
    rw [FL.inf_sSup_eq]
    apply FL.sSup_le
    rintro z ⟨s, ⟨u, hu, rfl⟩, rfl⟩
    exact h u hu

lemma rel_bound {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (a b : L) (h : RelWayBelow f a b) : FL.le a b :=
  h _ (principal f b) (FL.le_sSup (FL.le_refl b))

lemma way_bound {L : Type} (F : Frame L) (a b : L) (h : WayBelow F a b) :
    F.le a b := by
  apply h (fun c => F.le c b)
  · exact ⟨F.bot_le _, fun h₁ h₂ => F.le_trans h₁ h₂, fun h₁ h₂ => F.sup_le h₁ h₂⟩
  · exact F.le_sSup (F.le_refl b)

lemma terminal_ideal {L : Type} (F : Frame L) (I : L → Prop)
    (hI : IsIdeal F I) : IsRelIdeal (terminalHom F) I := by
  classical
  refine ⟨hI, ?_⟩
  intro x S h
  by_cases ht : ∃ p, S p ∧ p
  · obtain ⟨p, hp, hp'⟩ := ht
    have he : p = True := propext ⟨fun _ => trivial, fun _ => hp'⟩
    subst p
    have hx := h True hp
    change I (F.inf x ((terminalHom F).toFun propFrame.top)) at hx
    rw [(terminalHom F).map_top] at hx
    rw [inf_top] at hx
    exact hI.2.1 (F.inf_le_left _ _) hx
  · apply hI.2.1 _ hI.1
    apply F.le_trans (F.inf_le_right _ _)
    apply F.sSup_le
    rintro y ⟨p, hp, rfl⟩
    change F.le (F.sSup (fun z => p ∧ z = F.top)) F.bot
    apply F.sSup_le
    intro z hz
    exact (ht ⟨p, hp, hz.1⟩).elim

lemma compare_terminal {L : Type} (F : Frame L) (a b : L) :
    RelWayBelow (terminalHom F) a b ↔ WayBelow F a b := by
  constructor
  · intro h I hI hb
    exact h I (terminal_ideal F I hI) hb
  · intro h I hI hb
    exact h I hI.1 hb

lemma compact_rel {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (h : ∀ x, RelWayBelow f x x) :
    IsRelLocallyCompact f := by
  intro b
  exact FL.le_antisymm (FL.le_sSup (h b)) (FL.sSup_le (fun a ha => rel_bound f a b ha))

lemma compact_way {L : Type} (F : Frame L) (h : ∀ x, WayBelow F x x) :
    IsLocallyCompact F := by
  intro b
  exact F.le_antisymm (F.le_sSup (h b)) (F.sSup_le (fun a ha => way_bound F a b ha))

lemma list_bound {L : Type} (F : Frame L) (I : L → Prop) (hI : IsIdeal F I)
    (xs : List L) : ∃ y, I y ∧ ∀ x, x ∈ xs → I x → F.le x y := by
  classical
  induction xs with
  | nil =>
    exact ⟨F.bot, hI.1, fun x hx => False.elim (by simpa using hx)⟩
  | cons a xs ih =>
    obtain ⟨y, hy, hb⟩ := ih
    by_cases ha : I a
    · refine ⟨F.sup a y, hI.2.2 ha hy, ?_⟩
      intro x hx hix
      rcases List.mem_cons.mp hx with rfl | hx
      · exact F.le_sup_left _ _
      · exact F.le_trans (hb x hx hix) (F.le_sup_right _ _)
    · refine ⟨y, hy, ?_⟩
      intro x hx hix
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (ha hix).elim
      · exact hb x hx hix

end OMA.P_mo_230576

open OMA.P_mo_230576

theorem OMA.solution : type_of% @OMA.S_mo_230576.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M L FM FL f
    refine ⟨rel_bound f, ?_, ?_, ?_, ?_⟩
    · intro a' a b b' ha h hb I hI hcov
      exact hI.1.2.1 ha (h I hI (FL.le_trans hb hcov))
    · intro b I hI hb
      exact hI.1.1
    · intro a₁ a₂ b h₁ h₂ I hI hb
      exact hI.1.2.2 (h₁ I hI hb) (h₂ I hI hb)
    · intro x b S h I hI hb
      rw [f.map_sSup]
      exact hI.2 x S (fun u hu => h u hu I hI hb)
  · intro M L FM FL f a b h I hI hb
    exact h I hI.1 hb
  · intro L FL
    refine ⟨compare_terminal FL, ?_⟩
    have eq (b : L) : (fun a => RelWayBelow (terminalHom FL) a b) =
        (fun a => WayBelow FL a b) := funext fun a => propext (compare_terminal FL a b)
    constructor <;> intro h b
    · rw [← eq]
      exact h b
    · rw [eq]
      exact h b
  · intro N M L FN FM FL f g a b h I hI hb
    apply h I _ hb
    refine ⟨hI.1, ?_⟩
    intro x S hh
    let T : M → Prop := fun u => ∃ v, S v ∧ u = g.toFun v
    have he : (fun y => ∃ v, S v ∧ y = (compHom f g).toFun v) =
        (fun y => ∃ u, T u ∧ y = f.toFun u) := by
      funext y
      apply propext
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨g.toFun v, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, rfl⟩
    rw [he]
    apply hI.2
    rintro u ⟨v, hv, rfl⟩
    exact hh v hv
  · intro M L FM FL f hf
    have hs (x : L) : RelWayBelow f x x := by
      intro I hI hb
      apply hI.1.2.1 hb
      let S : M → Prop := fun u => I (f.toFun u)
      have he : (fun y => ∃ u, S u ∧ y = f.toFun u) = I := by
        funext y
        apply propext
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hy
          obtain ⟨u, rfl⟩ := hf y
          exact ⟨u, hy, rfl⟩
      have hh := hI.2 FL.top S (fun u hu => by rw [top_inf]; exact hu)
      rw [he, top_inf] at hh
      exact hh
    exact ⟨hs, compact_rel f hs⟩
  · intro M L FM FL f hfin
    have hs (x : L) : WayBelow FL x x := by
      intro I hI hb
      obtain ⟨xs, hxs⟩ := hfin
      obtain ⟨y, hy, hbound⟩ := list_bound FL I hI xs
      exact hI.2.1 (FL.le_trans hb (FL.sSup_le fun z hz => hbound z (hxs z) hz)) hy
    exact ⟨hs, compact_way FL hs, compact_rel f (fun x I hI hb => hs x I hI.1 hb)⟩
