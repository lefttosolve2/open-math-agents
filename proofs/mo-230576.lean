-- Upstream: statements/mo-230576.lean (declaration OMA.S_mo_230576.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_230576
import Mathlib

namespace OMA.S_mo_230576

theorem principal_rel {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) (b : L) :
    IsRelIdeal f (fun x => FL.le x b) := by
  refine ⟨⟨FL.bot_le b, fun hab hb => FL.le_trans hab hb, fun ha hb => FL.sup_le ha hb⟩, ?_⟩
  intro x S hS
  show FL.le _ b
  rw [FL.inf_sSup_eq]
  apply FL.sSup_le
  rintro z ⟨s, ⟨u, hu, rfl⟩, rfl⟩
  exact hS u hu

theorem rwb_le {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) {a b : L}
    (h : RelWayBelow f a b) : FL.le a b :=
  h _ (principal_rel f b) (FL.le_sSup (FL.le_refl b))

theorem part1 {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) :
    (∀ a b, RelWayBelow f a b → FL.le a b) ∧
      (∀ a' a b b', FL.le a' a → RelWayBelow f a b → FL.le b b' → RelWayBelow f a' b') ∧
      (∀ b, RelWayBelow f FL.bot b) ∧
      (∀ a₁ a₂ b, RelWayBelow f a₁ b → RelWayBelow f a₂ b → RelWayBelow f (FL.sup a₁ a₂) b) ∧
      (∀ (x b : L) (S : M → Prop),
        (∀ u, S u → RelWayBelow f (FL.inf x (f.toFun u)) b) →
        RelWayBelow f (FL.inf x (f.toFun (FM.sSup S))) b) := by
  refine ⟨fun a b h => rwb_le f h, ?_, ?_, ?_, ?_⟩
  · intro a' a b b' ha h hb I hI hb'
    exact hI.1.2.1 ha (h I hI (FL.le_trans hb hb'))
  · intro b I hI _
    exact hI.1.1
  · intro a₁ a₂ b h₁ h₂ I hI hb
    exact hI.1.2.2 (h₁ I hI hb) (h₂ I hI hb)
  · intro x b S hS I hI hb
    rw [f.map_sSup]
    exact hI.2 x S (fun u hu => hS u hu I hI hb)

theorem ideal_rel_terminal {L : Type} (FL : Frame L) (I : L → Prop) (hI : IsIdeal FL I) :
    IsRelIdeal (terminalHom FL) I := by
  refine ⟨hI, ?_⟩
  intro x S hS
  by_cases h : ∃ u, S u ∧ u
  · obtain ⟨u, hSu, hu⟩ := h
    apply hI.2.1 _ (hS u hSu)
    apply FL.le_inf (FL.inf_le_left _ _)
    apply FL.le_trans (FL.inf_le_right _ _)
    apply FL.le_trans (FL.le_top _)
    exact FL.le_sSup (S := fun y => u ∧ y = FL.top) ⟨hu, rfl⟩
  · apply hI.2.1 _ hI.1
    apply FL.le_trans (FL.inf_le_right _ _)
    apply FL.sSup_le
    rintro y ⟨u, hSu, rfl⟩
    apply FL.sSup_le (S := fun y => u ∧ y = FL.top)
    rintro z ⟨hu, _⟩
    exact absurd ⟨u, hSu, hu⟩ h

theorem part3 {L : Type} (FL : Frame L) :
    (∀ a b, RelWayBelow (terminalHom FL) a b ↔ WayBelow FL a b) ∧
      (IsRelLocallyCompact (terminalHom FL) ↔ IsLocallyCompact FL) := by
  have key : ∀ a b, RelWayBelow (terminalHom FL) a b ↔ WayBelow FL a b := fun a b =>
    ⟨fun h I hI hb => h I (ideal_rel_terminal FL I hI) hb, fun h I hI hb => h I hI.1 hb⟩
  refine ⟨key, ?_⟩
  have e : ∀ b, (fun a => RelWayBelow (terminalHom FL) a b) = (fun a => WayBelow FL a b) :=
    fun b => funext fun a => propext (key a b)
  constructor
  · intro h b
    have := h b
    rw [e b] at this
    exact this
  · intro h b
    have := h b
    rw [← e b] at this
    exact this

theorem part4 {N M L : Type} {FN : Frame N} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (g : FrameHom FN FM) (a b : L) :
    RelWayBelow (compHom f g) a b → RelWayBelow f a b := by
  intro h I hI hb
  refine h I ⟨hI.1, fun x S hS => ?_⟩ hb
  have := hI.2 x (fun v => ∃ u, S u ∧ v = g.toFun u) (fun v ⟨u, hu, hv⟩ => by
    subst hv
    exact hS u hu)
  have e : (fun y => ∃ v, (∃ u, S u ∧ v = g.toFun u) ∧ y = f.toFun v) =
      (fun y => ∃ u, S u ∧ y = (compHom f g).toFun u) := by
    funext y
    apply propext
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, hy⟩
      exact ⟨u, hu, hy⟩
    · rintro ⟨u, hu, hy⟩
      exact ⟨g.toFun u, ⟨u, hu, rfl⟩, hy⟩
  rw [e] at this
  exact this

theorem part5 {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL)
    (hsurj : ∀ y : L, ∃ u : M, f.toFun u = y) :
    (∀ x : L, RelWayBelow f x x) ∧ IsRelLocallyCompact f := by
  have hxx : ∀ x, RelWayBelow f x x := by
    intro x I hI hx
    have h1 := hI.2 x (fun u => I (f.toFun u)) (fun u hu => hI.1.2.1 (FL.inf_le_right _ _) hu)
    apply hI.1.2.1 _ h1
    apply FL.le_inf (FL.le_refl x)
    apply FL.le_trans hx
    apply FL.sSup_le
    intro a ha
    obtain ⟨u, hu⟩ := hsurj a
    exact FL.le_sSup ⟨u, by rw [hu]; exact ha, hu.symm⟩
  exact ⟨hxx, fun b => FL.le_antisymm (FL.le_sSup (hxx b)) (FL.sSup_le fun a h => rwb_le f h)⟩

theorem fin_ideal {L : Type} (FL : Frame L) (I : L → Prop) (hI : IsIdeal FL I) :
    ∀ l : List L, ∃ s, I s ∧ ∀ a ∈ l, I a → FL.le a s
  | [] => ⟨FL.bot, hI.1, fun a ha => by simp at ha⟩
  | a :: l => by
    obtain ⟨s, hs, hl⟩ := fin_ideal FL I hI l
    by_cases ha : I a
    · refine ⟨FL.sup a s, hI.2.2 ha hs, fun b hb hIb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact FL.le_sup_left _ _
      · exact FL.le_trans (hl b hb hIb) (FL.le_sup_right _ _)
    · refine ⟨s, hs, fun b hb hIb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hIb ha
      · exact hl b hb hIb

theorem part6 {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL)
    (hfin : IsFiniteType L) :
    (∀ x : L, WayBelow FL x x) ∧ IsLocallyCompact FL ∧ IsRelLocallyCompact f := by
  obtain ⟨elems, hall⟩ := hfin
  have hxx : ∀ x, WayBelow FL x x := by
    intro x I hI hx
    obtain ⟨s, hs, hle⟩ := fin_ideal FL I hI elems
    exact hI.2.1 (FL.le_trans hx (FL.sSup_le fun a ha => hle a (hall a) ha)) hs
  refine ⟨hxx, fun b => FL.le_antisymm (FL.le_sSup (hxx b))
      (FL.sSup_le fun a h => rwb_le f (fun I hI hb => h I hI.1 hb)),
    fun b => FL.le_antisymm (FL.le_sSup (fun I hI hb => hxx b I hI.1 hb))
      (FL.sSup_le fun a h => rwb_le f h)⟩

end OMA.S_mo_230576

open OMA.S_mo_230576 in
theorem OMA.solution : type_of% @OMA.S_mo_230576.main :=
  ⟨fun f => part1 f, fun f _ _ h I hI hb => h I hI.1 hb, fun FL => part3 FL,
    fun f g a b => part4 f g a b, fun f h => part5 f h, fun f h => part6 f h⟩
