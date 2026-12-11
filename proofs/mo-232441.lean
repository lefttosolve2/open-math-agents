import OMAStatements.S_mo_232441
import Mathlib

-- Problem: mo-232441
-- Upstream: https://mathoverflow.net/questions/232441
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_232441

open OMA.S_mo_232441

theorem lift_connected (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : S_mo_232441.IsClosedMap f) (hs : IsSurjective f) (hf : HasConnectedFibers f)
    (S : Y.Carrier → Prop) (hS : S_mo_232441.IsConnected Y S) :
    S_mo_232441.IsConnected X (preimage f S) := by
  intro A B hA hB hcover hdisj hleft hright
  refine hS (image f A) (image f B) (hc A hA) (hc B hB) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨x, rfl⟩ := hs y
    rcases hcover x hy with ha | hb
    · exact Or.inl ⟨x, ha, rfl⟩
    · exact Or.inr ⟨x, hb, rfl⟩
  · intro y hy hh
    obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := hh
    exact hf y A B hA hB
      (fun x hx => hcover x (show S (f x) from hx.symm ▸ hy))
      (fun x hx => hdisj x (show S (f x) from hx.symm ▸ hy))
      ⟨a, hfa, ha⟩ ⟨b, hfb, hb⟩
  · obtain ⟨x, hx, ha⟩ := hleft
    exact ⟨f x, hx, x, ha, rfl⟩
  · obtain ⟨x, hx, hb⟩ := hright
    exact ⟨f x, hx, x, hb, rfl⟩

def bridgeSpace : TopSpace where
  Carrier := Option Bool
  IsClosed := fun C => C none → ∀ x, C x
  closed_empty := by intro h; exact False.elim h
  closed_univ := by intro _ _; trivial
  closed_union := by
    intro A B hA hB h x
    rcases h with ha | hb
    · exact Or.inl (hA ha x)
    · exact Or.inr (hB hb x)
  closed_sInter := by
    intro F hF h x C hC
    exact hF C hC (h C hC) x

def pointSpace : TopSpace where
  Carrier := Unit
  IsClosed := fun _ => True
  closed_empty := trivial
  closed_univ := trivial
  closed_union := by intros; trivial
  closed_sInter := by intros; trivial

theorem saturation_example : ∃ (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (Z : X.Carrier → Prop),
    IsContinuous f ∧ S_mo_232441.IsClosedMap f ∧ IsSurjective f ∧ HasConnectedFibers f ∧
      S_mo_232441.IsConnected Y (image f Z) ∧ ¬ S_mo_232441.IsConnected X Z := by
  refine ⟨bridgeSpace, pointSpace, fun _ => (), fun x => x = some false ∨ x = some true,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C _ h _
    exact h
  · intro C hC
    exact True.intro
  · intro y
    cases y
    exact ⟨none, rfl⟩
  · intro y A B hA hB hcover hdisj hleft hright
    cases y
    rcases hcover none rfl with ha | hb
    · obtain ⟨x, hx, hbx⟩ := hright
      exact hdisj x hx ⟨hA ha x, hbx⟩
    · obtain ⟨x, hx, hax⟩ := hleft
      exact hdisj x hx ⟨hax, hB hb x⟩
  · intro A B _ _ _ hdisj hleft hright
    obtain ⟨a, ha, hax⟩ := hleft
    obtain ⟨b, _, hbx⟩ := hright
    cases a
    cases b
    exact hdisj () ha ⟨hax, hbx⟩
  · intro h
    refine h (fun x => x = some false) (fun x => x = some true) ?_ ?_
      (fun _ hx => hx) ?_ ⟨some false, Or.inl rfl, rfl⟩ ⟨some true, Or.inr rfl, rfl⟩
    · intro hnone
      cases hnone
    · intro hnone
      cases hnone
    · intro x _ ⟨ha, hb⟩
      rw [ha] at hb
      cases hb

theorem connected_image (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : IsContinuous f) (S : X.Carrier → Prop)
    (hS : S_mo_232441.IsConnected X S) : S_mo_232441.IsConnected Y (image f S) := by
  intro A B hA hB hcover hdisj hleft hright
  refine hS (preimage f A) (preimage f B) (hc A hA) (hc B hB)
    (fun x hx => hcover (f x) ⟨x, hx, rfl⟩)
    (fun x hx => hdisj (f x) ⟨x, hx, rfl⟩) ?_ ?_
  · obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hleft
    exact ⟨x, hx, hy⟩
  · obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hright
    exact ⟨x, hx, hy⟩

theorem image_preimage_eq {α β : Type} (f : α → β) (hs : IsSurjective f)
    (S : β → Prop) : image f (preimage f S) = S := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, hy, rfl⟩

theorem disconnected_preimage (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : IsContinuous f) (hs : IsSurjective f) (S : Y.Carrier → Prop)
    (hS : ¬ S_mo_232441.IsConnected Y S) :
    ¬ S_mo_232441.IsConnected X (preimage f S) := by
  intro h
  apply hS
  rw [← image_preimage_eq f hs S]
  exact connected_image X Y f hc _ h

theorem closed_list (Y : TopSpace) (ht : S_mo_232441.IsT1 Y) (l : List Y.Carrier) :
    Y.IsClosed (listSet l) := by
  induction l with
  | nil =>
    convert Y.closed_empty using 1
    funext x
    simp [listSet]
  | cons a l ih =>
    have h := Y.closed_union (fun z => z = a) (listSet l) (ht a) ih
    convert h using 1
    funext x
    simp [listSet]

theorem disconnected_list (Y : TopSpace) (ht : S_mo_232441.IsT1 Y)
    (l : List Y.Carrier) (a b : Y.Carrier) (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : ¬ S_mo_232441.IsConnected Y (listSet l) := by
  classical
  intro h
  refine h (fun x => x = a) (listSet (l.filter (fun x => x ≠ a)))
    (ht a) (closed_list Y ht _) ?_ ?_ ⟨a, ha, rfl⟩ ?_
  · intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (by simpa [listSet, hxa] using hx)
  · intro x _ ⟨hxa, hx⟩
    simp [listSet, hxa] at hx
  · exact ⟨b, hb, by simp [listSet, hb, Ne.symm hab]⟩

theorem part_one : Part1 := by
  refine ⟨lift_connected, saturation_example, ?_⟩
  intro α β γ f g H
  refine ⟨rfl, ?_⟩
  intro hs y
  exact Iff.of_eq (congrFun (image_preimage_eq f hs (preimage g H)) y)

theorem part_two : Part2 := by
  intro D hdim H hH
  exact lift_connected D.X D.X' D.f' D.f'_closed D.f'_surj D.f'_conn_fibers
    (preimage D.g H) (D.ample_connected (D.dim_eq.symm ▸ hdim) _ (D.pullback_ample H hH))

theorem part_three : Part3 := by
  refine ⟨disconnected_preimage, disconnected_list, ?_⟩
  intro X Y f hc hs ht l a b ha hb hab
  exact disconnected_preimage X Y f hc hs _ (disconnected_list Y ht l a b ha hb hab)

theorem part_four : Part4 := by
  refine ⟨connected_image, ?_⟩
  intro X Y Z f g hfc hfl hfs hff hgc hgl hgs hgf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    exact hfc _ (hgc C hC)
  · intro C hC
    have h := hgl _ (hfl C hC)
    have heq : image g (image f C) = image (fun x => g (f x)) C := by
      funext z
      apply propext
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, hx, hy⟩
      · rintro ⟨x, hx, hz⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, hz⟩
    change Z.IsClosed (image (fun x => g (f x)) C)
    rw [← heq]
    exact h
  · intro z
    obtain ⟨y, rfl⟩ := hgs z
    obtain ⟨x, rfl⟩ := hfs y
    exact ⟨x, rfl⟩
  · intro z
    exact lift_connected X Y f hfl hfs hff _ (hgf z)

end OMA.Aux_mo_232441

theorem OMA.solution : type_of% @OMA.S_mo_232441.main := by
  exact ⟨OMA.Aux_mo_232441.part_one, OMA.Aux_mo_232441.part_two,
    OMA.Aux_mo_232441.part_three, OMA.Aux_mo_232441.part_four⟩
