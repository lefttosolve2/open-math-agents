import OMAStatements.S_mo_85826
open OMA.S_mo_85826
namespace OMAAux_S_mo_85826

theorem main_aux : ∀ (n : ℕ) [NeZero n] (p : PMF (Fin (n + 1))),
    ∃ P : PMF (SimpleGraph (Sum (ZMod n) (ZMod n))),
      ∀ v, P.map (degreeOf · v) = p.map Fin.val  := by
  intro n _ p
  obtain ⟨G, hG⟩ : ∃ G : Fin (n+1) → SimpleGraph (Sum (ZMod n) (ZMod n)), ∀ d x y, (G d).Adj x y ↔
      ((∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (b - a).val < d.val) ∨
       (∃ a b, y = Sum.inl a ∧ x = Sum.inr b ∧ (b - a).val < d.val)) := by
    refine ⟨fun d => { Adj := fun x y => ((∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (b - a).val < d.val) ∨
       (∃ a b, y = Sum.inl a ∧ x = Sum.inr b ∧ (b - a).val < d.val)), symm := ⟨?_⟩, loopless := ⟨?_⟩ },
       fun _ _ _ => Iff.rfl⟩
    · rintro x y (h | h)
      · exact Or.inr h
      · exact Or.inl h
    · rintro x (⟨a, b, h1, h2, _⟩ | ⟨a, b, h1, h2, _⟩)
      · rw [h1] at h2; exact Sum.inl_ne_inr h2
      · rw [h1] at h2; exact Sum.inl_ne_inr h2
  refine ⟨p.map G, fun v => ?_⟩
  rw [PMF.map_comp]
  congr 1
  funext d
  show degreeOf (G d) v = d.val
  have hcount : Nat.card {c : ZMod n // c.val < d.val} = d.val := by
    have e : {c : ZMod n // c.val < d.val} ≃ Fin d.val :=
      { toFun := fun c => ⟨c.1.val, c.2⟩
        invFun := fun i => ⟨(i.val : ZMod n), by
          rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp d.2))]; exact i.2⟩
        left_inv := fun c => Subtype.ext (ZMod.natCast_zmod_val c.1)
        right_inv := fun i => Fin.ext
          (ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp d.2))) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  unfold degreeOf
  rw [← hcount]
  symm
  rcases v with a | b
  · refine Nat.card_congr (Equiv.ofBijective
      (fun c => ⟨Sum.inr (a + c.1), (hG d _ _).mpr (Or.inl ⟨a, a + c.1, rfl, rfl, by rw [add_sub_cancel_left]; exact c.2⟩)⟩) ⟨?_, ?_⟩)
    · intro c c' h
      exact Subtype.ext (add_left_cancel (Sum.inr_injective (congrArg Subtype.val h)))
    · rintro ⟨y, hy⟩
      rcases (hG d _ _).mp hy with ⟨a', b', h1, h2, h3⟩ | ⟨a', b', _, h2, _⟩
      · have ha : a = a' := Sum.inl_injective h1
        refine ⟨⟨b' - a, by rw [ha]; exact h3⟩, Subtype.ext ?_⟩
        show Sum.inr (a + (b' - a)) = y
        rw [add_sub_cancel, h2]
      · exact absurd h2 Sum.inl_ne_inr
  · refine Nat.card_congr (Equiv.ofBijective
      (fun c => ⟨Sum.inl (b - c.1), (hG d _ _).mpr (Or.inr ⟨b - c.1, b, rfl, rfl, by rw [sub_sub_cancel]; exact c.2⟩)⟩) ⟨?_, ?_⟩)
    · intro c c' h
      exact Subtype.ext (sub_right_injective (Sum.inl_injective (congrArg Subtype.val h)))
    · rintro ⟨y, hy⟩
      rcases (hG d _ _).mp hy with ⟨a', b', h1, _, _⟩ | ⟨a', b', h1, h2, h3⟩
      · exact absurd h1 Sum.inr_ne_inl
      · have hb : b = b' := Sum.inr_injective h2
        refine ⟨⟨b - a', by rw [hb]; exact h3⟩, Subtype.ext ?_⟩
        show Sum.inl (b - (b - a')) = y
        rw [sub_sub_cancel, h1]
end OMAAux_S_mo_85826

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by exact @OMAAux_S_mo_85826.main_aux
