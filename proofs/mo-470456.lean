import OMAStatements.S_mo_470456
import Mathlib

open OMA.S_mo_470456 SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  intro V _ G H
  have hupper : ∀ (k : ℕ) (c : V → Fin k),
      (∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) →
      (crossed G H).chromaticNumber ≤ colorBound k c := by
    intro k c hc
    classical
    let α := Fin k ⊕ {x : V × V // c x.1 < c x.2}
    let f : V × V → α := fun x =>
      if h1 : c x.1 < c x.2 then Sum.inr ⟨x, h1⟩
      else if h2 : c x.2 < c x.1 then Sum.inr ⟨(x.2, x.1), h2⟩
      else Sum.inl (c x.1)
    have hf_inl : ∀ {x : V × V} {i : Fin k}, f x = Sum.inl i → c x.1 = i ∧ c x.2 = i := by
      intro x i hx
      dsimp only [f] at hx
      split_ifs at hx with h1 h2
      have h12 : c x.1 = c x.2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      have hi : c x.1 = i := Sum.inl.inj hx
      exact ⟨hi, h12.symm.trans hi⟩
    have hf_inr : ∀ {x : V × V} {p : {x : V × V // c x.1 < c x.2}},
        f x = Sum.inr p → x = p.1 ∨ (x.2, x.1) = p.1 := by
      intro x p hx
      dsimp only [f] at hx
      split_ifs at hx with h1 h2
      · left
        exact congrArg Subtype.val (Sum.inr.inj hx)
      · right
        exact congrArg Subtype.val (Sum.inr.inj hx)
    have hf : ∀ {x y : V × V}, (crossed G H).Adj x y → f x ≠ f y := by
      intro x y hxy hfeq
      rcases hxy with ⟨hne, hraw⟩
      cases hfx : f x with
      | inl i =>
        have hfy : f y = Sum.inl i := hfeq.symm.trans hfx
        obtain ⟨hx1, hx2⟩ := hf_inl hfx
        obtain ⟨hy1, hy2⟩ := hf_inl hfy
        rcases hraw with h1 | h2
        · exact hc _ _ h1 (hx1.trans hy2.symm)
        · exact hc _ _ h2 (hx2.trans hy1.symm)
      | inr p =>
        have hfy : f y = Sum.inr p := hfeq.symm.trans hfx
        have hx := hf_inr hfx
        have hy := hf_inr hfy
        have hswap : y.1 = x.2 ∧ y.2 = x.1 := by
          rcases x with ⟨a,b⟩
          rcases y with ⟨d,e⟩
          rcases hx with hx | hx <;> rcases hy with hy | hy <;>
            simp_all only [Prod.mk.injEq] <;> grind
        rcases hraw with h1 | h2
        · rw [hswap.2] at h1
          exact h1.ne rfl
        · rw [hswap.1] at h2
          exact h2.ne rfl
    have hcard : Fintype.card α = colorBound k c := by
      simp [α, colorBound, Nat.card_eq_fintype_card]
    let col : (crossed G H).Coloring α :=
      SimpleGraph.Coloring.mk f (fun hxy => hf hxy)
    simpa [hcard] using col.colorable.chromaticNumber_le
  refine ⟨?_, ?_, ?_, hupper, ?_⟩
  · constructor
    · rintro ⟨⟨a, b⟩, h | h⟩
      · exact ⟨a, b, h⟩
      · exact ⟨b, a, h⟩
    · rintro ⟨a, b, h⟩
      exact ⟨(a, b), Or.inl h⟩
  · constructor
    · rintro ⟨k, f, hf⟩ ⟨a, b, hab⟩
      exact hf (a, b) (a, b) (Or.inl hab) rfl
    · intro hno
      refine ⟨1, fun _ => ⟨0, Nat.zero_lt_one⟩, fun x y hxy => ?_⟩
      rcases hxy with h1 | h2
      · exact (hno ⟨x.1, y.2, h1⟩).elim
      · exact (hno ⟨x.2, y.1, h2⟩).elim
  · let d : (G ⊔ H) →g crossed G H :=
      { toFun := fun v => (v, v)
        map_rel' := by
          intro u v huv
          exact ⟨fun h => huv.ne (congrArg Prod.fst h), Or.inl huv⟩ }
    exact chromaticNumber_mono_of_hom d
  · intro k c hsurj hiff
    refine le_antisymm (hupper k c fun x y h => (hiff x y).mp h) ?_
    classical
    let r : Fin k → V := fun i => Classical.choose (hsurj i)
    have hr : ∀ i, c (r i) = i := fun i => Classical.choose_spec (hsurj i)
    let α := Fin k ⊕ {x : V × V // c x.1 < c x.2}
    let ι : α → V × V
      | Sum.inl i => (r i, r i)
      | Sum.inr x => x.1
    have hι_inj : Function.Injective ι := by
      intro u v huv
      have h₁ := congrArg Prod.fst huv
      have h₂ := congrArg Prod.snd huv
      rcases u with i | ⟨⟨a,b⟩,hab⟩ <;> rcases v with j | ⟨⟨d,e⟩,hde⟩ <;>
        simp only [ι] at h₁ h₂ <;> grind
    have hι_adj : ∀ {u v : α}, u ≠ v → (crossed G H).Adj (ι u) (ι v) := by
      intro u v huv
      refine ⟨fun h => huv (hι_inj h), ?_⟩
      change (G ⊔ H).Adj _ _ ∨ (G ⊔ H).Adj _ _
      simp only [hiff]
      rcases u with i | ⟨⟨a,b⟩,hab⟩ <;> rcases v with j | ⟨⟨d,e⟩,hde⟩ <;>
        simp only [ι, hr] at * <;> grind
    have hcard : Fintype.card α = colorBound k c := by
      simp [α, colorBound, Nat.card_eq_fintype_card]
    let emb : (⊤ : SimpleGraph α) →g crossed G H :=
      { toFun := ι
        map_rel' := fun h => hι_adj h }
    calc
      (colorBound k c : ℕ∞) = (Fintype.card α : ℕ∞) := by rw [hcard]
      _ = (⊤ : SimpleGraph α).chromaticNumber := chromaticNumber_top.symm
      _ ≤ (crossed G H).chromaticNumber := chromaticNumber_mono_of_hom emb
