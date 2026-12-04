import OMAStatements.S_mo_470456

namespace OMA.X_mo_470456

open OMA.S_mo_470456 SimpleGraph

private abbrev Inc {V : Type} {k : ℕ} (c : V → Fin k) :=
  {x : V × V // c x.1 < c x.2}

private def key {V : Type} {k : ℕ} (c : V → Fin k) (x : V × V) : Fin k ⊕ Inc c :=
  if h : c x.1 < c x.2 then .inr ⟨x,h⟩
  else if h : c x.2 < c x.1 then .inr ⟨x.swap,h⟩
  else .inl (c x.1)

private theorem reverse_nonadj {V : Type} (G H : SimpleGraph V) (x : V × V) :
    ¬ (crossed G H).Adj x x.swap := by
  rintro ⟨_,hr⟩
  exact hr.elim (fun ha => (G ⊔ H).irrefl ha)
    (fun ha => (G ⊔ H).irrefl ha)

private theorem upper {V : Type} [Fintype V] (G H : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  classical
  let : Fintype (Inc c) := Fintype.ofFinite _
  let coloring : (crossed G H).Coloring (Fin k ⊕ Inc c) :=
    Coloring.mk (key c) (by
      intro x y hxy he
      have nonedge (h : x.swap = y) : False := by
        subst y
        exact reverse_nonadj G H x hxy
      by_cases hx : c x.1 < c x.2
      · by_cases hy : c y.1 < c y.2
        · simp only [key, dif_pos hx, dif_pos hy, Sum.inr.injEq] at he
          exact hxy.1 (congrArg (fun z : Inc c => z.val) he)
        · by_cases hy' : c y.2 < c y.1
          · simp only [key, dif_pos hx, dif_neg hy, dif_pos hy', Sum.inr.injEq] at he
            have hh : x = y.swap := congrArg (fun z : Inc c => z.val) he
            exact nonedge (by simpa using congrArg Prod.swap hh)
          · simp [key, hx, hy, hy'] at he
      · by_cases hx' : c x.2 < c x.1
        · by_cases hy : c y.1 < c y.2
          · simp only [key, dif_neg hx, dif_pos hx', dif_pos hy, Sum.inr.injEq] at he
            exact nonedge (congrArg (fun z : Inc c => z.val) he)
          · by_cases hy' : c y.2 < c y.1
            · simp only [key, dif_neg hx, dif_pos hx', dif_neg hy, dif_pos hy', Sum.inr.injEq] at he
              exact hxy.1 (Prod.swap_injective (congrArg (fun z : Inc c => z.val) he))
            · simp [key, hx, hx', hy, hy'] at he
        · by_cases hy : c y.1 < c y.2
          · simp [key, hx, hx', hy] at he
          · by_cases hy' : c y.2 < c y.1
            · simp [key, hx, hx', hy, hy'] at he
            · simp only [key, dif_neg hx, dif_neg hx', dif_neg hy, dif_neg hy',
                Sum.inl.injEq] at he
              have hxe : c x.1 = c x.2 := le_antisymm (le_of_not_gt hx') (le_of_not_gt hx)
              have hye : c y.1 = c y.2 := le_antisymm (le_of_not_gt hy') (le_of_not_gt hy)
              exact hxy.2.elim
                (fun ha => hc _ _ ha (he.trans hye))
                (fun ha => hc _ _ ha (hxe.symm.trans he)))
  have h := coloring.colorable.chromaticNumber_le
  rwa [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card] at h

private theorem lower {V : Type} [Fintype V] (G H : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (hs : Function.Surjective c)
    (hc : ∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) :
    (colorBound k c : ℕ∞) ≤ (crossed G H).chromaticNumber := by
  classical
  let : Fintype (Inc c) := Fintype.ofFinite _
  choose r hr using hs
  let q : Fin k ⊕ Inc c → V × V := Sum.elim (fun i => (r i,r i)) Subtype.val
  have hkey (a) : key c (q a) = a := by
    cases a with
    | inl i => simp [q, key, hr]
    | inr x => simp [q, key, x.property]
  have hq : Function.Injective q := Function.LeftInverse.injective hkey
  refine le_chromaticNumber_of_pairwise_adj (n := colorBound k c) (ι := Fin k ⊕ Inc c) ?_ q ?_
  · rw [colorBound, Nat.card_eq_fintype_card (α := Fin k ⊕ Inc c),
      Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  · intro a b hne
    refine ⟨fun he => hne (hq he), ?_⟩
    change (G ⊔ H).Adj (q a).1 (q b).2 ∨ (G ⊔ H).Adj (q a).2 (q b).1
    simp only [hc]
    by_contra! hn
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have h : i = j := by simpa [q, hr] using hn.1
        exact hne (congrArg Sum.inl h)
      | inr y =>
        have h1 : i = c y.val.2 := by simpa [q, hr] using hn.1
        have h2 : i = c y.val.1 := by simpa [q, hr] using hn.2
        exact y.property.ne (h2.symm.trans h1)
    | inr x =>
      cases b with
      | inl j =>
        have h1 : c x.val.1 = j := by simpa [q, hr] using hn.1
        have h2 : c x.val.2 = j := by simpa [q, hr] using hn.2
        exact x.property.ne (h1.trans h2.symm)
      | inr y =>
        have h1 : c x.val.1 = c y.val.2 := hn.1
        have h2 : c x.val.2 = c y.val.1 := hn.2
        have hh := x.property
        rw [h1,h2] at hh
        exact (not_lt_of_gt y.property) hh

private theorem solve (V : Type) [Fintype V] (G H : SimpleGraph V) :
    ((∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b) ∧
      ((∃ (k : ℕ) (f : V × V → Fin k),
        ∀ x y, rawAdjacent G H x y → f x ≠ f y) ↔ ¬ ∃ a b, (G ⊔ H).Adj a b) ∧
      (G ⊔ H).chromaticNumber ≤ (crossed G H).chromaticNumber ∧
      (∀ (k : ℕ) (c : V → Fin k),
        (∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) →
        (crossed G H).chromaticNumber ≤ colorBound k c) ∧
      ∀ (k : ℕ) (c : V → Fin k), Function.Surjective c →
        (∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) →
        (crossed G H).chromaticNumber = colorBound k c := by
  refine ⟨?_, ?_, ?_, fun _ c hc => upper G H c hc, fun _ c hs hc => ?_⟩
  · constructor
    · rintro ⟨⟨a,b⟩, ha | ha⟩
      · exact ⟨a,b,ha⟩
      · exact ⟨b,a,ha⟩
    · rintro ⟨a,b,h⟩
      exact ⟨(a,b), Or.inl h⟩
  · constructor
    · rintro ⟨k,c,hc⟩ ⟨a,b,h⟩
      exact hc (a,b) (a,b) (Or.inl h) rfl
    · intro h
      exact ⟨1, fun _ => 0, fun x y he => (he.elim
        (fun ha => h ⟨x.1,y.2,ha⟩) (fun ha => h ⟨x.2,y.1,ha⟩)).elim⟩
  · exact chromaticNumber_mono_of_hom
      (⟨fun x => (x,x), fun h => ⟨fun he => h.ne (congrArg Prod.fst he), Or.inl h⟩⟩ :
        G ⊔ H →g crossed G H)
  · exact (upper G H c (fun x y h => (hc x y).mp h)).antisymm (lower G H c hs hc)

end OMA.X_mo_470456

open OMA.X_mo_470456 in
theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  exact solve
