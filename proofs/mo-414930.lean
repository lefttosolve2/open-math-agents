import OMAStatements.S_mo_414930

open OMA.S_mo_414930

namespace OMA.P_mo_414930

variable {V : Type*} (M : SetModel V)

private abbrev Equicardinal (a b : V) : Prop := SameSize M.mem M.orderedPair a b

private lemma equicardinalTrans {a b c : V} (h : Equicardinal M a b)
    (k : Equicardinal M b c) : Equicardinal M a c :=
  ⟨M.compose h.1 k.1, M.compose k.2 h.2⟩

private lemma leastRankCongr {a b : V} (h : Equicardinal M a b) (x : V) :
    LeastRankRepresentative M.mem M.orderedPair M.rank a x ↔
      LeastRankRepresentative M.mem M.orderedPair M.rank b x := by
  constructor
  · rintro ⟨hx, hmin⟩
    exact ⟨equicardinalTrans M hx h, fun y hy => hmin y (equicardinalTrans M hy h.symm)⟩
  · rintro ⟨hx, hmin⟩
    exact ⟨equicardinalTrans M hx h.symm, fun y hy => hmin y (equicardinalTrans M hy h)⟩

private lemma sameCode {a b c d : V} (ha : IsScottCode M a c) (hb : IsScottCode M b d)
    (h : Equicardinal M a b) : c = d :=
  M.extensionality c d fun x => (ha x).trans ((leastRankCongr M h x).trans (hb x).symm)

private lemma sameSizeOfSharedCode {a b c : V} (ha : IsScottCode M a c)
    (hb : IsScottCode M b c) : Equicardinal M a b := by
  obtain ⟨x, hx⟩ := M.leastRank a
  exact equicardinalTrans M hx.1.symm ((hb x).1 ((ha x).2 hx)).1

private def cardinalPartialOrder : IsPartialOrder (ScottCardinals M) (CardinalLE M) where
  refl := by
    intro a
    obtain ⟨x, hx⟩ := a.property
    exact ⟨x, x, hx, hx, M.identity x⟩
  trans := by
    rintro a b c ⟨x, y, hx, hy, hxy⟩ ⟨y', z, hy', hz, hyz⟩
    have h := sameSizeOfSharedCode M hy hy'
    exact ⟨x, z, hx, hz, M.compose (M.compose hxy h.1) hyz⟩
  antisymm := by
    rintro a b ⟨x, y, hx, hy, hxy⟩ ⟨y', x', hy', hx', hyx⟩
    have h₁ := sameSizeOfSharedCode M hy hy'
    have h₂ := sameSizeOfSharedCode M hx' hx
    exact Subtype.ext (sameCode M hx hy ⟨hxy, M.compose (M.compose h₁.1 hyx) h₂.1⟩)

private def fullClasses : ClassExpansion M where
  Class := Set V
  member x A := x ∈ A
  setAsClass := ⟨fun a => {x | M.mem x a}, fun {a b} h =>
    M.extensionality a b fun x => Iff.of_eq (congrArg (fun A : Set V => x ∈ A) h)⟩
  preservesMembership _ _ := Iff.rfl
  extensionality _ _ h := Set.ext h
  comprehension p := ⟨{x | p x}, fun _ => Iff.rfl⟩

theorem expand : ∃ (C : ClassExpansion M) (R : C.Class),
    IsLinearOrder (ScottCardinals M) (ClassCardinalRelation C R) ∧
    (∀ a b, CardinalLE M a b → ClassCardinalRelation C R a b) ∧
    (∀ z, C.member z R →
      ∃ a b : ScottCardinals M, z = M.orderedPair (a.1, b.1)) ∧
    ∀ φ : (V → V → Prop) → Prop,
      φ (fun x a => C.member x (C.setAsClass a)) ↔ φ M.mem := by
  letI := cardinalPartialOrder M
  obtain ⟨r, hr, hext⟩ := extend_partialOrder (CardinalLE M)
  let C := fullClasses M
  let R : C.Class := {z | ∃ a b : ScottCardinals M, z = M.orderedPair (a.1, b.1) ∧ r a b}
  have hrel : ClassCardinalRelation C R = r := by
    funext a b
    apply propext
    change (∃ c d : ScottCardinals M, M.orderedPair (a.1, b.1) = M.orderedPair (c.1, d.1) ∧
      r c d) ↔ r a b
    constructor
    · rintro ⟨c, d, hpair, hcd⟩
      have hp := M.orderedPair.injective hpair
      have ha : a = c := Subtype.ext (congrArg Prod.fst hp)
      have hb : b = d := Subtype.ext (congrArg Prod.snd hp)
      rwa [ha, hb]
    · intro hab
      exact ⟨a, b, rfl, hab⟩
  refine ⟨C, R, ?_, ?_, ?_, ?_⟩
  · rw [hrel]
    exact hr
  · rw [hrel]
    exact fun a b hab => hext a b hab
  · rintro z ⟨a, b, h, _⟩
    exact ⟨a, b, h⟩
  · intro φ
    rfl

end OMA.P_mo_414930

theorem OMA.solution : type_of% @OMA.S_mo_414930.main := by
  intro V M
  exact OMA.P_mo_414930.expand M
