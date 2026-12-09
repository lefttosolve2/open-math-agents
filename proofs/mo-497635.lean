import OMAStatements.S_mo_497635

open OMA.S_mo_497635

namespace OMA.P_mo_497635

lemma fiber {S T : StratSpace} (f : StratMor S T)
    (h : IsOpenEmbedding S.top T.top f.mapX)
    (hp : ∀ p q, f.mapP p = f.mapP q → p = q) : IsOpenEmbV5 f := by
  refine ⟨h, fun a => ⟨?_, ?_, ?_⟩⟩
  · intro x y he
    exact Subtype.ext (h.1 _ _ (congrArg Subtype.val he))
  · intro W hW
    obtain ⟨V, hV, he⟩ := hW
    exact ⟨fun x => V (f.mapX x), h.2.1 V hV, fun x => he _⟩
  · intro W hW
    obtain ⟨U, hU, he⟩ := hW
    refine ⟨fun y => ∃ x, U x ∧ f.mapX x = y, h.2.2 U hU, ?_⟩
    intro y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x.1, (he x).1 hx, congrArg Subtype.val hxy⟩
    · rintro ⟨x, hx, hxy⟩
      have ha : S.str x = a := hp _ _ (by rw [← f.comm, hxy, y.2])
      exact ⟨⟨x, ha⟩, (he ⟨x, ha⟩).2 hx, Subtype.ext hxy⟩

lemma inclX (T : StratSpace) (U : T.X → Prop) (hU : T.top.IsOpen U) :
    IsOpenEmbedding (openRestrict T U).top T.top (openRestrictIncl T U).mapX := by
  refine ⟨fun x y h => Subtype.ext h, (openRestrictIncl T U).contX, ?_⟩
  intro W hW
  obtain ⟨V, hV, he⟩ := hW
  have hh : (fun y : T.X => ∃ x : (openRestrict T U).X, W x ∧ x.val = y) =
      (fun y => U y ∧ V y) := by
    funext y
    apply propext
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (he x).1 hx⟩
    · rintro ⟨hy, hv⟩
      exact ⟨⟨y, hy⟩, (he ⟨y, hy⟩).2 hv, rfl⟩
  change T.top.IsOpen (fun y => ∃ x : (openRestrict T U).X, W x ∧ x.val = y)
  rw [hh]
  exact T.top.isOpen_inter hU hV

lemma posIncl (T : StratSpace) (U : T.X → Prop) :
    OpenMap (alexandroffTop (openRestrict T U).poset) (alexandroffTop T.poset)
      (openRestrictIncl T U).mapP ↔
    (alexandroffTop T.poset).IsOpen (fun q => ∃ y, U y ∧ T.str y = q) := by
  constructor
  · intro h
    have hh := h (fun _ => True) (alexandroffTop (openRestrict T U).poset).isOpen_univ
    intro a b ha hab
    obtain ⟨p, _, hp⟩ := hh a b ⟨⟨a, ha⟩, trivial, rfl⟩ hab
    change p.val = b at hp
    exact hp ▸ p.2
  · intro h W hW a b ha hab
    obtain ⟨p, hp, hpa⟩ := ha
    change p.val = a at hpa
    have hb := h p.val b p.2 (hpa ▸ hab)
    exact ⟨⟨b, hb⟩, hW p ⟨b, hb⟩ hp (by change T.poset.le p.val b; rw [hpa]; exact hab), rfl⟩

lemma exampleX : IsOpenEmbedding stratPt0.top stratDisc01.top morV5NotV4.mapX := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y _
    cases x
    cases y
    rfl
  · intro _ _
    trivial
  · intro _ _
    trivial

lemma exampleP : ¬ IsOpenEmbV4 morV5NotV4 := by
  intro h
  have ho := h.2.2.2 (fun _ => True) (alexandroffTop stratPt0.poset).isOpen_univ
  obtain ⟨p, _, hp⟩ := ho false true ⟨(), trivial, rfl⟩ (Or.inl rfl)
  change false = true at hp
  cases hp

lemma exampleFH : IsOpenEmbFH morFHNotV5 := by
  refine ⟨fun _ _ h => h, morFHNotV5.contX, ?_⟩
  intro U hU a b ha hab
  obtain ⟨x, hx, hxa⟩ := ha
  change x = a at hxa
  exact ⟨b, hU x b hx (hxa ▸ hab), rfl⟩

lemma exampleNotV5 : ¬ IsOpenEmbV5 morFHNotV5 := by
  intro h
  have ho := (h.2 false).2.2 (fun _ => True)
    (subspaceTop stratSierp01.top (fun x => stratSierp01.str x = false)).isOpen_univ
  obtain ⟨V, hV, he⟩ := ho
  have hf : V false := (he ⟨false, rfl⟩).1 ⟨⟨false, rfl⟩, trivial, rfl⟩
  have ht : V true := hV false true hf (Or.inl rfl)
  obtain ⟨x, _, hx⟩ := (he ⟨true, rfl⟩).2 ht
  have hh : x.val = true := congrArg Subtype.val hx
  have hh' : x.val = false := x.2
  rw [hh] at hh'
  cases hh'

end OMA.P_mo_497635

open OMA.P_mo_497635

theorem OMA.solution : type_of% @OMA.S_mo_497635.main := by
  refine ⟨?_, ?_, ⟨fiber _ exampleX (fun p q _ => by cases p; cases q; rfl), exampleP⟩,
    ⟨exampleFH, exampleNotV5⟩, ?_, ?_, ?_⟩
  · intro S T f h
    exact fiber f h.1 h.2.1
  · intro S T f h
    exact h.1
  · intro T U hU
    refine ⟨fiber _ (inclX T U hU) (fun p q h => Subtype.ext h), ?_⟩
    intro q
    obtain ⟨y, hy, hq⟩ := q.2
    exact ⟨⟨y, hy⟩, Subtype.ext hq⟩
  · intro T
    constructor
    · intro h U hU
      exact (posIncl T U).1 (h U hU).2.2.2
    · intro h U hU
      exact ⟨inclX T U hU, fun p q hp => Subtype.ext hp,
        (openRestrictIncl T U).contP, (posIncl T U).2 (h U hU)⟩
  · rintro ⟨S, f, h, hs, hi⟩
    obtain ⟨x, hx⟩ := (hi false).2 rfl
    have hp : f.mapP (S.str x) = false := by
      rw [← f.comm, hx]
      rfl
    have ho := h.2.2.2 (fun _ => True) (alexandroffTop S.poset).isOpen_univ
    obtain ⟨p, _, ht⟩ := ho false true ⟨S.str x, trivial, hp⟩ (Or.inl rfl)
    obtain ⟨z, hz⟩ := hs p
    have hz' : f.mapX z = true := by
      change stratDisc01.str (f.mapX z) = true
      rw [f.comm, hz, ht]
    have hf := (hi (f.mapX z)).1 ⟨z, rfl⟩
    rw [hz'] at hf
    cases hf
