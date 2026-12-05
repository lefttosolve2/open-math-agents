import OMAStatements.S_mo_179005

namespace OMA.P_mo_179005

open OMA.S_mo_179005

private lemma prod_map_inl {G H : Type*} [Group G] [Group H] (w : List G) :
    (w.map (fun a : G => (a, (1 : H)))).prod = (w.prod, (1 : H)) := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [List.prod_cons, ih]

private lemma prod_map_inr {G H : Type*} [Group G] [Group H] (w : List H) :
    (w.map (fun b : H => ((1 : G), b))).prod = ((1 : G), w.prod) := by
  induction w with
  | nil => rfl
  | cons b t ih => simp [List.prod_cons, ih]

private lemma prod_map_fst {G H : Type*} [Group G] [Group H] (w : List (G × H)) :
    (w.map Prod.fst).prod = w.prod.1 := by
  induction w with
  | nil => rfl
  | cons p t ih => simp [List.prod_cons, ih]

theorem solution : type_of% @OMA.S_mo_179005.main := by
  intro G H _ _ A B hnotA
  let L : Set (G × H) :=
    (fun g : G => (g, (1 : H))) '' A.letters ∪ (fun h : H => ((1 : G), h)) '' B.letters
  let P : Alphabet (G × H) :=
    { letters := L
      finite := (A.finite.image _).union (B.finite.image _)
      unit := Or.inl ⟨1, A.unit, rfl⟩
      inverse := by
        rintro p (⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩)
        · left
          refine ⟨g⁻¹, A.inverse g hg, ?_⟩
          simp
        · right
          refine ⟨h⁻¹, B.inverse h hh, ?_⟩
          simp
      generates := by
        rintro ⟨g, h⟩
        obtain ⟨wg, hwg, hpg⟩ := A.generates g
        obtain ⟨wh, hwh, hph⟩ := B.generates h
        refine ⟨wg.map (fun a => (a, (1 : H))) ++ wh.map (fun b => ((1 : G), b)), ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · rcases List.mem_map.mp hx1 with ⟨a, ha, rfl⟩
            exact Or.inl ⟨a, hwg a ha, rfl⟩
          · rcases List.mem_map.mp hx2 with ⟨b, hb, rfl⟩
            exact Or.inr ⟨b, hwh b hb, rfl⟩
        · rw [List.prod_append, prod_map_inl, prod_map_inr, hpg, hph]
          ext <;> simp }
  refine ⟨P, rfl, ?_⟩
  rintro ⟨f, C, hC, hdist⟩
  apply hnotA
  refine ⟨fun g => f (g, 1), C, hC, ?_⟩
  intro x y
  have hwd : wd P.letters (x, (1 : H)) (y, (1 : H)) = wd A.letters x y := by
    have hset : {n | ∃ w : List (G × H), (∀ a ∈ w, a ∈ P.letters) ∧
          w.prod = (x, (1 : H))⁻¹ * (y, (1 : H)) ∧ w.length = n} =
        {n | ∃ w : List G, (∀ a ∈ w, a ∈ A.letters) ∧ w.prod = x⁻¹ * y ∧ w.length = n} := by
      ext n
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, hprod, hlen⟩
        refine ⟨w.map Prod.fst, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
          rcases hw p hp with ⟨g, hg, rfl⟩ | ⟨h, _, rfl⟩
          · exact hg
          · exact A.unit
        · rw [prod_map_fst, hprod]
          rfl
        · simpa using hlen
      · rintro ⟨w, hw, hprod, hlen⟩
        refine ⟨w.map (fun a => (a, (1 : H))), ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
          exact Or.inl ⟨a, hw a ha, rfl⟩
        · rw [prod_map_inl, hprod]
          ext <;> simp
        · simpa using hlen
    unfold wd
    rw [hset]
  have hxy := hdist (x, 1) (y, 1)
  rwa [hwd] at hxy

end OMA.P_mo_179005

theorem OMA.solution : type_of% @OMA.S_mo_179005.main :=
  OMA.P_mo_179005.solution
