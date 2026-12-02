import OMAStatements.S_mo_459413
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_459413

universe u

private lemma exists_maximal_clique_superset {V : Type u} (G : SimpleGraph V)
    {t : Set V} (ht : G.IsClique t) : ∃ m : Set V, t ⊆ m ∧ Maximal G.IsClique m := by
  have hchain : ∀ c ⊆ {s : Set V | G.IsClique s}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {s : Set V | G.IsClique s}, ∀ z ∈ c, z ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, ?_, fun z hz => Set.subset_sUnion_of_mem hz⟩
    intro a ha b hb hab
    rcases ha with ⟨sa, hsa, haa⟩
    rcases hb with ⟨sb, hsb, hbb⟩
    rcases hch.total hsa hsb with hsub | hsub
    · exact hc hsb (hsub haa) hbb hab
    · exact hc hsa haa (hsub hbb) hab
  obtain ⟨m, htm, hm⟩ := zorn_subset_nonempty {s : Set V | G.IsClique s} hchain t ht
  exact ⟨m, htm, hm⟩

private lemma part1 {V : Type u} (G : SimpleGraph V) :
    UniformMaximalCliques G ↔ WellCovered Gᶜ := by
  have hmax : ∀ s : Set V, Maximal G.IsClique s ↔ Maximal Gᶜ.IsIndepSet s := by
    intro s
    simp [Maximal, SimpleGraph.isIndepSet_compl]
  constructor
  · intro hU s hs t ht
    have ht' : G.IsClique t := (SimpleGraph.isIndepSet_compl G).mp ht
    obtain ⟨m, htm, hm⟩ := exists_maximal_clique_superset G ht'
    have hcard : Cardinal.mk m = Cardinal.mk s := hU m s hm ((hmax s).mpr hs)
    rw [← hcard]
    exact Cardinal.mk_le_mk_of_subset htm
  · intro hW s t hs ht
    apply le_antisymm
    · exact hW t ((hmax t).mp ht) s ((SimpleGraph.isIndepSet_compl G).mpr hs.1)
    · exact hW s ((hmax s).mp hs) t ((SimpleGraph.isIndepSet_compl G).mpr ht.1)

private lemma clique_not_three {V : Type u} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {s : Set V} (hs : G.IsClique s) {a b c : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  classical
  let f : Finset V := {a, b, c}
  have hcard : f.card = 3 := by
    simp [f, hab, hac, hbc]
  have hcl : G.IsClique (f : Set V) := by
    apply hs.subset
    intro x hx
    simp only [f, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact hcf f ⟨hcl, hcard⟩

private lemma pair_maximal_of_cliqueFree3 {V : Type u} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {a b : V} (hab : G.Adj a b) : Maximal G.IsClique ({a, b} : Set V) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hab.symm
    · exact absurd rfl hxy
  · intro t ht hsub x hx
    by_contra hnot
    have hxa : x ≠ a := fun h => hnot (Or.inl h)
    have hxb : x ≠ b := fun h => hnot (Or.inr h)
    exact clique_not_three hcf ht (hsub (Or.inl rfl)) (hsub (Or.inr rfl)) hx
      hab.ne hxa.symm hxb.symm

private lemma mk_pair_eq_two {V : Type u} {a b : V} (hab : a ≠ b) :
    Cardinal.mk ({a, b} : Set V) = 2 := by
  classical
  have e : ({a, b} : Set V) ≃ ULift.{u} (Fin 2) :=
    { toFun := fun x => ULift.up (if x.1 = a then 0 else 1)
      invFun := fun i => if i.down = 0 then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩
      left_inv := by
        rintro ⟨x, rfl | rfl⟩
        · simp
        · simp [hab.symm]
      right_inv := by
        rintro ⟨i⟩; fin_cases i <;> simp [hab.symm] }
  rw [Cardinal.mk_congr e, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]
  simp

private lemma mk_singleton_eq_one {V : Type u} (v : V) :
    Cardinal.mk ({v} : Set V) = 1 := by
  have e : ({v} : Set V) ≃ ULift.{u} (Fin 1) :=
    { toFun := fun _ => ULift.up 0
      invFun := fun _ => ⟨v, rfl⟩
      left_inv := by rintro ⟨x, rfl⟩; rfl
      right_inv := by rintro ⟨i⟩; fin_cases i; rfl }
  rw [Cardinal.mk_congr e, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]
  simp

private lemma part2 {V : Type u} (G : SimpleGraph V) (hcf : G.CliqueFree 3) :
    UniformMaximalCliques G ↔ G = ⊥ ∨ ∀ v : V, ¬ G.IsIsolated v := by
  constructor
  · intro hU
    by_cases hbot : G = ⊥
    · exact Or.inl hbot
    · right
      intro v hviso
      have hedge : ∃ a b : V, G.Adj a b := by
        by_contra h
        push Not at h
        apply hbot
        ext a b
        simp [h a b]
      rcases hedge with ⟨a, b, hab⟩
      have hmax2 : Maximal G.IsClique ({a, b} : Set V) := pair_maximal_of_cliqueFree3 hcf hab
      have hmax1 : Maximal G.IsClique ({v} : Set V) := by
        refine ⟨by simp, ?_⟩
        intro t ht hsub x hx
        by_contra hxv
        have hvv : v ∈ t := hsub rfl
        have hadj : G.Adj v x := ht hvv hx (Ne.symm hxv)
        exact hviso x hadj
      have heq := hU {v} {a, b} hmax1 hmax2
      rw [mk_singleton_eq_one v, mk_pair_eq_two hab.ne] at heq
      norm_num at heq
  · rintro (rfl | hnoiso)
    · intro s t hs ht
      by_cases hne : Nonempty V
      · obtain ⟨v₀⟩ := hne
        have hcard1 : ∀ m : Set V, Maximal (⊥ : SimpleGraph V).IsClique m →
            ∃ v, m = {v} := by
          intro m hm
          rcases Set.eq_empty_or_nonempty m with rfl | ⟨v, hv⟩
          · exfalso
            have hsub : ({v₀} : Set V) ⊆ ∅ := hm.2 (by simp) (Set.empty_subset _)
            exact hsub rfl
          · refine ⟨v, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hv)⟩
            intro x hx
            by_contra hxv
            exact hm.1 hx hv hxv
        rcases hcard1 s hs with ⟨a, rfl⟩
        rcases hcard1 t ht with ⟨b, rfl⟩
        rw [mk_singleton_eq_one, mk_singleton_eq_one]
      · have hs' : s = ∅ := Set.eq_empty_of_forall_notMem fun x _ => hne ⟨x⟩
        have ht' : t = ∅ := Set.eq_empty_of_forall_notMem fun x _ => hne ⟨x⟩
        rw [hs', ht']
    · intro s t hs ht
      by_cases hne : Nonempty V
      · obtain ⟨v₀⟩ := hne
        have hcard2 : ∀ m : Set V, Maximal G.IsClique m → ∃ a b, a ≠ b ∧ m = {a, b} := by
          intro m hm
          rcases Set.eq_empty_or_nonempty m with rfl | ⟨a, ha⟩
          · exfalso
            have hsub : ({v₀} : Set V) ⊆ ∅ := hm.2 (by simp) (Set.empty_subset _)
            exact hsub rfl
          · have hnotiso := hnoiso a
            simp only [SimpleGraph.IsIsolated, not_forall, not_not] at hnotiso
            by_cases hother : ∃ b ∈ m, b ≠ a
            · rcases hother with ⟨b, hb, hba⟩
              refine ⟨a, b, hba.symm, Set.Subset.antisymm ?_ ?_⟩
              · intro x hx
                by_contra hnot
                have hxa : x ≠ a := fun h => hnot (Or.inl h)
                have hxb : x ≠ b := fun h => hnot (Or.inr h)
                exact clique_not_three hcf hm.1 ha hb hx hba.symm hxa.symm hxb.symm
              · intro x hx; rcases hx with rfl | rfl <;> assumption
            · exfalso
              push Not at hother
              rcases hnotiso with ⟨b, hab⟩
              have hcl : G.IsClique ({a, b} : Set V) := (pair_maximal_of_cliqueFree3 hcf hab).1
              have hsubm : m ⊆ {a, b} := by
                intro x hx; exact Or.inl (hother x hx)
              have hbm : b ∈ m := hm.2 hcl hsubm (Or.inr rfl)
              exact hab.ne (hother b hbm).symm
        rcases hcard2 s hs with ⟨a, b, hab, rfl⟩
        rcases hcard2 t ht with ⟨c, d, hcd, rfl⟩
        rw [mk_pair_eq_two hab, mk_pair_eq_two hcd]
      · have hs' : s = ∅ := Set.eq_empty_of_forall_notMem fun x _ => hne ⟨x⟩
        have ht' : t = ∅ := Set.eq_empty_of_forall_notMem fun x _ => hne ⟨x⟩
        rw [hs', ht']

private def prismGraph : SimpleGraph (Fin 3 × Fin 2) where
  Adj p q := (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 rfl
    · exact h2 rfl⟩

private lemma part3 :
    ∃ G : SimpleGraph (Fin 3 × Fin 2),
      (∀ v, Nat.card (G.neighborSet v) = 3) ∧
      VertexTransitive G ∧ ¬ UniformMaximalCliques G := by
  refine ⟨prismGraph, ?_, ?_, ?_⟩
  · rintro ⟨i, a⟩
    let e : (prismGraph.neighborSet (i, a)) ≃ Fin 3 :=
      { toFun := fun w =>
          if w.1.1 = i then 2
          else if w.1.1 = i + 1 then 0
          else 1
        invFun := fun k =>
          if k = 0 then ⟨(i + 1, a), Or.inl ⟨by dsimp; fin_cases i <;> decide, rfl⟩⟩
          else if k = 1 then ⟨(i + 2, a), Or.inl ⟨by dsimp; fin_cases i <;> decide, rfl⟩⟩
          else ⟨(i, a + 1), Or.inr ⟨rfl, by dsimp; fin_cases a <;> decide⟩⟩
        left_inv := by
          rintro ⟨⟨j, b⟩, h⟩
          change (i ≠ j ∧ a = b) ∨ (i = j ∧ a ≠ b) at h
          apply Subtype.ext
          fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> (revert h; decide)
        right_inv := by
          intro k
          fin_cases i <;> fin_cases a <;> fin_cases k <;> decide }
    rw [Nat.card_congr e, Nat.card_fin]
  · intro v w
    let e : (Fin 3 × Fin 2) ≃ (Fin 3 × Fin 2) :=
      { toFun := fun p => (p.1 + (w.1 - v.1), p.2 + (w.2 - v.2))
        invFun := fun p => (p.1 - (w.1 - v.1), p.2 - (w.2 - v.2))
        left_inv := fun p => by ext <;> simp
        right_inv := fun p => by ext <;> simp }
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩
    · intro p q
      simp [e, prismGraph]
    · exact Prod.ext (by change v.1 + (w.1 - v.1) = w.1; simp)
        (by change v.2 + (w.2 - v.2) = w.2; simp)
  · intro hU
    let s : Set (Fin 3 × Fin 2) := {((0 : Fin 3), (0 : Fin 2)), (1, 0), (2, 0)}
    let t : Set (Fin 3 × Fin 2) := {((0 : Fin 3), (0 : Fin 2)), (0, 1)}
    have hs : Maximal prismGraph.IsClique s := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          simp_all [prismGraph]
      · intro u hu hsub p hp
        rcases p with ⟨i, a⟩
        fin_cases a
        · fin_cases i <;> simp [s]
        · exfalso
          have h0 : ((0 : Fin 3), (0 : Fin 2)) ∈ u := hsub (by simp [s])
          have h1 : ((1 : Fin 3), (0 : Fin 2)) ∈ u := hsub (by simp [s])
          fin_cases i
          · have := hu hp h1 (by decide); simp [prismGraph] at this
          · have := hu hp h0 (by decide); simp [prismGraph] at this
          · have := hu hp h0 (by decide); simp [prismGraph] at this
    have ht : Maximal prismGraph.IsClique t := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [prismGraph]
      · intro u hu hsub p hp
        rcases p with ⟨i, a⟩
        fin_cases i
        · fin_cases a <;> simp [t]
        · exfalso
          have h0 : ((0 : Fin 3), (0 : Fin 2)) ∈ u := hsub (by simp [t])
          have h1 : ((0 : Fin 3), (1 : Fin 2)) ∈ u := hsub (by simp [t])
          fin_cases a
          · have := hu hp h1 (by decide); simp [prismGraph] at this
          · have := hu hp h0 (by decide); simp [prismGraph] at this
        · exfalso
          have h0 : ((0 : Fin 3), (0 : Fin 2)) ∈ u := hsub (by simp [t])
          have h1 : ((0 : Fin 3), (1 : Fin 2)) ∈ u := hsub (by simp [t])
          fin_cases a
          · have := hu hp h1 (by decide); simp [prismGraph] at this
          · have := hu hp h0 (by decide); simp [prismGraph] at this
    have heq := hU s t hs ht
    have hms : Cardinal.mk s = 3 := by
      have e : s ≃ Fin 3 :=
        { toFun := fun x => x.1.1
          invFun := fun i => ⟨(i, 0), by fin_cases i <;> simp [s]⟩
          left_inv := by rintro ⟨⟨i, a⟩, h⟩; rcases h with h | h | h <;> cases h <;> rfl
          right_inv := fun _ => rfl }
      rw [Cardinal.mk_congr e, Cardinal.mk_fintype, Fintype.card_fin]
      simp
    have hmt : Cardinal.mk t = 2 := mk_pair_eq_two (by decide)
    rw [hms, hmt] at heq
    norm_num at heq

private theorem w_main : type_of% @OMA.S_mo_459413.main.{u} :=
  ⟨fun _ G => ⟨part1 G, part2 G⟩, part3⟩

end OMA.S_mo_459413

theorem OMA.solution : type_of% @OMA.S_mo_459413.main := OMA.S_mo_459413.w_main
