import OMAStatements.S_mo_153208
import Mathlib

-- Reduction mo-153208.R2 of Is the Poset of Graphs Automorphism-free?
-- Credit: @KHudali17
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Rigidity of the subgraph poset by induction on the number of vertices.

`H1` is the base case `n = 5` (a finite check). For the step `n = m + 1`, `m ≥ 5`: every
automorphism fixes the star `K_{1,n-1}` (it is the unique class with `n - 1` edges below which
every two-edge class lies below all classes with `n - 1` edges), hence (applied to the conjugate
by complementation) the class `K_{n-1} + K_1`, whose principal ideal is exactly the set of graphs
with an isolated vertex and is a copy of the poset on `m` vertices. Rigidity on `m` vertices then
fixes every graph with an isolated vertex, and dually every graph with a universal vertex. `H2`
is the remaining core: such an automorphism fixes every graph. -/

open OMA.S_mo_153208 SimpleGraph

namespace MO153208R2

variable {n : ℕ}

lemma sub_le {G H : SimpleGraph (Fin n)} (h : Sub G H) : G.edgeSet.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨f, hf⟩ := h
  calc G.edgeSet.ncard = ((Sym2.map f) '' G.edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective hf)).symm
    _ ≤ H.edgeSet.ncard := Set.ncard_le_ncard f.image_edgeSet_subset (Set.toFinite _)

/-- An injective map between graphs with equal edge counts is an isomorphism. -/
lemma iso_of_sub {G H : SimpleGraph (Fin n)} (h : Sub G H)
    (he : G.edgeSet.ncard = H.edgeSet.ncard) : Nonempty (G ≃g H) := by
  obtain ⟨f, hf⟩ := h
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  have himg : (Sym2.map f) '' G.edgeSet = H.edgeSet :=
    Set.eq_of_subset_of_ncard_le f.image_edgeSet_subset
      (by rw [Set.ncard_image_of_injective _ (Sym2.map.injective hf)]; omega) (Set.toFinite _)
  refine ⟨⟨Equiv.ofBijective f hb, fun {a b} => ?_⟩⟩
  simp only [Equiv.ofBijective_apply]
  constructor
  · intro hab
    have : s(f a, f b) ∈ (Sym2.map f) '' G.edgeSet := by rw [himg]; exact hab
    obtain ⟨e, he, hfe⟩ := this
    induction e using Sym2.ind with
    | h x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hfe
      rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hf h1, ← hf h2]; exact he
      · rw [← hf h1, ← hf h2]; exact he.symm
  · exact fun hab => f.map_rel hab

lemma sub_refl (G : SimpleGraph (Fin n)) : Sub G G := ⟨Hom.id, Function.injective_id⟩

lemma sub_trans {G H K : SimpleGraph (Fin n)} (h1 : Sub G H) (h2 : Sub H K) : Sub G K := by
  obtain ⟨f, hf⟩ := h1; obtain ⟨g, hg⟩ := h2
  exact ⟨g.comp f, hg.comp hf⟩

lemma sub_of_iso {G H : SimpleGraph (Fin n)} (e : G ≃g H) : Sub G H :=
  ⟨e.toHom, e.injective⟩

lemma sub_of_le {G H : SimpleGraph (Fin n)} (h : G ≤ H) : Sub G H :=
  ⟨⟨id, fun huv => h huv⟩, Function.injective_id⟩

lemma ncard_eq_of_iso {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard :=
  le_antisymm (sub_le (sub_of_iso e)) (sub_le (sub_of_iso e.symm))

lemma iso_of_sub_sub {G H : SimpleGraph (Fin n)} (h1 : Sub G H) (h2 : Sub H G) :
    Nonempty (G ≃g H) := iso_of_sub h1 (le_antisymm (sub_le h1) (sub_le h2))

lemma iso_symm {G H : SimpleGraph (Fin n)} (h : Nonempty (G ≃g H)) : Nonempty (H ≃g G) :=
  ⟨h.some.symm⟩

lemma iso_trans {G H K : SimpleGraph (Fin n)} (h1 : Nonempty (G ≃g H)) (h2 : Nonempty (H ≃g K)) :
    Nonempty (G ≃g K) := ⟨h1.some.trans h2.some⟩

/-- Complementation reverses `Sub`. -/
lemma sub_compl {G H : SimpleGraph (Fin n)} (h : Sub G H) : Sub Hᶜ Gᶜ := by
  obtain ⟨f, hf⟩ := h
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  let e := Equiv.ofBijective f hb
  refine ⟨⟨e.symm, fun {x y} hxy => ?_⟩, e.symm.injective⟩
  rw [compl_adj] at hxy ⊢
  refine ⟨fun h => hxy.1 (by simpa using congrArg e h), fun hG => hxy.2 ?_⟩
  have := f.map_rel hG
  have h1 : f (e.symm x) = x := e.apply_symm_apply x
  have h2 : f (e.symm y) = y := e.apply_symm_apply y
  rwa [h1, h2] at this

lemma sub_compl_iff {G H : SimpleGraph (Fin n)} : Sub Hᶜ Gᶜ ↔ Sub G H :=
  ⟨fun h => by simpa using sub_compl h, sub_compl⟩

lemma iso_compl {G H : SimpleGraph (Fin n)} (h : Nonempty (G ≃g H)) : Nonempty (Gᶜ ≃g Hᶜ) :=
  iso_of_sub_sub (sub_compl (sub_of_iso h.some.symm)) (sub_compl (sub_of_iso h.some))

lemma aut_compl {φ : SimpleGraph (Fin n) → SimpleGraph (Fin n)} (hφ : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))) :
    ((∀ G H, Sub G H ↔ Sub (φ Gᶜ)ᶜ (φ Hᶜ)ᶜ) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty ((φ Gᶜ)ᶜ ≃g H)) := by
  refine ⟨fun G H => ?_, fun H => ?_⟩
  · rw [sub_compl_iff, ← hφ.1, sub_compl_iff]
  · obtain ⟨G, hG⟩ := hφ.2 Hᶜ
    refine ⟨Gᶜ, ?_⟩
    simpa using iso_compl hG


lemma lt_of_strict {G H : SimpleGraph (Fin n)} (h : Sub G H) (hn : ¬ Sub H G) :
    G.edgeSet.ncard < H.edgeSet.ncard :=
  lt_of_le_of_ne (sub_le h) fun he => hn (sub_of_iso (iso_of_sub h he).some.symm)

/-- Rank preservation (the argument of the proved step `mo-153208.R1.H1`). -/
lemma aut_ncard {φ : SimpleGraph (Fin n) → SimpleGraph (Fin n)} (hφ' : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H)))
    (G : SimpleGraph (Fin n)) : (φ G).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  have hφ := hφ'.1
  have lower : ∀ m, ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
      m ≤ (φ G).edgeSet.ncard := by
    intro m
    induction m with
    | zero => intros; exact Nat.zero_le _
    | succ m ih =>
      intro G hG
      obtain ⟨e, he⟩ : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      let G' := G.deleteEdges {e}
      have hG' : G'.edgeSet.ncard = m := by
        rw [edgeSet_deleteEdges, Set.ncard_diff_singleton_of_mem he]; omega
      have hle : G' ≤ G := deleteEdges_le _
      have hstrict : ¬ Sub G G' := fun h => by have := sub_le h; omega
      have := lt_of_strict ((hφ _ _).mp (sub_of_le hle)) (fun h => hstrict ((hφ _ _).mpr h))
      have := ih G' hG'
      omega
  have upper : ∀ m, ∀ G : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin n)).edgeSet.ncard -
      G.edgeSet.ncard = m → (φ G).edgeSet.ncard ≤ G.edgeSet.ncard := by
    intro m
    induction m with
    | zero =>
      intro G hG
      have h1 : (φ G).edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)
      have h2 : G.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)
      omega
    | succ m ih =>
      intro G hG
      have hlt : G.edgeSet.ncard < (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by omega
      obtain ⟨e, heT, heG⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
      induction e using Sym2.ind with
      | h u v =>
        have huv : u ≠ v := by simpa using heT
        let G' := G ⊔ SimpleGraph.edge u v
        have hG'e : G'.edgeSet = insert s(u, v) G.edgeSet := by
          simp [G', edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_comm]
        have hG' : G'.edgeSet.ncard = G.edgeSet.ncard + 1 := by
          rw [hG'e, Set.ncard_insert_of_notMem heG]
        have hle : G ≤ G' := le_sup_left
        have hstrict : ¬ Sub G' G := fun h => by have := sub_le h; omega
        have := lt_of_strict ((hφ _ _).mp (sub_of_le hle)) (fun h => hstrict ((hφ _ _).mpr h))
        have := ih G' (by omega)
        omega
  exact le_antisymm (upper _ G rfl) (lower _ G rfl)

variable {φ : SimpleGraph (Fin n) → SimpleGraph (Fin n)}

lemma aut_iso (hφ : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))) {G H : SimpleGraph (Fin n)} (h : Nonempty (G ≃g H)) :
    Nonempty (φ G ≃g φ H) :=
  iso_of_sub_sub ((hφ.1 _ _).mp (sub_of_iso h.some)) ((hφ.1 _ _).mp (sub_of_iso h.some.symm))

lemma aut_iso_rev (hφ : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))) {G H : SimpleGraph (Fin n)} (h : Nonempty (φ G ≃g φ H)) :
    Nonempty (G ≃g H) :=
  iso_of_sub_sub ((hφ.1 _ _).mpr (sub_of_iso h.some)) ((hφ.1 _ _).mpr (sub_of_iso h.some.symm))

/-- `Sub` is invariant under isomorphism on both sides. -/
lemma sub_congr {G G' H H' : SimpleGraph (Fin n)} (hG : Nonempty (G ≃g G'))
    (hH : Nonempty (H ≃g H')) (h : Sub G H) : Sub G' H' :=
  sub_trans (sub_of_iso hG.some.symm) (sub_trans h (sub_of_iso hH.some))


/-! ## Stars -/

lemma exists_perm_extend (S : Finset (Fin n)) (g : Fin n → Fin n) (hg : Set.InjOn g S) :
    ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ S, σ x = g x := by
  classical
  let e : {x // x ∈ S} ≃ {y // y ∈ S.image g} :=
    Equiv.ofBijective (fun x => ⟨g x, Finset.mem_image_of_mem g x.2⟩)
      ⟨fun x y hxy => Subtype.ext (hg x.2 y.2 (congrArg Subtype.val hxy)),
       fun y => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  refine ⟨e.extendSubtype, fun x hx => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  rfl

lemma exists_perm3 {u a b v x y : Fin n} (h1 : u ≠ a) (h2 : u ≠ b) (h3 : a ≠ b)
    (k1 : v ≠ x) (k2 : v ≠ y) (k3 : x ≠ y) :
    ∃ σ : Equiv.Perm (Fin n), σ u = v ∧ σ a = x ∧ σ b = y := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_extend {u, a, b}
    (fun z => if z = u then v else if z = a then x else y) (by
      intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        simp_all [eq_comm])
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [hσ u (by simp)]; simp
  · rw [hσ a (by simp)]; simp [h1.symm]
  · rw [hσ b (by simp)]; simp [h2.symm, h3.symm]

lemma starAt_ncard (c : Fin n) : ((fromRel fun x _ => x = c)).edgeSet.ncard = n - 1 := by
  classical
  have : ((fromRel fun x _ => x = c)).edgeSet = (fun i => s(c, i)) '' {i | i ≠ c} := by
    ext e
    induction e using Sym2.ind with
    | h p q =>
      simp only [mem_edgeSet, fromRel_adj, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hpq, rfl | rfl⟩
        · exact ⟨q, Ne.symm hpq, rfl⟩
        · exact ⟨p, hpq, Sym2.eq_swap⟩
      · rintro ⟨i, hi, he⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Ne.symm hi, Or.inl rfl⟩
        · exact ⟨hi, Or.inr rfl⟩
  rw [this, Set.ncard_image_of_injective _ (fun i j h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1)]
  rw [Set.ncard_eq_toFinset_card']
  simp [Finset.filter_ne', Finset.card_erase_of_mem]

lemma starAt_iso (c d : Fin n) : Nonempty ((fromRel fun x _ => x = c) ≃g (fromRel fun x _ => x = d)) := by
  refine ⟨⟨Equiv.swap c d, fun {a b} => ?_⟩⟩
  simp only [fromRel_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rcases h' with h' | h'
    · left; simpa using congrArg (Equiv.swap c d) h'
    · right; simpa using congrArg (Equiv.swap c d) h'
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rcases h' with rfl | rfl
    · left; simp
    · right; simp

lemma exists_cherry (hn : 3 ≤ n) (X : SimpleGraph (Fin n)) (h : X.edgeSet.ncard = n - 1) :
    ∃ v x y, x ≠ y ∧ X.Adj v x ∧ X.Adj v y := by
  classical
  by_contra hcon
  push_neg at hcon
  have hdeg : ∀ v, X.degree v ≤ 1 := by
    intro v
    by_contra hv
    push_neg at hv
    rw [← card_neighborFinset_eq_degree] at hv
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hv
    exact hcon v x y hxy (by simpa using hx) (by simpa using hy)
  have hsum := X.sum_degrees_eq_twice_card_edges
  have hcard : X.edgeFinset.card = n - 1 := by
    rw [← h, ← Set.ncard_coe_finset, coe_edgeFinset]
  have : ∑ v, X.degree v ≤ n := by
    calc ∑ v, X.degree v ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ => hdeg v
      _ = n := by simp
  omega

/-- Pairwise intersecting edges, at least four of them: they share a vertex. -/
lemma common_vertex (X : SimpleGraph (Fin n)) (h4 : 4 ≤ X.edgeSet.ncard)
    (hno : ∀ a b c d, X.Adj a b → X.Adj c d → a = c ∨ a = d ∨ b = c ∨ b = d) :
    ∃ w, ∀ a b, X.Adj a b → a = w ∨ b = w := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨e0, he0⟩ : X.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  induction e0 using Sym2.ind with
  | h a b =>
  have hab : X.Adj a b := he0
  obtain ⟨p, q, hpq, hpa, hqa⟩ := hcon a
  -- an edge `b x` with `x ≠ a`
  obtain ⟨x, hbx, hxa⟩ : ∃ x, X.Adj b x ∧ x ≠ a := by
    rcases hno a b p q hab hpq with h | h | h | h
    · exact absurd h.symm hpa
    · exact absurd h.symm hqa
    · subst h; exact ⟨q, hpq, hqa⟩
    · subst h; exact ⟨p, hpq.symm, hpa⟩
  obtain ⟨p', q', hpq', hpb, hqb⟩ := hcon b
  obtain ⟨y, hay, hyb⟩ : ∃ y, X.Adj a y ∧ y ≠ b := by
    rcases hno a b p' q' hab hpq' with h | h | h | h
    · subst h; exact ⟨q', hpq', hqb⟩
    · subst h; exact ⟨p', hpq'.symm, hpb⟩
    · exact absurd h.symm hpb
    · exact absurd h.symm hqb
  have hxy : x = y := by
    rcases hno b x a y hbx hay with h | h | h | h
    · exact absurd h.symm hab.ne
    · exact absurd h.symm hyb
    · exact absurd h hxa
    · exact h
  subst hxy
  have hsub : X.edgeSet ⊆ {s(a, b), s(b, x), s(a, x)} := by
    intro e he
    induction e using Sym2.ind with
    | h p q =>
    have hpq : X.Adj p q := he
    have hne := hpq.ne
    have hab' := hab.ne
    have hbx' := hbx.ne
    have hax' := hay.ne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    rcases hno p q a b hpq hab with h1 | h1 | h1 | h1 <;>
    rcases hno p q b x hpq hbx with h2 | h2 | h2 | h2 <;>
    rcases hno p q a x hpq hay with h3 | h3 | h3 | h3 <;>
    subst_vars <;> simp_all
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h3 : ({s(a, b), s(b, x), s(a, x)} : Set (Sym2 (Fin n))).ncard ≤ 3 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
    simp
  omega


/-! ## The star is fixed -/

lemma PiP_of_iso {A B : SimpleGraph (Fin n)} (h : Nonempty (A ≃g B)) (hA : ((A).edgeSet.ncard = 2 ∧ ∀ Y0 : SimpleGraph (Fin n), Y0.edgeSet.ncard = n - 1 → Sub (A) Y0)) : ((B).edgeSet.ncard = 2 ∧ ∀ Y0 : SimpleGraph (Fin n), Y0.edgeSet.ncard = n - 1 → Sub (B) Y0) :=
  ⟨by rw [← ncard_eq_of_iso h.some]; exact hA.1,
   fun X hX => sub_trans (sub_of_iso h.some.symm) (hA.2 X hX)⟩

lemma aut_PiP (hφ : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))) {A : SimpleGraph (Fin n)} (hA : ((A).edgeSet.ncard = 2 ∧ ∀ Y0 : SimpleGraph (Fin n), Y0.edgeSet.ncard = n - 1 → Sub (A) Y0)) : (((φ A)).edgeSet.ncard = 2 ∧ ∀ Y0 : SimpleGraph (Fin n), Y0.edgeSet.ncard = n - 1 → Sub ((φ A)) Y0) :=
  ⟨by rw [(aut_ncard hφ)]; exact hA.1, fun Y hY => by
    obtain ⟨X, hX⟩ := hφ.2 Y
    have hXc : X.edgeSet.ncard = n - 1 := by rw [← (aut_ncard hφ) X, ncard_eq_of_iso hX.some, hY]
    exact sub_trans ((hφ.1 _ _).mp (hA.2 X hXc)) (sub_of_iso hX.some)⟩

lemma aut_SigP (hφ : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))) {X : SimpleGraph (Fin n)} (hX : ((X).edgeSet.ncard = n - 1 ∧ ∀ A0 : SimpleGraph (Fin n), A0.edgeSet.ncard = 2 → Sub A0 (X) → ((A0).edgeSet.ncard = 2 ∧ ∀ Y0 : SimpleGraph (Fin n), Y0.edgeSet.ncard = n - 1 → Sub (A0) Y0))) : (((φ X)).edgeSet.ncard = n - 1 ∧ ∀ A0 : SimpleGraph (Fin n), A0.edgeSet.ncard = 2 → Sub A0 ((φ X)) → ((A0).edgeSet.ncard = 2 ∧ ∀ Y0 : SimpleGraph (Fin n), Y0.edgeSet.ncard = n - 1 → Sub (A0) Y0)) :=
  ⟨by rw [(aut_ncard hφ)]; exact hX.1, fun B hB hBX => by
    obtain ⟨A, hA⟩ := hφ.2 B
    have hAc : A.edgeSet.ncard = 2 := by rw [← (aut_ncard hφ) A, ncard_eq_of_iso hA.some, hB]
    have : Sub A X := (hφ.1 _ _).mpr (sub_trans (sub_of_iso hA.some) hBX)
    exact PiP_of_iso hA ((aut_PiP hφ) (hX.2 A hAc this))⟩

lemma SigP_star (hn : 3 ≤ n) (c : Fin n) : ((((fromRel fun x _ => x = c))).edgeSet.ncard = n - 1 ∧ ∀ A0 : SimpleGraph (Fin n), A0.edgeSet.ncard = 2 → Sub A0 (((fromRel fun x _ => x = c))) → ((A0).edgeSet.ncard = 2 ∧ ∀ Y0 : SimpleGraph (Fin n), Y0.edgeSet.ncard = n - 1 → Sub (A0) Y0)) := by
  refine ⟨starAt_ncard c, fun A hA hAs => ⟨hA, fun X hX => ?_⟩⟩
  obtain ⟨f, hf⟩ := hAs
  obtain ⟨e1, e2, hne, hE⟩ := Set.ncard_eq_two.mp hA
  obtain ⟨u, a, b, hua, hub, hab, hE'⟩ :
      ∃ u a b, u ≠ a ∧ u ≠ b ∧ a ≠ b ∧ A.edgeSet = {s(u, a), s(u, b)} := by
    induction e1 using Sym2.ind with
    | h p q =>
    induction e2 using Sym2.ind with
    | h r t =>
    have hpq : A.Adj p q := by rw [← mem_edgeSet, hE]; simp
    have hrt : A.Adj r t := by rw [← mem_edgeSet, hE]; simp
    have h1 := (f.map_rel hpq).2
    have h2 := (f.map_rel hrt).2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · obtain rfl := hf (h1.trans h2.symm)
      exact ⟨p, q, t, hpq.ne, hrt.ne, fun h => hne (by rw [h]), hE⟩
    · obtain rfl := hf (h1.trans h2.symm)
      exact ⟨p, q, r, hpq.ne, hrt.ne.symm, fun h => hne (by rw [h, Sym2.eq_swap]),
        by rw [hE, Sym2.eq_swap (a := r)]⟩
    · obtain rfl := hf (h1.trans h2.symm)
      exact ⟨q, p, t, hpq.ne.symm, hrt.ne, fun h => hne (by rw [h, Sym2.eq_swap]),
        by rw [hE, Sym2.eq_swap (a := p)]⟩
    · obtain rfl := hf (h1.trans h2.symm)
      exact ⟨q, p, r, hpq.ne.symm, hrt.ne.symm, fun h => hne (by rw [h]),
        by rw [hE, Sym2.eq_swap (a := p), Sym2.eq_swap (a := r)]⟩
  obtain ⟨v, x, y, hxy, hvx, hvy⟩ := exists_cherry hn X hX
  obtain ⟨σ, hσu, hσa, hσb⟩ := exists_perm3 hua hub hab hvx.ne hvy.ne hxy
  refine ⟨⟨σ, fun {p q} hpq => ?_⟩, σ.injective⟩
  have hm : s(p, q) ∈ A.edgeSet := hpq
  rw [hE'] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
  rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · simpa [hσu, hσa] using hvx
  · simpa [hσu, hσa] using hvx.symm
  · simpa [hσu, hσb] using hvy
  · simpa [hσu, hσb] using hvy.symm

lemma iso_star_of_SigP (hn : 5 ≤ n) {X : SimpleGraph (Fin n)} (hX : ((X).edgeSet.ncard = n - 1 ∧ ∀ A0 : SimpleGraph (Fin n), A0.edgeSet.ncard = 2 → Sub A0 (X) → ((A0).edgeSet.ncard = 2 ∧ ∀ Y0 : SimpleGraph (Fin n), Y0.edgeSet.ncard = n - 1 → Sub (A0) Y0))) (c : Fin n) :
    Nonempty (X ≃g (fromRel fun x _ => x = c)) := by
  classical
  by_cases hdis : ∃ a b c' d, X.Adj a b ∧ X.Adj c' d ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d
  · exfalso
    obtain ⟨a, b, c', d, hab, hcd, h1, h2, h3, h4⟩ := hdis
    let A : SimpleGraph (Fin n) := fromEdgeSet {s(a, b), s(c', d)}
    have hAE : A.edgeSet = {s(a, b), s(c', d)} := by
      rw [edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simpa using hab.ne⟩
        · exact ⟨Or.inr rfl, by simpa using hcd.ne⟩
    have hA : A.edgeSet.ncard = 2 := by
      rw [hAE, Set.ncard_pair]
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
      · exact h1 h
      · exact h2 h
    have hle : A ≤ X := by
      intro p q hpq
      rw [fromEdgeSet_adj] at hpq
      obtain ⟨hm, -⟩ := hpq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
      rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hab
      · exact hab.symm
      · exact hcd
      · exact hcd.symm
    obtain ⟨f, hf⟩ := (hX.2 A hA (sub_of_le hle)).2 ((fromRel fun x _ => x = c)) (starAt_ncard c)
    have e1 : A.Adj a b := by rw [← mem_edgeSet, hAE]; simp
    have e2 : A.Adj c' d := by rw [← mem_edgeSet, hAE]; simp
    have k1 := (f.map_rel e1).2
    have k2 := (f.map_rel e2).2
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
    · exact h1 (hf (k1.trans k2.symm))
    · exact h2 (hf (k1.trans k2.symm))
    · exact h3 (hf (k1.trans k2.symm))
    · exact h4 (hf (k1.trans k2.symm))
  · have hno : ∀ a b c' d, X.Adj a b → X.Adj c' d → a = c' ∨ a = d ∨ b = c' ∨ b = d := by
      intro a b c' d hab hcd
      by_contra hh
      push_neg at hh
      exact hdis ⟨a, b, c', d, hab, hcd, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩
    obtain ⟨w, hw⟩ := common_vertex X (by rw [hX.1]; omega) hno
    have hle : X ≤ (fromRel fun x _ => x = w) := fun a b hab => ⟨hab.ne, hw a b hab⟩
    have hi := iso_of_sub (sub_of_le hle) (by rw [hX.1, starAt_ncard])
    exact iso_trans hi (starAt_iso w c)

/-- Every automorphism fixes the star `K_{1,n-1}` (for `n ≥ 5`). -/
theorem star_fixed (hn : 5 ≤ n) (hφ : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))) (c : Fin n) :
    Nonempty (φ ((fromRel fun x _ => x = c)) ≃g (fromRel fun x _ => x = c)) :=
  iso_star_of_SigP hn ((aut_SigP hφ) (SigP_star (by omega) c)) c

/-- Every automorphism fixes the complement of the star, `K_{n-1} + K_1`. -/
theorem costar_fixed (hn : 5 ≤ n) (hφ : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))) (c : Fin n) :
    Nonempty (φ ((fromRel fun x _ => x = c))ᶜ ≃g ((fromRel fun x _ => x = c))ᶜ) := by
  have := iso_compl (star_fixed hn (aut_compl hφ) c)
  simpa using this


/-! ## Graphs with an isolated vertex -/

lemma hasIso_iff_sub (G : SimpleGraph (Fin n)) (c : Fin n) : (∃ v, ∀ w, ¬ (G).Adj v w) ↔ Sub G ((fromRel fun x _ => x = c))ᶜ := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨⟨Equiv.swap v c, fun {a b} hab => ?_⟩, (Equiv.swap v c).injective⟩
    have ha : a ≠ v := fun h => hv b (h ▸ hab)
    have hb : b ≠ v := fun h => hv a (h ▸ hab.symm)
    have k1 : Equiv.swap v c a ≠ c := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]; exact ha
    have k2 : Equiv.swap v c b ≠ c := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]; exact hb
    rw [compl_adj]
    refine ⟨fun h => hab.ne ((Equiv.swap v c).injective h), fun h => ?_⟩
    rcases h.2 with h' | h'
    · exact k1 h'
    · exact k2 h'
  · rintro ⟨f, hf⟩
    have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
    obtain ⟨v, hv⟩ := hb.2 c
    refine ⟨v, fun w hw => ?_⟩
    have := f.map_rel hw
    rw [hv] at this
    simp [compl_adj, fromRel_adj] at this


/-! ## The ideal of graphs with an isolated vertex is a copy of the poset on one fewer vertex -/

section Ext
variable {m : ℕ}

lemma ext_adj_castSucc (H : SimpleGraph (Fin m)) (i j : Fin m) :
    (H.map Fin.castSuccEmb).Adj i.castSucc j.castSucc ↔ H.Adj i j := by
  rw [map_adj]
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    simp only [Fin.coe_castSuccEmb] at hu hv
    rw [← Fin.castSucc_injective _ hu, ← Fin.castSucc_injective _ hv]; exact h
  · exact fun h => ⟨i, j, h, rfl, rfl⟩

lemma ext_not_adj_last (H : SimpleGraph (Fin m)) (b : Fin (m + 1)) :
    ¬ (H.map Fin.castSuccEmb).Adj (Fin.last m) b := by
  rw [map_adj]
  rintro ⟨i, j, -, hi, -⟩
  exact Fin.castSucc_ne_last i hi

lemma ext_hasIso (H : SimpleGraph (Fin m)) : (∃ v, ∀ w, ¬ ((H.map Fin.castSuccEmb)).Adj v w) :=
  ⟨Fin.last m, ext_not_adj_last H⟩

lemma ext_sub_of {H H' : SimpleGraph (Fin m)} (h : Sub H H') :
    Sub (H.map Fin.castSuccEmb) (H'.map Fin.castSuccEmb) := by
  obtain ⟨f, hf⟩ := h
  let F : Fin (m + 1) → Fin (m + 1) := Fin.lastCases (Fin.last m) (fun i => (f i).castSucc)
  have hFc : ∀ i, F i.castSucc = (f i).castSucc := fun i => by simp [F]
  have hFl : F (Fin.last m) = Fin.last m := by simp [F]
  refine ⟨⟨F, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩
  · induction a using Fin.lastCases with
    | last => exact absurd hab (ext_not_adj_last H b)
    | cast i =>
      induction b using Fin.lastCases with
      | last => exact absurd hab.symm (ext_not_adj_last H _)
      | cast j =>
        rw [hFc, hFc, ext_adj_castSucc]
        exact f.map_rel ((ext_adj_castSucc H i j).mp hab)
  · change F a = F b at hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => rw [hFl, hFc] at hab; exact absurd hab.symm (Fin.castSucc_ne_last _)
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [hFl, hFc] at hab; exact absurd hab (Fin.castSucc_ne_last _)
      | cast j =>
        rw [hFc, hFc] at hab
        rw [hf (Fin.castSucc_injective _ hab)]

lemma sub_of_ext_sub {H H' : SimpleGraph (Fin m)}
    (h : Sub (H.map Fin.castSuccEmb) (H'.map Fin.castSuccEmb)) : Sub H H' := by
  classical
  obtain ⟨f, hf⟩ := h
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  obtain ⟨x, hx⟩ := hb.2 (Fin.last m)
  have hxiso : ∀ y, ¬ (H.map Fin.castSuccEmb).Adj x y := fun y hy => by
    have := f.map_rel hy
    rw [hx] at this
    exact ext_not_adj_last H' _ this
  let σ := Equiv.swap x (Fin.last m)
  have hσ : ∀ {a b}, (H.map Fin.castSuccEmb).Adj a b →
      (H.map Fin.castSuccEmb).Adj (σ a) (σ b) := by
    intro a b hab
    have ha1 : a ≠ x := fun h => hxiso b (h ▸ hab)
    have hb1 : b ≠ x := fun h => hxiso a (h ▸ hab.symm)
    have ha2 : a ≠ Fin.last m := fun h => ext_not_adj_last H b (h ▸ hab)
    have hb2 : b ≠ Fin.last m := fun h => ext_not_adj_last H a (h ▸ hab.symm)
    rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    exact hab
  let g : Fin (m + 1) → Fin (m + 1) := fun a => f (σ a)
  have hg : Function.Injective g := hf.comp σ.injective
  have hgl : g (Fin.last m) = Fin.last m := by simp only [g, σ, Equiv.swap_apply_right]; exact hx
  have hne : ∀ i : Fin m, g i.castSucc ≠ Fin.last m := fun i h =>
    Fin.castSucc_ne_last i (hg (h.trans hgl.symm))
  refine ⟨⟨fun i => (g i.castSucc).castPred (hne i), fun {i j} hij => ?_⟩, fun i j hij => ?_⟩
  · rw [← ext_adj_castSucc H', Fin.castSucc_castPred, Fin.castSucc_castPred]
    exact f.map_rel (hσ ((ext_adj_castSucc H i j).mpr hij))
  · change (g i.castSucc).castPred (hne i) = (g j.castSucc).castPred (hne j) at hij
    exact Fin.castSucc_injective _ (hg (Fin.castPred_inj.mp hij))

lemma ext_sub_iff {H H' : SimpleGraph (Fin m)} :
    Sub (H.map Fin.castSuccEmb) (H'.map Fin.castSuccEmb) ↔ Sub H H' :=
  ⟨sub_of_ext_sub, ext_sub_of⟩

lemma ext_iso {H H' : SimpleGraph (Fin m)} (h : Nonempty (H ≃g H')) :
    Nonempty (H.map Fin.castSuccEmb ≃g H'.map Fin.castSuccEmb) :=
  iso_of_sub_sub (ext_sub_of (sub_of_iso h.some)) (ext_sub_of (sub_of_iso h.some.symm))

/-- A graph with an isolated vertex is, up to isomorphism, a graph on one fewer vertex plus an
isolated last vertex. -/
lemma ext_res {G : SimpleGraph (Fin (m + 1))} (hG : (∃ v, ∀ w, ¬ (G).Adj v w)) :
    ∃ H : SimpleGraph (Fin m), Nonempty (H.map Fin.castSuccEmb ≃g G) := by
  obtain ⟨v, hvi⟩ := hG
  let σ := Equiv.swap v (Fin.last m)
  refine ⟨G.comap (fun i => σ i.castSucc), ⟨⟨σ, fun {a b} => ?_⟩⟩⟩
  induction a using Fin.lastCases with
  | last =>
    simp only [σ, Equiv.swap_apply_right]
    exact iff_of_false (hvi _) (ext_not_adj_last _ _)
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      simp only [σ, Equiv.swap_apply_right]
      exact iff_of_false (fun h => hvi _ h.symm) (fun h => ext_not_adj_last _ _ h.symm)
    | cast j =>
      rw [ext_adj_castSucc]
      rfl

end Ext

/-- The induction step on the number of vertices: rigidity on `m` vertices forces every
automorphism on `m + 1` vertices to fix each graph with an isolated vertex. -/
theorem iso_step {m : ℕ} (hm : 4 ≤ m)
    (IH : ∀ ψ : SimpleGraph (Fin m) → SimpleGraph (Fin m), ((∀ G H, Sub G H ↔ Sub (ψ G) (ψ H)) ∧ ∀ H : SimpleGraph (Fin m), ∃ G, Nonempty (ψ G ≃g H)) →
      ∀ H, Nonempty (ψ H ≃g H))
    {φ : SimpleGraph (Fin (m + 1)) → SimpleGraph (Fin (m + 1))} (hφ : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin (m + 1)), ∃ G, Nonempty (φ G ≃g H)))
    (G : SimpleGraph (Fin (m + 1))) (hG : (∃ v, ∀ w, ¬ (G).Adj v w)) : Nonempty (φ G ≃g G) := by
  let T : SimpleGraph (Fin (m + 1)) := ((fromRel fun x _ => x = (Fin.last m)))ᶜ
  have hT : Nonempty (φ T ≃g T) := costar_fixed (by omega) hφ _
  have pres : ∀ X, (∃ v, ∀ w, ¬ (X).Adj v w) → (∃ v, ∀ w, ¬ ((φ X)).Adj v w) := fun X hX => by
    rw [hasIso_iff_sub _ (Fin.last m)] at hX ⊢
    exact sub_trans ((hφ.1 _ _).mp hX) (sub_of_iso hT.some)
  have refl' : ∀ X, (∃ v, ∀ w, ¬ ((φ X)).Adj v w) → (∃ v, ∀ w, ¬ (X).Adj v w) := fun X hX => by
    rw [hasIso_iff_sub _ (Fin.last m)] at hX ⊢
    exact (hφ.1 _ _).mpr (sub_trans hX (sub_of_iso hT.some.symm))
  have key0 : ∀ H : SimpleGraph (Fin m), ∃ H' : SimpleGraph (Fin m),
      Nonempty (H'.map Fin.castSuccEmb ≃g φ (H.map Fin.castSuccEmb)) :=
    fun H => ext_res (pres _ (ext_hasIso H))
  choose ψ key using key0
  have hψ : ((∀ G H, Sub G H ↔ Sub (ψ G) (ψ H)) ∧ ∀ H : SimpleGraph (Fin m), ∃ G, Nonempty (ψ G ≃g H)) := by
    refine ⟨fun H H' => ?_, fun K => ?_⟩
    · rw [← ext_sub_iff (H := H), hφ.1, ← ext_sub_iff (H := ψ H)]
      exact ⟨sub_congr (iso_symm (key H)) (iso_symm (key H')),
        sub_congr (key H) (key H')⟩
    · obtain ⟨G0, hG0⟩ := hφ.2 (K.map Fin.castSuccEmb)
      have hG0i : (∃ v, ∀ w, ¬ (G0).Adj v w) := refl' _ (by
        rw [hasIso_iff_sub _ (Fin.last m)] at ⊢
        exact sub_trans (sub_of_iso hG0.some)
          ((hasIso_iff_sub _ (Fin.last m)).mp (ext_hasIso K)))
      obtain ⟨H0, hH0⟩ := ext_res hG0i
      refine ⟨H0, ?_⟩
      have h1 : Nonempty ((ψ H0).map Fin.castSuccEmb ≃g K.map Fin.castSuccEmb) :=
        iso_trans (key _) (iso_trans ((aut_iso hφ) hH0) hG0)
      exact iso_of_sub_sub (ext_sub_iff.mp (sub_of_iso h1.some))
        (ext_sub_iff.mp (sub_of_iso h1.some.symm))
  have hext : ∀ H : SimpleGraph (Fin m), Nonempty (φ (H.map Fin.castSuccEmb) ≃g H.map Fin.castSuccEmb) := fun H =>
    iso_trans (iso_symm (key H)) (ext_iso (IH ψ hψ H))
  obtain ⟨H0, hGr⟩ := ext_res hG
  exact iso_trans ((aut_iso hφ) (iso_symm hGr)) (iso_trans (hext _) hGr)

end MO153208R2

namespace OMA.R_mo_153208_R2

open OMA.S_mo_153208 MO153208R2

/-- Base case: the poset of graphs on five vertices is rigid (true by a finite computation). -/
def H1 : Prop :=
  ∀ φ : SimpleGraph (Fin 5) → SimpleGraph (Fin 5),
    (∀ G H : SimpleGraph (Fin 5), Sub G H ↔ Sub (φ G) (φ H)) →
    (∀ H : SimpleGraph (Fin 5), ∃ G, Nonempty (φ G ≃g H)) →
    ∀ G : SimpleGraph (Fin 5), Nonempty (φ G ≃g G)

/-- Core: an automorphism that fixes every graph with an isolated vertex and every graph with a
universal vertex fixes every graph. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ φ : SimpleGraph (Fin n) → SimpleGraph (Fin n),
    (∀ G H : SimpleGraph (Fin n), Sub G H ↔ Sub (φ G) (φ H)) →
    (∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H)) →
    (∀ G : SimpleGraph (Fin n), (∃ v, ∀ w, ¬ G.Adj v w) → Nonempty (φ G ≃g G)) →
    (∀ G : SimpleGraph (Fin n), (∃ v, ∀ w, v ≠ w → G.Adj v w) → Nonempty (φ G ≃g G)) →
    ∀ G : SimpleGraph (Fin n), Nonempty (φ G ≃g G)

theorem main : H1 → H2 → type_of% @OMA.S_mo_153208.main := by
  intro h1 h2 n hn
  induction n, hn using Nat.le_induction with
  | base => exact h1
  | succ m hm IH =>
    intro φ hφ hs
    have hA : ((∀ G H, Sub G H ↔ Sub (φ G) (φ H)) ∧ ∀ H : SimpleGraph (Fin (m + 1)), ∃ G, Nonempty (φ G ≃g H)) := ⟨hφ, hs⟩
    have IH' : ∀ ψ : SimpleGraph (Fin m) → SimpleGraph (Fin m), ((∀ G H, Sub G H ↔ Sub (ψ G) (ψ H)) ∧ ∀ H : SimpleGraph (Fin m), ∃ G, Nonempty (ψ G ≃g H)) →
        ∀ H, Nonempty (ψ H ≃g H) := fun ψ hψ => IH ψ hψ.1 hψ.2
    refine h2 (m + 1) (by omega) φ hφ hs (fun G hG => iso_step (by omega) IH' hA G hG)
      (fun G hG => ?_)
    obtain ⟨v, hv⟩ := hG
    have hGc : (∃ v, ∀ w, ¬ (Gᶜ).Adj v w) := ⟨v, fun w hw => by
      rw [compl_adj] at hw
      exact hw.2 (hv w hw.1)⟩
    have := iso_compl (iso_step (by omega) IH' (aut_compl hA) Gᶜ hGc)
    simpa using this

end OMA.R_mo_153208_R2
