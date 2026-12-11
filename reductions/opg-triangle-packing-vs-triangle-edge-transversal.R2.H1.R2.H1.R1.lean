import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2
import Mathlib.Combinatorics.Hall.Basic

/-!
In the triangle-support link of a vertex, a nonempty bipartite component gives
an edge reduction. On its larger side, take a smallest nonempty subset whose
neighborhood is no larger than the subset. This subset meets Hall's condition
with equality for its full neighborhood. The matching gives a triangle packing
and the neighborhood gives a spoke cover for the packed endpoints.
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2_H1_R1

open Finset

private theorem bipartite_link_matching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (L R : Finset V) (hne : L.Nonempty)
    (hle : R.card ≤ L.card) (hdis : Disjoint L R)
    (hL : ∀ a ∈ L, G.Adj v a ∧ ∃ b, G.Adj v b ∧ G.Adj a b)
    (hLR : ∀ a ∈ L, ∀ b, G.Adj v b → G.Adj a b → b ∈ R) :
    ∃ (M : Finset (V × V)) (C : Finset V), M.Nonempty ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2) ∧
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1, a.2} : Finset V) {b.1, b.2}) ∧
      (∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
        (∃ p ∈ M, a ∈ ({p.1, p.2} : Finset V) ∨ b ∈ ({p.1, p.2} : Finset V)) →
        a ∈ C ∨ b ∈ C) := by
  classical
  let nbr (a : V) := R.filter fun b => G.Adj v b ∧ G.Adj a b
  let N (T : Finset V) := T.biUnion nbr
  have hmono {T U : Finset V} (h : T ⊆ U) : N T ⊆ N U := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨a, h ha, hab⟩
  have hsub (T : Finset V) : N T ⊆ R := by
    intro b hb
    obtain ⟨a, _, hab⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hab).1
  let choices : Finset (Finset V) := univ.filter fun T => T ⊆ L ∧ T.Nonempty ∧ (N T).card ≤ T.card
  have hLchoice : L ∈ choices := by
    simp [choices, hne, (card_le_card (hsub L)).trans hle]
  obtain ⟨S, hS, hmin⟩ := exists_min_image choices Finset.card ⟨L, hLchoice⟩
  have hS' : S ⊆ L ∧ S.Nonempty ∧ (N S).card ≤ S.card := by simpa [choices] using hS
  have hNne : (N S).Nonempty := by
    obtain ⟨a, ha⟩ := hS'.2.1
    obtain ⟨_, b, hvb, hab⟩ := hL a (hS'.1 ha)
    exact ⟨b, mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hLR a (hS'.1 ha) b hvb hab, hvb, hab⟩⟩⟩
  have hall {T : Finset V} (hTS : T ⊆ S) : T.card ≤ (N T).card := by
    by_contra! hdef
    have hTne : T.Nonempty := card_pos.mp (by omega)
    have hT : T ∈ choices := by
      simp [choices, hTS.trans hS'.1, hTne, hdef.le]
    have heq : T = S := eq_of_subset_of_card_le hTS (hmin T hT)
    subst T
    obtain ⟨a, ha⟩ := hS'.2.1
    have hcard := card_erase_of_mem ha
    have hpos := hNne.card_pos
    have hSne : (S.erase a).Nonempty := card_pos.mp (by omega)
    have hle' : (N (S.erase a)).card ≤ (S.erase a).card := by
      have hm := card_le_card (hmono (erase_subset a S))
      omega
    have hc : S.erase a ∈ choices := by
      simp [choices, (erase_subset a S).trans hS'.1, hSne, hle']
    have := hmin (S.erase a) hc
    omega
  obtain ⟨f, hf, hfn⟩ : ∃ f : (↥S) → V, Function.Injective f ∧ ∀ a, f a ∈ nbr a.val := by
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' fun a : (↥S) => nbr a.val).mp
    intro T
    have hTS : T.image Subtype.val ⊆ S := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha
      exact b.property
    have hh := hall hTS
    simpa only [card_image_of_injective T Subtype.val_injective, N, image_biUnion] using hh
  let pair (a : (↥S)) : V × V := (a.val, f a)
  let M := univ.image pair
  have hMc : M.card = S.card := by
    rw [show M = univ.image pair from rfl, card_image_of_injective _ (fun _ _ h =>
      Subtype.ext (congrArg Prod.fst h)), card_univ, Fintype.card_coe]
  have hright (a : (↥S)) : f a ∈ N S := mem_biUnion.mpr ⟨a.val, a.property, hfn a⟩
  have hleft (a : (↥S)) : a.val ∈ L := hS'.1 a.property
  have hcover {a b : V} (hvb : G.Adj v b) (hab : G.Adj a b) (p : (↥S))
      (ha : a ∈ ({p.val, f p} : Finset V)) : a ∈ N S ∨ b ∈ N S := by
    rcases mem_insert.mp ha with rfl | ha
    · exact Or.inr (mem_biUnion.mpr
        ⟨p.val, p.property, mem_filter.mpr ⟨hLR p.val (hleft p) b hvb hab, hvb, hab⟩⟩)
    · exact Or.inl ((mem_singleton.mp ha).symm ▸ hright p)
  refine ⟨M, N S, card_pos.mp (hMc ▸ hS'.2.1.card_pos), hMc.symm ▸ hS'.2.2, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := mem_image.mp he
    exact ⟨(hL p.val (hleft p)).1, (mem_filter.mp (hfn p)).2⟩
  · intro a ha b hb hab
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    obtain ⟨q, _, rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro x hx hy
    change x ∈ ({p.val, f p} : Finset V) at hx
    change x ∈ ({q.val, f q} : Finset V) at hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with he | he
    · exact hab (congrArg pair (Subtype.ext he))
    · exact disjoint_left.mp hdis (hleft p) (he.symm ▸ hsub S (hright q))
    · exact disjoint_left.mp hdis (he.symm ▸ hleft q) (hsub S (hright p))
    · exact hab (congrArg pair (hf he))
  · intro a b hva hvb hab hmeet
    obtain ⟨e, he, htouch⟩ := hmeet
    obtain ⟨p, _, rfl⟩ := mem_image.mp he
    exact htouch.elim (hcover hvb hab p) (fun h => (hcover hva hab.symm p h).symm)

/-- The small support link is subcubic and has no nonempty bipartite component. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
  G.CliqueFree 4 →
  (∀ P : Finset (Finset V), P.Nonempty →
    (∀ t ∈ P, G.IsNClique 3 t) →
    (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
    ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
      ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
        ∃ t ∈ P, 1 < (t ∩ u).card) →
  (∀ v w, G.Adj v w → (∃ z, G.Adj v z ∧ G.Adj w z) →
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj w a ∧ G.Adj v b ∧ G.Adj w b) →
  ∀ (v : V) (A : Finset V), A.Nonempty → A.card ≤ 10 →
    (∀ w, w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z) →
    (∀ L R : Finset V, L ⊆ A → R ⊆ A → Disjoint L R → L.Nonempty → R.Nonempty →
      (∀ a ∈ L, ∀ b ∈ A, G.Adj a b → b ∈ R) →
      (∀ a ∈ R, ∀ b ∈ A, G.Adj a b → b ∈ L) → False) →
    (∀ a ∈ A, ∀ B : Finset V, B ⊆ A → (∀ b ∈ B, G.Adj a b) → B.card ≤ 3) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- The small support link has a vertex of link degree at least four and no bipartite component. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
  G.CliqueFree 4 →
  (∀ P : Finset (Finset V), P.Nonempty →
    (∀ t ∈ P, G.IsNClique 3 t) →
    (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
    ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
      ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
        ∃ t ∈ P, 1 < (t ∩ u).card) →
  (∀ v w, G.Adj v w → (∃ z, G.Adj v z ∧ G.Adj w z) →
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj w a ∧ G.Adj v b ∧ G.Adj w b) →
  ∀ (v : V) (A : Finset V), A.Nonempty → A.card ≤ 10 →
    (∀ w, w ∈ A ↔ G.Adj v w ∧ ∃ z, G.Adj v z ∧ G.Adj w z) →
    (∀ L R : Finset V, L ⊆ A → R ⊆ A → Disjoint L R → L.Nonempty → R.Nonempty →
      (∀ a ∈ L, ∀ b ∈ A, G.Adj a b → b ∈ R) →
      (∀ a ∈ R, ∀ b ∈ A, G.Adj a b → b ∈ L) → False) →
    (∃ a ∈ A, ∃ B : Finset V, B ⊆ A ∧ (∀ b ∈ B, G.Adj a b) ∧ 4 ≤ B.card) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2.H1 := by
  intro hsmall hlarge V _ _ G k hfree hcore hno hcode hlink hpack
  obtain ⟨v, A, hA, hsize, hsupp⟩ := hlink
  have hbip (L R : Finset V) (hLA : L ⊆ A) (hRA : R ⊆ A) (hd : Disjoint L R)
      (hL : L.Nonempty) (hR : R.Nonempty)
      (hLR : ∀ a ∈ L, ∀ b ∈ A, G.Adj a b → b ∈ R)
      (hRL : ∀ a ∈ R, ∀ b ∈ A, G.Adj a b → b ∈ L) : False := by
    have left (a : V) (ha : a ∈ L) (b : V) (hvb : G.Adj v b) (hab : G.Adj a b) : b ∈ R :=
      hLR a ha b ((hsupp b).mpr ⟨hvb, a, ((hsupp a).mp (hLA ha)).1, hab.symm⟩) hab
    have right (a : V) (ha : a ∈ R) (b : V) (hvb : G.Adj v b) (hab : G.Adj a b) : b ∈ L :=
      hRL a ha b ((hsupp b).mpr ⟨hvb, a, ((hsupp a).mp (hRA ha)).1, hab.symm⟩) hab
    have certify (M : Finset (V × V)) (C : Finset V) (hm : M.Nonempty) (hc : C.card ≤ M.card)
        (hM : ∀ e ∈ M, G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2)
        (hdM : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1, a.2} : Finset V) {b.1, b.2})
        (hcover : ∀ a b, G.Adj v a → G.Adj v b → G.Adj a b →
          (∃ p ∈ M, a ∈ ({p.1, p.2} : Finset V) ∨ b ∈ ({p.1, p.2} : Finset V)) →
          a ∈ C ∨ b ∈ C) : False := by
      apply hno
      refine ⟨v, M, C, hm, hc, hM, hdM, fun a b hva hvb hab hmeet => ?_⟩
      exact (hcover a b hva hvb hab hmeet).imp_right Or.inl
    rcases le_total R.card L.card with hle | hle
    · obtain ⟨M, C, hm, hc, hM, hdM, hcover⟩ := bipartite_link_matching G v L R hL hle hd
        (fun a ha => (hsupp a).mp (hLA ha)) left
      exact certify M C hm hc hM hdM hcover
    · obtain ⟨M, C, hm, hc, hM, hdM, hcover⟩ := bipartite_link_matching G v R L hR hle hd.symm
        (fun a ha => (hsupp a).mp (hRA ha)) right
      exact certify M C hm hc hM hdM hcover
  by_cases hdeg : ∀ a ∈ A, ∀ B : Finset V, B ⊆ A → (∀ b ∈ B, G.Adj a b) → B.card ≤ 3
  · exact hsmall V G k hfree hcore hcode v A hA hsize hsupp hbip hdeg hpack
  · have hhigh : ∃ a ∈ A, ∃ B : Finset V, B ⊆ A ∧ (∀ b ∈ B, G.Adj a b) ∧ 4 ≤ B.card := by
      push Not at hdeg
      obtain ⟨a, ha, B, hB, hab, hcard⟩ := hdeg
      exact ⟨a, ha, B, hB, hab, by omega⟩
    exact hlarge V G k hfree hcore hcode v A hA hsize hsupp hbip hhigh hpack

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R2_H1_R1
