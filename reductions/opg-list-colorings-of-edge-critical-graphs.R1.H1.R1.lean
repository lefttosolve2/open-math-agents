import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1
import Mathlib

/-!
For two distinct lists in a palette of size Δ+1, the common colors have size
Δ−1 and each list has one private color. Color after deleting an edge, then
split a color class into the two private colors. A class avoiding all
same-list neighbors of the deleted edge lets that edge be inserted too.
-/

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1

open OMA.S_opg_list_colorings_of_edge_critical_graphs Finset SimpleGraph
open scoped Classical

noncomputable section

private def Palette {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : Sym2 V → Finset ℕ) : Finset ℕ :=
  univ.biUnion fun e : G.edgeSet => L e.val

private def Touch {V : Type} (e f : Sym2 V) : Prop :=
  e ≠ f ∧ ∃ u : V, u ∈ e ∧ u ∈ f

private def SameListNeighbors {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : Sym2 V → Finset ℕ) (e : Sym2 V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun f => Touch e f ∧ L f = L e

private def TwoLists {V : Type} (G : SimpleGraph V) (L : Sym2 V → Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ≠ B ∧ ∀ e ∈ G.edgeSet, L e = A ∨ L e = B

private def ListColorable {V : Type} (G : SimpleGraph V) (L : Sym2 V → Finset ℕ) : Prop :=
  ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

private lemma touch_symm {V : Type} {e f : Sym2 V} (h : Touch e f) : Touch f e := by
  obtain ⟨hne,u,heu,hfu⟩ := h
  exact ⟨hne.symm,u,hfu,heu⟩

private lemma colors_of_touch {V : Type} {α : Type} {G : SimpleGraph V} {c : Sym2 V → α}
    (hc : IsProperEdgeColoring G c) {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (ht : Touch e f) : c e ≠ c f := by
  obtain ⟨hne,u,heu,hfu⟩ := ht
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp heu
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hfu
  exact hc u v w he hf (fun h => hne (congrArg (fun x => s(u,x)) h))

private lemma split_class {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : Sym2 V → Finset ℕ)
    (hdelete : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (hsize : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (hpal : (Palette G L).card = G.maxDegree + 1) (htwo : TwoLists G L)
    {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hsparse : (SameListNeighbors G L e).card < G.maxDegree) : ListColorable G L := by
  obtain ⟨X,Y,hXY,hcover⟩ := htwo
  let A := L e
  obtain ⟨f,hf,hfA⟩ : ∃ f ∈ G.edgeSet, L f ≠ A := by
    by_contra! hn
    have hsub : Palette G L ⊆ A := by
      intro x hx
      obtain ⟨g,_,hg⟩ := mem_biUnion.mp hx
      exact hn g g.property ▸ hg
    have hle := card_le_card hsub
    rw [hpal,hsize e he] at hle
    omega
  let B := L f
  have hAB (g : Sym2 V) (hg : g ∈ G.edgeSet) : L g = A ∨ L g = B := by
    rcases hcover e he with heX | heY <;> rcases hcover f hf with hfX | hfY
    · exact (hfA (hfX.trans heX.symm)).elim
    · simpa only [A,B,heX,hfY] using hcover g hg
    · simpa only [A,B,heY,hfX,or_comm] using hcover g hg
    · exact (hfA (hfY.trans heY.symm)).elim
  have hU : Palette G L = A ∪ B := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,_,hg⟩ := mem_biUnion.mp hx
      rcases hAB g g.property with h | h
      · exact mem_union_left _ (h ▸ hg)
      · exact mem_union_right _ (h ▸ hg)
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_biUnion.mpr ⟨⟨e,he⟩,mem_univ _,hx⟩
      · exact mem_biUnion.mpr ⟨⟨f,hf⟩,mem_univ _,hx⟩
  have hA : A.card = G.maxDegree := hsize e he
  have hB : B.card = G.maxDegree := hsize f hf
  obtain ⟨a,ha,haB⟩ : ∃ a ∈ A, a ∉ B := by
    by_contra! h
    exact hfA (eq_of_subset_of_card_le h (by rw [hA,hB])).symm
  obtain ⟨b,hb,hbA⟩ : ∃ b ∈ B, b ∉ A := by
    by_contra! h
    exact hfA (eq_of_subset_of_card_le h (by rw [hA,hB]))
  have hab : a ≠ b := fun h => haB (h.symm ▸ hb)
  obtain ⟨c,hc⟩ := hdelete e he
  let used := (SameListNeighbors G L e).image c
  have hused : used.card < (univ : Finset (Fin G.maxDegree)).card := by
    simpa using card_image_le.trans_lt hsparse
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hused
  let D := (univ : Finset (Fin G.maxDegree)).erase i
  let C := A ∩ B
  have hC : C.card = D.card := by
    have hu := card_union_add_card_inter A B
    rw [← hU,hpal,hA,hB] at hu
    change G.maxDegree + 1 + C.card = G.maxDegree + G.maxDegree at hu
    have hd : D.card = G.maxDegree - 1 := by simp [D]
    omega
  let equiv : D ≃ C := (Fintype.equivFin D).trans
    ((finCongr (by simpa using hC.symm)).trans (Fintype.equivFin C).symm)
  let common (j : Fin G.maxDegree) (hj : j ≠ i) : ℕ :=
    (equiv ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩).val
  let result (g : Sym2 V) : ℕ :=
    if g = e then a else if h : c g ≠ i then common (c g) h else if L g = A then a else b
  have common_mem {j : Fin G.maxDegree} (hj : j ≠ i) : common j hj ∈ C :=
    (equiv ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩).property
  have common_inj {j k : Fin G.maxDegree} {hj : j ≠ i} {hk : k ≠ i}
      (h : common j hj = common k hk) : j = k :=
    congrArg Subtype.val (equiv.injective (Subtype.ext h))
  have common_ne_a {j : Fin G.maxDegree} (hj : j ≠ i) : common j hj ≠ a :=
    fun h => haB (h ▸ (mem_inter.mp (common_mem hj)).2)
  have common_ne_b {j : Fin G.maxDegree} (hj : j ≠ i) : common j hj ≠ b :=
    fun h => hbA (h ▸ (mem_inter.mp (common_mem hj)).1)
  have special_ne_common {g : Sym2 V} {j : Fin G.maxDegree} (hj : j ≠ i) :
      (if L g = A then a else b) ≠ common j hj := by
    split_ifs
    · exact (common_ne_a hj).symm
    · exact (common_ne_b hj).symm
  have hdel {g : Sym2 V} (hg : g ∈ G.edgeSet) (hne : g ≠ e) :
      g ∈ (G.deleteEdges {e}).edgeSet := by
    rw [edgeSet_deleteEdges]
    exact ⟨hg,by simpa using hne⟩
  have at_e {g : Sym2 V} (hg : g ∈ G.edgeSet) (ht : Touch e g) : a ≠ result g := by
    by_cases hgi : c g ≠ i
    · simpa only [result,if_neg ht.1.symm,dif_pos hgi] using (common_ne_a hgi).symm
    · have hLA : L g ≠ A := by
        intro hL
        apply hi
        refine mem_image.mpr ⟨g,mem_filter.mpr ⟨G.mem_edgeFinset.mpr hg,ht,hL⟩,?_⟩
        exact not_ne_iff.mp hgi
      simpa only [result,if_neg ht.1.symm,dif_neg hgi,if_neg hLA] using hab
  have hproper {g k : Sym2 V} (hg : g ∈ G.edgeSet) (hk : k ∈ G.edgeSet)
      (ht : Touch g k) : result g ≠ result k := by
    by_cases hge : g = e
    · subst g
      simpa only [result,if_pos rfl] using at_e hk ht
    by_cases hke : k = e
    · subst k
      simpa only [result,if_pos rfl] using (at_e hg (touch_symm ht)).symm
    have hck := colors_of_touch hc (hdel hg hge) (hdel hk hke) ht
    simp only [result,if_neg hge,if_neg hke]
    by_cases hgi : c g ≠ i <;> by_cases hki : c k ≠ i
    · rw [dif_pos hgi,dif_pos hki]
      exact fun h => hck (common_inj (hj := hgi) (hk := hki) h)
    · rw [dif_pos hgi,dif_neg hki]
      exact (special_ne_common hgi).symm
    · rw [dif_neg hgi,dif_pos hki]
      exact special_ne_common hki
    · exact (hck ((not_ne_iff.mp hgi).trans (not_ne_iff.mp hki).symm)).elim
  refine ⟨result,?_,?_⟩
  · intro u v w huv huw hvw
    apply hproper huv huw
    refine ⟨?_,u,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩
    intro h
    rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (u,w))).mp h with h' | h'
    · exact hvw (congrArg Prod.snd h')
    · have hvu : v = u := congrArg Prod.snd h'
      have huw : u = w := congrArg Prod.fst h'
      exact hvw (hvu.trans huw)
  · intro g hg
    by_cases hge : g = e
    · subst g
      simpa only [result,if_pos rfl] using ha
    by_cases hgi : c g ≠ i
    · simp only [result,if_neg hge,dif_pos hgi]
      rcases hAB g hg with h | h
      · exact h.symm ▸ (mem_inter.mp (common_mem hgi)).1
      · exact h.symm ▸ (mem_inter.mp (common_mem hgi)).2
    · simp only [result,if_neg hge,dif_neg hgi]
      by_cases hL : L g = A
      · rw [if_pos hL,hL]
        exact ha
      · rw [if_neg hL,(hAB g hg).resolve_left hL]
        exact hb

private def Setup {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : Sym2 V → Finset ℕ) : Prop :=
  ¬ EdgeColorable G G.maxDegree ∧
  (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) ∧
  (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) ∧
  (Palette G L).card < G.edgeFinset.card ∧ (Palette G L).card = G.maxDegree + 1 ∧
  (∀ a ∈ Palette G L, ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
    a ∈ L s(u,v) ∧ a ∈ L s(u,w))

/-- Two list types, each edge meeting at least Δ other edges of its own type. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Sym2 V → Finset ℕ), Setup G L → TwoLists G L →
    (∀ e ∈ G.edgeSet, G.maxDegree ≤ (SameListNeighbors G L e).card) → ListColorable G L

/-- The one-extra-color palette with at least three list types. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Sym2 V → Finset ℕ), Setup G L → ¬ TwoLists G L → ListColorable G L

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R1.H1 := by
  intro h1 h2 V _ _ G _ hbad hdelete L hsize hsmall hpal hconflict
  have hsetup : Setup G L := ⟨hbad,hdelete,hsize,hsmall,hpal,hconflict⟩
  by_cases htwo : TwoLists G L
  · by_cases hsparse : ∃ e ∈ G.edgeSet, (SameListNeighbors G L e).card < G.maxDegree
    · obtain ⟨e,he,hs⟩ := hsparse
      exact split_class G L hdelete hsize hpal htwo he hs
    · push Not at hsparse
      exact h1 V G L hsetup htwo hsparse
  · exact h2 V G L hsetup htwo

end

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1
