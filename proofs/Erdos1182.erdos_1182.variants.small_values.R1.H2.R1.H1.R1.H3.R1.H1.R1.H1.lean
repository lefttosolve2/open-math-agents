import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! A triangle-free host on seventeen vertices with independence number at most seven and maximum
degree at most seven admits the order-nine embedding.
Adapted from the label_classes and pair-slot framework of the sibling order-ten proof
Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.
Given an independent seven-set A with complement U of size ten, avoiding the embedding forces every
vertex of U to have at least three contacts in A, every vertex with four or more contacts to have
degree at most one inside U, and every vertex of degree at least two inside U to forbid (2, 1)
contact splits. This forces U either to contain a sunflower of three stars (eliminated by switching
to an independent seven-set inside U) or to decompose into two independent sets with at most one
hub of degree at least two on one side, which always embeds via a matching-plus-vertex or a
star/hub template. -/

namespace Erdos1182OrderNineH1

open SimpleGraph Finset
open scoped Classical

private def hole (i j : Fin 9) : Bool :=
  (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val)

private theorem hole_comm (i j : Fin 9) : hole i j = hole j i := by
  simp only [hole, min_comm i j, max_comm i j]

private def Fits (C : SimpleGraph (Fin 17)) : Prop :=
  ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
    (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false →
    ¬ C.Adj (f i) (f j)

private theorem fits_of_labels (C : SimpleGraph (Fin 17)) {S : Finset (Fin 17)}
    (label : S ≃ Fin 9) (hlabel : ∀ a b : S, C.Adj a b → hole (label a) (label b) = true) :
    Fits C := by
  refine ⟨label.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j hij hbit hadj
  have h := hlabel (label.symm i) (label.symm j) hadj
  simp only [Equiv.apply_symm_apply, hole, min_eq_left hij.le, max_eq_right hij.le, hbit] at h
  cases h

/-- Assign the specified classes to disjoint sets of labels, then label the leftover vertices. -/
private theorem label_classes {S : Finset (Fin 17)} (hS : S.card = 9)
    {k : ℕ} (classes : Fin k → Finset (Fin 17)) (slots : Fin k → Finset (Fin 9))
    (hc : Pairwise fun i j => Disjoint (classes i) (classes j))
    (hs : Pairwise fun i j => Disjoint (slots i) (slots j))
    (hcap : ∀ i, (classes i).card ≤ (slots i).card) :
    ∃ label : S ≃ Fin 9, ∀ (i : Fin k) (v : S), v.val ∈ classes i → label v ∈ slots i := by
  classical
  have hex (i : Fin k) : Nonempty (classes i ↪ slots i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcap i)
  let put (i : Fin k) : classes i ↪ slots i := Classical.choice (hex i)
  let touched : Set S := {v | ∃ i, v.val ∈ classes i}
  let assign (v : S) : Fin 9 :=
    if h : v ∈ touched then (put h.choose ⟨v.val, h.choose_spec⟩).val else 0
  have hpartial (i : Fin k) (v : S) (hv : v.val ∈ classes i) : assign v ∈ slots i := by
    have h : v ∈ touched := ⟨i, hv⟩
    have he : h.choose = i := by
      by_contra hn
      exact Finset.disjoint_left.mp (hc hn) h.choose_spec hv
    simp only [assign, dif_pos h]
    exact he ▸ (put h.choose ⟨v.val, h.choose_spec⟩).property
  have hput {i j : Fin k} {a : classes i} {b : classes j} (h : i = j)
      (hab : (put i a).val = (put j b).val) : a.val = b.val := by
    subst j
    exact congrArg Subtype.val ((put i).injective (Subtype.ext hab))
  have hinj : touched.InjOn assign := by
    intro a ha b hb hab
    have he : ha.choose = hb.choose := by
      by_contra hn
      exact Finset.disjoint_left.mp (hs hn)
        (hpartial ha.choose a ha.choose_spec) (hab ▸ hpartial hb.choose b hb.choose_spec)
    simp only [assign, dif_pos ha, dif_pos hb] at hab
    exact Subtype.ext (hput he hab)
  have hcard : Fintype.card S = (univ : Finset (Fin 9)).card := by simp [hS]
  obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (f := assign) hcard
    (fun _ _ => Finset.mem_univ _) hinj
  refine ⟨e.trans ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro i v hv
  change (e v).val ∈ slots i
  rw [he v ⟨i, hv⟩]
  exact hpartial i v hv

private theorem pairwise_disjoint_6 {α : Type*} [DecidableEq α]
    {s0 s1 s2 s3 s4 s5 : Finset α}
    (h01 : Disjoint s0 s1) (h02 : Disjoint s0 s2) (h03 : Disjoint s0 s3)
    (h04 : Disjoint s0 s4) (h05 : Disjoint s0 s5)
    (h12 : Disjoint s1 s2) (h13 : Disjoint s1 s3) (h14 : Disjoint s1 s4) (h15 : Disjoint s1 s5)
    (h23 : Disjoint s2 s3) (h24 : Disjoint s2 s4) (h25 : Disjoint s2 s5)
    (h34 : Disjoint s3 s4) (h35 : Disjoint s3 s5) (h45 : Disjoint s4 s5) :
    Pairwise fun i j : Fin 6 =>
      Disjoint (![s0, s1, s2, s3, s4, s5] i) (![s0, s1, s2, s3, s4, s5] j) := by
  intro i j hij
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => exact (hij rfl).elim
  | 0, 1 => exact h01 | 1, 0 => exact h01.symm
  | 0, 2 => exact h02 | 2, 0 => exact h02.symm
  | 0, 3 => exact h03 | 3, 0 => exact h03.symm
  | 0, 4 => exact h04 | 4, 0 => exact h04.symm
  | 0, 5 => exact h05 | 5, 0 => exact h05.symm
  | 1, 2 => exact h12 | 2, 1 => exact h12.symm
  | 1, 3 => exact h13 | 3, 1 => exact h13.symm
  | 1, 4 => exact h14 | 4, 1 => exact h14.symm
  | 1, 5 => exact h15 | 5, 1 => exact h15.symm
  | 2, 3 => exact h23 | 3, 2 => exact h23.symm
  | 2, 4 => exact h24 | 4, 2 => exact h24.symm
  | 2, 5 => exact h25 | 5, 2 => exact h25.symm
  | 3, 4 => exact h34 | 4, 3 => exact h34.symm
  | 3, 5 => exact h35 | 5, 3 => exact h35.symm
  | 4, 5 => exact h45 | 5, 4 => exact h45.symm

private theorem pairwise_disjoint_7 {α : Type*} [DecidableEq α]
    {s0 s1 s2 s3 s4 s5 s6 : Finset α}
    (h01 : Disjoint s0 s1) (h02 : Disjoint s0 s2) (h03 : Disjoint s0 s3)
    (h04 : Disjoint s0 s4) (h05 : Disjoint s0 s5) (h06 : Disjoint s0 s6)
    (h12 : Disjoint s1 s2) (h13 : Disjoint s1 s3) (h14 : Disjoint s1 s4)
    (h15 : Disjoint s1 s5) (h16 : Disjoint s1 s6)
    (h23 : Disjoint s2 s3) (h24 : Disjoint s2 s4) (h25 : Disjoint s2 s5) (h26 : Disjoint s2 s6)
    (h34 : Disjoint s3 s4) (h35 : Disjoint s3 s5) (h36 : Disjoint s3 s6)
    (h45 : Disjoint s4 s5) (h46 : Disjoint s4 s6) (h56 : Disjoint s5 s6) :
    Pairwise fun i j : Fin 7 =>
      Disjoint (![s0, s1, s2, s3, s4, s5, s6] i) (![s0, s1, s2, s3, s4, s5, s6] j) := by
  intro i j hij
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => exact (hij rfl).elim
  | 0, 1 => exact h01 | 1, 0 => exact h01.symm
  | 0, 2 => exact h02 | 2, 0 => exact h02.symm
  | 0, 3 => exact h03 | 3, 0 => exact h03.symm
  | 0, 4 => exact h04 | 4, 0 => exact h04.symm
  | 0, 5 => exact h05 | 5, 0 => exact h05.symm
  | 0, 6 => exact h06 | 6, 0 => exact h06.symm
  | 1, 2 => exact h12 | 2, 1 => exact h12.symm
  | 1, 3 => exact h13 | 3, 1 => exact h13.symm
  | 1, 4 => exact h14 | 4, 1 => exact h14.symm
  | 1, 5 => exact h15 | 5, 1 => exact h15.symm
  | 1, 6 => exact h16 | 6, 1 => exact h16.symm
  | 2, 3 => exact h23 | 3, 2 => exact h23.symm
  | 2, 4 => exact h24 | 4, 2 => exact h24.symm
  | 2, 5 => exact h25 | 5, 2 => exact h25.symm
  | 2, 6 => exact h26 | 6, 2 => exact h26.symm
  | 3, 4 => exact h34 | 4, 3 => exact h34.symm
  | 3, 5 => exact h35 | 5, 3 => exact h35.symm
  | 3, 6 => exact h36 | 6, 3 => exact h36.symm
  | 4, 5 => exact h45 | 5, 4 => exact h45.symm
  | 4, 6 => exact h46 | 6, 4 => exact h46.symm
  | 5, 6 => exact h56 | 6, 5 => exact h56.symm

private def pairSlots (p q : Fin 9) (L R B : Finset (Fin 9)) : Fin 5 → Finset (Fin 9) :=
  ![{p}, {q}, L, R, B]

private def validPairSlots (p q : Fin 9) (L R B : Finset (Fin 9)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (pairSlots p q L R B i) (pairSlots p q L R B j)) ∧
  (∀ i ∈ L, hole p i = true) ∧ (∀ i ∈ R, hole q i = true) ∧
  (∀ i ∈ B, hole p i = true ∧ hole q i = true)

/-- Place two vertices outside an independent seven-set using disjoint slots for private and common
neighbors. -/
private theorem fits_pair (C : SimpleGraph (Fin 17)) {A : Finset (Fin 17)} (hA : A.card = 7)
    (hInd : C.IsIndepSet (A : Set (Fin 17))) {x y : Fin 17}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (X Y : Finset (Fin 17)) (hX : X ⊆ A) (hY : Y ⊆ A)
    (hNX : ∀ z ∈ A, C.Adj x z → z ∈ X) (hNY : ∀ z ∈ A, C.Adj y z → z ∈ Y)
    (p q : Fin 9) (L R B : Finset (Fin 9)) (hslots : validPairSlots p q L R B)
    (hleft : (X \ Y).card ≤ L.card) (hright : (Y \ X).card ≤ R.card)
    (hboth : (X ∩ Y).card ≤ B.card) (hcenters : C.Adj x y → hole p q = true) : Fits C := by
  let S := insert x (insert y A)
  let classes : Fin 5 → Finset (Fin 17) := ![{x}, {y}, X \ Y, Y \ X, X ∩ Y]
  have hS : S.card = 9 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy, hA]
    simp [hxy, hx]
  have hdis : Pairwise (fun i j => Disjoint (classes i) (classes j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [classes, Finset.disjoint_left] <;> grind
  have hcap (i : Fin 5) : (classes i).card ≤ (pairSlots p q L R B i).card := by
    fin_cases i <;> simp [classes, pairSlots, hleft, hright, hboth]
  obtain ⟨label, hl⟩ := label_classes hS classes (pairSlots p q L R B) hdis hslots.1 hcap
  have hlx (v : S) (hv : v.val = x) : label v = p := by
    simpa [classes, pairSlots] using hl 0 v (by simp [classes, hv])
  have hly (v : S) (hv : v.val = y) : label v = q := by
    simpa [classes, pairSlots] using hl 1 v (by simp [classes, hv])
  have hlX (v : S) (hv : v.val ∈ X) : hole p (label v) = true := by
    by_cases h : v.val ∈ Y
    · exact (hslots.2.2.2 _ (hl 4 v (by simp [classes, hv, h]))).1
    · exact hslots.2.1 _ (hl 2 v (by simp [classes, hv, h]))
  have hlY (v : S) (hv : v.val ∈ Y) : hole q (label v) = true := by
    by_cases h : v.val ∈ X
    · exact (hslots.2.2.2 _ (hl 4 v (by simp [classes, hv, h]))).2
    · exact hslots.2.2.1 _ (hl 3 v (by simp [classes, hv, h]))
  apply fits_of_labels C label
  intro a b hab
  have ha : a.val = x ∨ a.val = y ∨ a.val ∈ A := by simpa only [S, Finset.mem_insert] using a.property
  have hb : b.val = x ∨ b.val = y ∨ b.val ∈ A := by simpa only [S, Finset.mem_insert] using b.property
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · rw [ha, hb] at hab
    exact (C.loopless.irrefl x hab).elim
  · rw [hlx a ha, hly b hb]
    exact hcenters (ha ▸ hb ▸ hab)
  · rw [hlx a ha]
    exact hlX b (hNX _ hb (ha ▸ hab))
  · rw [hly a ha, hlx b hb, hole_comm]
    exact hcenters (hb ▸ ha ▸ hab.symm)
  · rw [ha, hb] at hab
    exact (C.loopless.irrefl y hab).elim
  · rw [hly a ha]
    exact hlY b (hNY _ hb (ha ▸ hab))
  · rw [hlx b hb, hole_comm]
    exact hlX a (hNX _ ha (hb ▸ hab.symm))
  · rw [hly b hb, hole_comm]
    exact hlY a (hNY _ ha (hb ▸ hab.symm))
  · exact (hInd ha hb hab.ne hab).elim

private noncomputable def contacts (C : SimpleGraph (Fin 17)) (A : Finset (Fin 17))
    (x : Fin 17) : Finset (Fin 17) := A.filter (C.Adj x)

private theorem mem_contacts {C : SimpleGraph (Fin 17)} {A : Finset (Fin 17)} {x z : Fin 17} :
    z ∈ contacts C A x ↔ z ∈ A ∧ C.Adj x z := Finset.mem_filter

private theorem contacts_subset (C : SimpleGraph (Fin 17)) (A : Finset (Fin 17)) (x : Fin 17) :
    contacts C A x ⊆ A := Finset.filter_subset _ _

private theorem disjoint_contacts {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    (A : Finset (Fin 17)) {x y : Fin 17} (h : C.Adj x y) :
    Disjoint (contacts C A x) (contacts C A y) := by
  refine Finset.disjoint_left.mpr fun z hx hy => ?_
  exact C.isIndepSet_neighborSet_of_triangleFree ht z
    (mem_contacts.mp hx).2.symm (mem_contacts.mp hy).2.symm h.ne h

private theorem fits_of_union_le_3 {C : SimpleGraph (Fin 17)} {A : Finset (Fin 17)}
    (hA : A.card = 7) (hInd : C.IsIndepSet (A : Set (Fin 17))) {x y : Fin 17}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) (hn : ¬ C.Adj x y)
    (hu : (contacts C A x ∪ contacts C A y).card ≤ 3) : Fits C := by
  let U := contacts C A x ∪ contacts C A y
  have hU : U ⊆ A := Finset.union_subset (contacts_subset C A x) (contacts_subset C A y)
  exact fits_pair C hA hInd hx hy hxy U U hU hU
    (fun z hz h => Finset.mem_union_left _ (mem_contacts.mpr ⟨hz, h⟩))
    (fun z hz h => Finset.mem_union_right _ (mem_contacts.mpr ⟨hz, h⟩))
    0 3 ∅ ∅ {1, 2, 4} (by unfold validPairSlots; decide)
    (by simp) (by simp) (by simpa using hu) (fun h => (hn h).elim)

private theorem fits_of_disjoint_2_2 {C : SimpleGraph (Fin 17)} {A : Finset (Fin 17)}
    (hA : A.card = 7) (hInd : C.IsIndepSet (A : Set (Fin 17))) {x y : Fin 17}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (hdis : Disjoint (contacts C A x) (contacts C A y))
    (hl : (contacts C A x).card ≤ 2) (hr : (contacts C A y).card ≤ 2) : Fits C := by
  refine fits_pair C hA hInd hx hy hxy (contacts C A x) (contacts C A y) (contacts_subset C A x) (contacts_subset C A y)
    (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
    0 2 {1, 4} {3, 5} ∅ (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun _ => by decide)
  · exact (Finset.card_le_card Finset.sdiff_subset).trans hl
  · exact (Finset.card_le_card Finset.sdiff_subset).trans hr
  · simp [Finset.disjoint_iff_inter_eq_empty.mp hdis]

private theorem fits_of_disjoint_1_3 {C : SimpleGraph (Fin 17)} {A : Finset (Fin 17)}
    (hA : A.card = 7) (hInd : C.IsIndepSet (A : Set (Fin 17))) {x y : Fin 17}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (hdis : Disjoint (contacts C A x) (contacts C A y))
    (hl : (contacts C A x).card ≤ 1) (hr : (contacts C A y).card ≤ 3) : Fits C := by
  refine fits_pair C hA hInd hx hy hxy (contacts C A x) (contacts C A y) (contacts_subset C A x) (contacts_subset C A y)
    (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
    5 2 {6} {0, 1, 3} ∅ (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun _ => by decide)
  · exact (Finset.card_le_card Finset.sdiff_subset).trans hl
  · exact (Finset.card_le_card Finset.sdiff_subset).trans hr
  · simp [Finset.disjoint_iff_inter_eq_empty.mp hdis]

private theorem fits_of_subset_2_4 {C : SimpleGraph (Fin 17)} {A : Finset (Fin 17)}
    (hA : A.card = 7) (hInd : C.IsIndepSet (A : Set (Fin 17))) {x y : Fin 17}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) (hn : ¬ C.Adj x y)
    (hsub : contacts C A x ⊆ contacts C A y)
    (hl : (contacts C A x).card ≤ 2) (hr : (contacts C A y).card ≤ 4) : Fits C := by
  have hinter : contacts C A x ∩ contacts C A y = contacts C A x := Finset.inter_eq_left.mpr hsub
  have hsdiff : contacts C A x \ contacts C A y = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  have hysum := Finset.card_sdiff_add_card_inter (contacts C A y) (contacts C A x)
  rw [Finset.inter_comm, hinter] at hysum
  by_cases hx0 : (contacts C A x).card = 0
  · refine fits_pair C hA hInd hx hy hxy (contacts C A x) (contacts C A y) (contacts_subset C A x) (contacts_subset C A y)
      (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
      7 2 ∅ {0, 1, 3, 5} ∅ (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun h => (hn h).elim)
    · simp [hsdiff]
    · change (contacts C A y \ contacts C A x).card ≤ 4
      omega
    · rw [hinter]; change (contacts C A x).card ≤ 0; omega
  · by_cases hx2 : (contacts C A x).card = 2
    · refine fits_pair C hA hInd hx hy hxy (contacts C A x) (contacts C A y) (contacts_subset C A x) (contacts_subset C A y)
        (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
        4 2 ∅ {1, 5} {0, 3} (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun h => (hn h).elim)
      · simp [hsdiff]
      · change (contacts C A y \ contacts C A x).card ≤ 2
        omega
      · rw [hinter]; exact hl
    · refine fits_pair C hA hInd hx hy hxy (contacts C A x) (contacts C A y) (contacts_subset C A x) (contacts_subset C A y)
        (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
        4 2 ∅ {1, 3, 5} {0} (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun h => (hn h).elim)
      · simp [hsdiff]
      · change (contacts C A y \ contacts C A x).card ≤ 3
        omega
      · rw [hinter]; change (contacts C A x).card ≤ 1; omega

private theorem fits_of_inter_2_3 {C : SimpleGraph (Fin 17)} {A : Finset (Fin 17)}
    (ht : C.CliqueFree 3) (hA : A.card = 7) (hInd : C.IsIndepSet (A : Set (Fin 17)))
    {x y : Fin 17} (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (hl : (contacts C A x).card ≤ 2) (hr : (contacts C A y).card ≤ 3)
    (hpos : 0 < (contacts C A x ∩ contacts C A y).card) : Fits C := by
  have hn : ¬ C.Adj x y := by
    intro h
    have he := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_contacts ht A h)
    simp [he] at hpos
  have hxsum := Finset.card_sdiff_add_card_inter (contacts C A x) (contacts C A y)
  have hysum := Finset.card_sdiff_add_card_inter (contacts C A y) (contacts C A x)
  rw [Finset.inter_comm] at hysum
  by_cases h2 : 2 ≤ (contacts C A x ∩ contacts C A y).card
  · have hsub : contacts C A x ⊆ contacts C A y := by
      have heq : contacts C A x ∩ contacts C A y = contacts C A x :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      exact Finset.inter_eq_left.mp heq
    exact fits_of_subset_2_4 hA hInd hx hy hxy hn hsub hl (by omega)
  · refine fits_pair C hA hInd hx hy hxy (contacts C A x) (contacts C A y) (contacts_subset C A x) (contacts_subset C A y)
      (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
      0 2 {4} {3, 5} {1} (by unfold validPairSlots; decide) ?_ ?_ ?_ (fun h => (hn h).elim)
    · change (contacts C A x \ contacts C A y).card ≤ 1
      omega
    · change (contacts C A y \ contacts C A x).card ≤ 2
      omega
    · change (contacts C A x ∩ contacts C A y).card ≤ 1
      omega

/-- Every vertex outside any independent seven-set has at least three contacts inside it. -/
private theorem contacts_ge_three {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    (height : ∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17)))
    (hfail : ¬ Fits C) {A : Finset (Fin 17)} (hA : A.card = 7)
    (hind : C.IsIndepSet (A : Set (Fin 17))) :
    ∀ x ∉ A, 3 ≤ (contacts C A x).card := by
  have hU : (Aᶜ : Finset (Fin 17)).card = 10 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  have edge (S : Finset (Fin 17)) (hS : 8 ≤ S.card) : ∃ x ∈ S, ∃ y ∈ S, C.Adj x y := by
    obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq hS
    by_contra! h
    exact height I hI fun x hx y hy _ => h x (hIS hx) y (hIS hy)
  have pos (x : Fin 17) (hx : x ∉ A) : 0 < (contacts C A x).card := by
    by_contra! h
    have hEmpty : contacts C A x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hNot (z : Fin 17) (hz : z ∈ A) (hxz : C.Adj x z) : False := by
      have hm : z ∈ contacts C A x := mem_contacts.mpr ⟨hz, hxz⟩
      simp [hEmpty] at hm
    apply height (insert x A) (by rw [Finset.card_insert_of_notMem hx, hA])
    intro y hy z hz hne hadj
    change y ∈ insert x A at hy
    change z ∈ insert x A at hz
    rw [Finset.mem_insert] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact hne rfl
    · exact hNot z hz hadj
    · exact hNot y hy hadj.symm
    · exact hind hy hz hne hadj
  have ge_two (x : Fin 17) (hx : x ∉ A) : 2 ≤ (contacts C A x).card := by
    by_contra! hx1
    have hxcard : (contacts C A x).card = 1 := by have := pos x hx; omega
    have large (y : Fin 17) (hy : y ∉ A) (hxy : x ≠ y) : 4 ≤ (contacts C A y).card := by
      by_contra! hy3
      by_cases hdis : Disjoint (contacts C A x) (contacts C A y)
      · exact hfail (fits_of_disjoint_1_3 hA hind hx hy hxy hdis (by omega) (by omega))
      · have hpos : 0 < (contacts C A x ∩ contacts C A y).card := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero] at hdis
          omega
        exact hfail (fits_of_inter_2_3 ht hA hind hx hy hxy (by omega) (by omega) hpos)
    have hcard : 8 ≤ ((Aᶜ : Finset (Fin 17)).erase x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hx), hU]
      decide
    obtain ⟨y, hy, z, hz, hyz⟩ := edge ((Aᶜ : Finset (Fin 17)).erase x) hcard
    have hxy := (Finset.ne_of_mem_erase hy).symm
    have hxz := (Finset.ne_of_mem_erase hz).symm
    have hy4 := large y (Finset.mem_compl.mp (Finset.mem_of_mem_erase hy)) hxy
    have hz4 := large z (Finset.mem_compl.mp (Finset.mem_of_mem_erase hz)) hxz
    have hsum := Finset.card_union_of_disjoint (disjoint_contacts ht A hyz)
    have hle := Finset.card_le_card (Finset.union_subset (contacts_subset C A y) (contacts_subset C A z))
    omega
  intro x hx
  by_contra! hx2
  have hxcard : (contacts C A x).card = 2 := by have := ge_two x hx; omega
  have ge3 (y : Fin 17) (hy : y ∉ A) (hxy : x ≠ y) : 3 ≤ (contacts C A y).card := by
    by_contra! hy2
    by_cases hdis : Disjoint (contacts C A x) (contacts C A y)
    · exact hfail (fits_of_disjoint_2_2 hA hind hx hy hxy hdis (by omega) (by omega))
    · have hpos : 0 < (contacts C A x ∩ contacts C A y).card := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero] at hdis
        omega
      exact hfail (fits_of_inter_2_3 ht hA hind hx hy hxy (by omega) (by omega) hpos)
  have hcard : 8 ≤ ((Aᶜ : Finset (Fin 17)).erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hx), hU]
    decide
  obtain ⟨y, hy, z, hz, hyz⟩ := edge ((Aᶜ : Finset (Fin 17)).erase x) hcard
  have hxy := (Finset.ne_of_mem_erase hy).symm
  have hxz := (Finset.ne_of_mem_erase hz).symm
  have hyA := Finset.mem_compl.mp (Finset.mem_of_mem_erase hy)
  have hzA := Finset.mem_compl.mp (Finset.mem_of_mem_erase hz)
  have hy3 := ge3 y hyA hxy
  have hz3 := ge3 z hzA hxz
  have hdis_yz := disjoint_contacts ht A hyz
  have hsum_yz := Finset.card_union_of_disjoint hdis_yz
  have hle_yz := Finset.card_le_card (Finset.union_subset (contacts_subset C A y) (contacts_subset C A z))
  have disj_of_three {w : Fin 17} (hwA : w ∉ A) (hxw : x ≠ w) (hw3 : (contacts C A w).card = 3) :
      Disjoint (contacts C A x) (contacts C A w) := by
    by_contra hnd
    have hpos : 0 < (contacts C A x ∩ contacts C A w).card := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero] at hnd
      omega
    exact hfail (fits_of_inter_2_3 ht hA hind hx hwA hxw (by omega) (by omega) hpos)
  by_cases hy3e : (contacts C A y).card = 3
  · have hdis_xy := disj_of_three hyA hxy hy3e
    by_cases hz3e : (contacts C A z).card = 3
    · have hdis_xz := disj_of_three hzA hxz hz3e
      have hdis_x_yz : Disjoint (contacts C A x) (contacts C A y ∪ contacts C A z) :=
        Finset.disjoint_union_right.mpr ⟨hdis_xy, hdis_xz⟩
      have hsum3 := Finset.card_union_of_disjoint hdis_x_yz
      have hle3 := Finset.card_le_card (Finset.union_subset (contacts_subset C A x)
        (Finset.union_subset (contacts_subset C A y) (contacts_subset C A z)))
      omega
    · have hz4 : (contacts C A z).card = 4 := by omega
      have hu : contacts C A y ∪ contacts C A z = A :=
        Finset.eq_of_subset_of_card_le (Finset.union_subset (contacts_subset C A y) (contacts_subset C A z))
          (by omega)
      have hsub_xz : contacts C A x ⊆ contacts C A z := by
        intro a ha
        have haA : a ∈ contacts C A y ∪ contacts C A z := hu.symm ▸ contacts_subset C A x ha
        rcases Finset.mem_union.mp haA with hay | haz
        · exact (Finset.disjoint_left.mp hdis_xy ha hay).elim
        · exact haz
      have hnxz : ¬ C.Adj x z := by
        intro h
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (contacts C A x).card)
        exact Finset.disjoint_left.mp (disjoint_contacts ht A h) ha (hsub_xz ha)
      exact hfail (fits_of_subset_2_4 hA hind hx hzA hxz hnxz hsub_xz (by omega) (by omega))
  · have hy4 : (contacts C A y).card = 4 := by omega
    have hz3e : (contacts C A z).card = 3 := by omega
    have hdis_xz := disj_of_three hzA hxz hz3e
    have hu : contacts C A y ∪ contacts C A z = A :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset (contacts_subset C A y) (contacts_subset C A z))
        (by omega)
    have hsub_xy : contacts C A x ⊆ contacts C A y := by
      intro a ha
      have haA : a ∈ contacts C A y ∪ contacts C A z := hu.symm ▸ contacts_subset C A x ha
      rcases Finset.mem_union.mp haA with hay | haz
      · exact hay
      · exact (Finset.disjoint_left.mp hdis_xz ha haz).elim
    have hnxy : ¬ C.Adj x y := by
      intro h
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (contacts C A x).card)
      exact Finset.disjoint_left.mp (disjoint_contacts ht A h) ha (hsub_xy ha)
    exact hfail (fits_of_subset_2_4 hA hind hx hyA hxy hnxy hsub_xy (by omega) (by omega))

/-- Three-plus-six placement forbidding a (2, 1) contact split relative to any vertex of degree at
least two in the complement. -/
private theorem no_2_1_of_deg_ge_two {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    (hfail : ¬ Fits C) {A : Finset (Fin 17)} (hA : A.card = 7)
    (hind : C.IsIndepSet (A : Set (Fin 17)))
    (hge3 : ∀ v ∉ A, 3 ≤ (contacts C A v).card)
    {x u v w : Fin 17} (_hx : x ∉ A) (hu : u ∉ A) (hv : v ∉ A) (hw : w ∉ A)
    (huv : u ≠ v) (hxu : C.Adj x u) (hxv : C.Adj x v)
    (hx3 : (contacts C A x).card = 3)
    (hw1 : (contacts C A w ∩ contacts C A x).card = 1)
    (hw2 : (contacts C A w \ contacts C A x).card = 2) : False := by
  let X := contacts C A x
  let B := A \ X
  have hBcard : B.card = 4 := by
    rw [Finset.card_sdiff_of_subset (contacts_subset C A x), hA, hx3]
  have hNuB : contacts C A u ⊆ B := fun a ha => Finset.mem_sdiff.mpr
    ⟨contacts_subset C A u ha, fun hax => Finset.disjoint_left.mp (disjoint_contacts ht A hxu) hax ha⟩
  have hNvB : contacts C A v ⊆ B := fun a ha => Finset.mem_sdiff.mpr
    ⟨contacts_subset C A v ha, fun hax => Finset.disjoint_left.mp (disjoint_contacts ht A hxv) hax ha⟩
  have hNwB_eq : contacts C A w ∩ B = contacts C A w \ X := by
    ext a
    simp only [B, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨haw, _, hax⟩ => ⟨haw, hax⟩, fun ⟨haw, hax⟩ => ⟨haw, contacts_subset C A w haw, hax⟩⟩
  have hNwB_card : (contacts C A w ∩ B).card = 2 := by rw [hNwB_eq]; exact hw2
  have hnuv : ¬ C.Adj u v := C.isIndepSet_neighborSet_of_triangleFree ht x hxu hxv huv
  have hnwu : ¬ C.Adj w u := by
    intro h
    have hdis : Disjoint (contacts C A w ∩ B) (contacts C A u) :=
      (disjoint_contacts ht A h).mono_left Finset.inter_subset_left
    have hle := Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right (s₁ := contacts C A w)) hNuB)
    rw [Finset.card_union_of_disjoint hdis] at hle
    have := hge3 u hu
    omega
  have hnwv : ¬ C.Adj w v := by
    intro h
    have hdis : Disjoint (contacts C A w ∩ B) (contacts C A v) :=
      (disjoint_contacts ht A h).mono_left Finset.inter_subset_left
    have hle := Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right (s₁ := contacts C A w)) hNvB)
    rw [Finset.card_union_of_disjoint hdis] at hle
    have := hge3 v hv
    omega
  have hwu : w ≠ u := by
    intro hEq
    have he := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_contacts ht A hxu)
    rw [Finset.inter_comm] at he
    rw [hEq, he] at hw1
    simp at hw1
  have hwv : w ≠ v := by
    intro hEq
    have he := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_contacts ht A hxv)
    rw [Finset.inter_comm] at he
    rw [hEq, he] at hw1
    simp at hw1
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (contacts C A w ∩ B).card)
  have hbB : b ∈ B := (Finset.mem_inter.mp hb).2
  have hbA : b ∈ A := (Finset.mem_sdiff.mp hbB).1
  let A' := A.erase b
  let B' := B.erase b
  let S := insert u (insert v (insert w A'))
  have hA'card : A'.card = 6 := by rw [Finset.card_erase_of_mem hbA, hA]
  have hB'card : B'.card = 3 := by rw [Finset.card_erase_of_mem hbB, hBcard]
  have hS : S.card = 9 := by
    have hu' : u ∉ A' := fun h => hu (Finset.mem_of_mem_erase h)
    have hv' : v ∉ A' := fun h => hv (Finset.mem_of_mem_erase h)
    have hw' : w ∉ A' := fun h => hw (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hw', hA'card]
    · simp [hwv.symm, hv']
    · simp [huv, hwu.symm, hu']
  let C3 := contacts C A w ∩ B'
  let C4 := B' \ contacts C A w
  let C5 := contacts C A w ∩ X
  have hC3card : C3.card = 1 := by
    have hEq : C3 = (contacts C A w ∩ B).erase b := by
      ext a; simp [C3, B', Finset.mem_inter, Finset.mem_erase, and_left_comm]
    rw [hEq, Finset.card_erase_of_mem hb, hNwB_card]
  have hC4card : C4.card = 2 := by
    have hsum := Finset.card_sdiff_add_card_inter B' (contacts C A w)
    rw [Finset.inter_comm] at hsum
    change C4.card + C3.card = B'.card at hsum
    omega
  have hC3A : C3 ⊆ A := Finset.inter_subset_right.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
  have hC4A : C4 ⊆ A := Finset.sdiff_subset.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
  have hC5A : C5 ⊆ A := Finset.inter_subset_right.trans (contacts_subset C A x)
  have hB'X : Disjoint B' X := Finset.disjoint_left.mpr fun a ha1 ha2 =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha1)).2 ha2
  let classes : Fin 6 → Finset (Fin 17) := ![{u}, {v}, {w}, C3, C4, C5]
  let slots : Fin 6 → Finset (Fin 9) := ![{0}, {3}, {5}, {2}, {1, 4}, {6}]
  have hdis : Pairwise (fun i j => Disjoint (classes i) (classes j)) := by
    apply pairwise_disjoint_6
    · exact Finset.disjoint_singleton.mpr huv
    · exact Finset.disjoint_singleton.mpr hwu.symm
    · exact Finset.disjoint_singleton_left.mpr fun h => hu (hC3A h)
    · exact Finset.disjoint_singleton_left.mpr fun h => hu (hC4A h)
    · exact Finset.disjoint_singleton_left.mpr fun h => hu (hC5A h)
    · exact Finset.disjoint_singleton.mpr hwv.symm
    · exact Finset.disjoint_singleton_left.mpr fun h => hv (hC3A h)
    · exact Finset.disjoint_singleton_left.mpr fun h => hv (hC4A h)
    · exact Finset.disjoint_singleton_left.mpr fun h => hv (hC5A h)
    · exact Finset.disjoint_singleton_left.mpr fun h => hw (hC3A h)
    · exact Finset.disjoint_singleton_left.mpr fun h => hw (hC4A h)
    · exact Finset.disjoint_singleton_left.mpr fun h => hw (hC5A h)
    · exact Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    · exact hB'X.mono Finset.inter_subset_right Finset.inter_subset_right
    · exact hB'X.mono Finset.sdiff_subset Finset.inter_subset_right
  have hsdis : Pairwise (fun i j => Disjoint (slots i) (slots j)) := by
    intro i j hij; revert i j hij; decide
  have hcap (i : Fin 6) : (classes i).card ≤ (slots i).card := by
    match i with
    | 0 => simp [classes, slots]
    | 1 => simp [classes, slots]
    | 2 => simp [classes, slots]
    | 3 => simp [classes, slots, hC3card]
    | 4 => simp [classes, slots, hC4card]
    | 5 => simp [classes, slots, C5, X, hw1]
  obtain ⟨label, hl⟩ := label_classes hS classes slots hdis hsdis hcap
  have hlu (p : S) (hp : p.val = u) : label p = 0 := by simpa [classes, slots] using hl 0 p (by simp [classes, hp])
  have hlv (p : S) (hp : p.val = v) : label p = 3 := by simpa [classes, slots] using hl 1 p (by simp [classes, hp])
  have hlw (p : S) (hp : p.val = w) : label p = 5 := by simpa [classes, slots] using hl 2 p (by simp [classes, hp])
  have hlB' (p : S) (hp : p.val ∈ B') : label p ∈ ({1, 2, 4} : Finset (Fin 9)) := by
    by_cases h : p.val ∈ contacts C A w
    · have hmem : label p ∈ ({2} : Finset (Fin 9)) := hl 3 p (Finset.mem_inter.mpr ⟨h, hp⟩)
      rw [Finset.mem_singleton] at hmem
      rw [hmem]; decide
    · have hmem : label p ∈ ({1, 4} : Finset (Fin 9)) := hl 4 p (Finset.mem_sdiff.mpr ⟨hp, h⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h1 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inr h4)
  have hlNwA' (p : S) (hp : p.val ∈ A') (hadj : C.Adj w p.val) : label p ∈ ({2, 6} : Finset (Fin 9)) := by
    have hmem : p.val ∈ contacts C A w := mem_contacts.mpr ⟨Finset.mem_of_mem_erase hp, hadj⟩
    by_cases hX : p.val ∈ X
    · have hm : label p ∈ ({6} : Finset (Fin 9)) := hl 5 p (Finset.mem_inter.mpr ⟨hmem, hX⟩)
      rw [Finset.mem_singleton] at hm
      rw [hm]; decide
    · have hB'm : p.val ∈ B' := Finset.mem_erase.mpr
        ⟨Finset.ne_of_mem_erase hp, Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hp, hX⟩⟩
      have hm : label p ∈ ({2} : Finset (Fin 9)) := hl 3 p (Finset.mem_inter.mpr ⟨hmem, hB'm⟩)
      rw [Finset.mem_singleton] at hm
      rw [hm]; decide
  have h0B : ∀ j ∈ ({1, 2, 4} : Finset (Fin 9)), hole 0 j = true := by decide
  have h3B : ∀ j ∈ ({1, 2, 4} : Finset (Fin 9)), hole 3 j = true := by decide
  have h5W : ∀ j ∈ ({2, 6} : Finset (Fin 9)), hole 5 j = true := by decide
  apply hfail
  apply fits_of_labels C label
  intro p q hpq
  have hp : p.val = u ∨ p.val = v ∨ p.val = w ∨ p.val ∈ A' := by simpa only [S, Finset.mem_insert] using p.property
  have hq : q.val = u ∨ q.val = v ∨ q.val = w ∨ q.val ∈ A' := by simpa only [S, Finset.mem_insert] using q.property
  rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq
  · rw [hp, hq] at hpq; exact (C.loopless.irrefl u hpq).elim
  · rw [hp, hq] at hpq; exact (hnuv hpq).elim
  · rw [hp, hq] at hpq; exact (hnwu hpq.symm).elim
  · rw [hlu p hp]
    have hqB : q.val ∈ B' := Finset.mem_erase.mpr
      ⟨Finset.ne_of_mem_erase hq, hNuB (mem_contacts.mpr ⟨Finset.mem_of_mem_erase hq, hp ▸ hpq⟩)⟩
    exact h0B _ (hlB' q hqB)
  · rw [hp, hq] at hpq; exact (hnuv hpq.symm).elim
  · rw [hp, hq] at hpq; exact (C.loopless.irrefl v hpq).elim
  · rw [hp, hq] at hpq; exact (hnwv hpq.symm).elim
  · rw [hlv p hp]
    have hqB : q.val ∈ B' := Finset.mem_erase.mpr
      ⟨Finset.ne_of_mem_erase hq, hNvB (mem_contacts.mpr ⟨Finset.mem_of_mem_erase hq, hp ▸ hpq⟩)⟩
    exact h3B _ (hlB' q hqB)
  · rw [hp, hq] at hpq; exact (hnwu hpq).elim
  · rw [hp, hq] at hpq; exact (hnwv hpq).elim
  · rw [hp, hq] at hpq; exact (C.loopless.irrefl w hpq).elim
  · rw [hlw p hp]
    exact h5W _ (hlNwA' q hq (hp ▸ hpq))
  · rw [hlu q hq, hole_comm]
    have hpB : p.val ∈ B' := Finset.mem_erase.mpr
      ⟨Finset.ne_of_mem_erase hp, hNuB (mem_contacts.mpr ⟨Finset.mem_of_mem_erase hp, hq ▸ hpq.symm⟩)⟩
    exact h0B _ (hlB' p hpB)
  · rw [hlv q hq, hole_comm]
    have hpB : p.val ∈ B' := Finset.mem_erase.mpr
      ⟨Finset.ne_of_mem_erase hp, hNvB (mem_contacts.mpr ⟨Finset.mem_of_mem_erase hp, hq ▸ hpq.symm⟩)⟩
    exact h3B _ (hlB' p hpB)
  · rw [hlw q hq, hole_comm]
    exact h5W _ (hlNwA' p hp (hq ▸ hpq.symm))
  · exact (hind (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase hq) hpq.ne hpq).elim

/-- Partition an even vertex set of maximum degree at most one into pairs containing every edge. -/
private theorem pair_matching (C : SimpleGraph (Fin 17)) (n : ℕ) (U : Finset (Fin 17))
    (hU : U.card = 2 * n)
    (hdeg : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z) :
    ∃ f : Fin n × Bool ↪ Fin 17, (∀ a, f a ∈ U) ∧
      ∀ a b, C.Adj (f a) (f b) → a.1 = b.1 := by
  induction n generalizing U with
  | zero =>
    exact ⟨⟨fun a => a.1.elim0, fun {a} => a.1.elim0⟩, fun a => a.1.elim0, fun a => a.1.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx, y, hy, hxy, hisol⟩ : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
        ∀ z ∈ (U.erase x).erase y, ¬ C.Adj x z ∧ ¬ C.Adj y z := by
      by_cases h : ∃ x ∈ U, ∃ y ∈ U, C.Adj x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := h
        refine ⟨x, hx, y, hy, hxy.ne, fun z hz => ?_⟩
        have hzU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact ⟨fun h => (Finset.ne_of_mem_erase hz) (hdeg x hx y hy z hzU hxy h).symm,
          fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
            (hdeg y hy x hx z hzU hxy.symm h).symm⟩
      · push Not at h
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        have hxcard := Finset.card_erase_add_one hx
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase x).card)
        refine ⟨x, hx, y, Finset.mem_of_mem_erase hy, (Finset.ne_of_mem_erase hy).symm, ?_⟩
        intro z hz
        have hzU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact ⟨h x hx z hzU, h y (Finset.mem_of_mem_erase hy) z hzU⟩
    let V := (U.erase x).erase y
    have hVU : V ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hxV : x ∉ V := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
    have hyV : y ∉ V := Finset.notMem_erase _ _
    have hV : V.card = 2 * n := by
      have hxcard := Finset.card_erase_add_one hx
      have hycard := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
      change ((U.erase x).erase y).card = 2 * n
      omega
    obtain ⟨f, hf, he⟩ := ih V hV fun a ha b hb c hc => hdeg a (hVU ha) b (hVU hb) c (hVU hc)
    let put (a : Fin (n + 1) × Bool) : Fin 17 :=
      Fin.cases (if a.2 then y else x) (fun i => f (i, a.2)) a.1
    have hinj : Function.Injective put := by
      rintro ⟨i, b⟩ ⟨j, c⟩ hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [put, Fin.cases_zero,
        Fin.cases_succ] at hij ⊢
      · cases b <;> cases c <;> simp_all
      · cases b <;> simp at hij
        · exact (hxV (hij.symm ▸ hf _)).elim
        · exact (hyV (hij.symm ▸ hf _)).elim
      · cases c <;> simp at hij
        · exact (hxV (hij ▸ hf _)).elim
        · exact (hyV (hij ▸ hf _)).elim
      · exact congrArg (fun a : Fin n × Bool => (a.1.succ, a.2)) (f.injective hij)
    refine ⟨⟨put, hinj⟩, ?_, ?_⟩
    · rintro ⟨i, b⟩
      change put (i, b) ∈ U
      cases i using Fin.cases <;> simp only [put, Fin.cases_zero, Fin.cases_succ]
      · cases b <;> assumption
      · exact hVU (hf _)
    · rintro ⟨i, b⟩ ⟨j, c⟩
      change C.Adj (put (i, b)) (put (j, c)) → i = j
      intro hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [put, Fin.cases_zero,
        Fin.cases_succ] at hij ⊢
      · cases b
        · exact ((hisol _ (hf _)).1 hij).elim
        · exact ((hisol _ (hf _)).2 hij).elim
      · cases c
        · exact ((hisol _ (hf _)).1 hij.symm).elim
        · exact ((hisol _ (hf _)).2 hij.symm).elim
      · exact congrArg Fin.succ (he _ _ hij)

private def m4IsoLbl : Fin 9 → Option (Fin 4 × Bool) :=
  ![some (1, false), some (2, false), none, some (2, true), some (1, true),
    some (3, false), some (3, true), some (0, false), some (0, true)]

private def m4ExtLbl : Fin 9 → Sum (Fin 4 × Bool) Bool :=
  ![Sum.inl (1, false), Sum.inl (2, false), Sum.inr false, Sum.inl (2, true), Sum.inl (1, true),
    Sum.inl (3, false), Sum.inl (3, true), Sum.inl (0, true), Sum.inr true]

private def m5NonEdgeLbl : Fin 9 → Fin 5 × Bool :=
  ![(2, false), (3, false), (1, false), (3, true), (2, true),
    (4, false), (4, true), (0, false), (0, true)]

private def m5ExtLbl : Fin 9 → Option (Fin 5 × Bool) :=
  ![some (2, false), some (3, false), none, some (3, true), some (2, true),
    some (4, false), some (4, true), some (0, true), some (1, true)]

/-- Embed a nine-set of maximum degree at most one that has an isolated vertex non-adjacent to some
outside vertex a. -/
private theorem fits_of_matching_with_nonadj_iso {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    {W : Finset (Fin 17)} (hW : W.card = 9)
    (hdeg : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, C.Adj x y → C.Adj x z → y = z)
    {v₀ a : Fin 17} (hv₀ : v₀ ∈ W) (ha : a ∉ W)
    (hiso : ∀ w ∈ W, ¬ C.Adj v₀ w) (hnav : ¬ C.Adj a v₀) : Fits C := by
  have hWe : (W.erase v₀).card = 2 * 4 := by rw [Finset.card_erase_of_mem hv₀, hW]
  obtain ⟨g, hgW, hgedge⟩ := pair_matching C 4 (W.erase v₀) hWe
    (fun x hx y hy z hz => hdeg x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      z (Finset.mem_of_mem_erase hz))
  by_cases hnonedge : ∃ k : Fin 4, ¬ C.Adj (g (k, false)) (g (k, true))
  · obtain ⟨k₀, hk₀⟩ := hnonedge
    let perm : Fin 4 ≃ Fin 4 := Equiv.swap 0 k₀
    let eval : Option (Fin 4 × Bool) → Fin 17
      | none => v₀
      | some (k, b) => g (perm k, b)
    have heval_inj : Function.Injective eval := by
      intro x y hxy
      match x, y with
      | none, none => rfl
      | none, some (k, b) =>
        simp only [eval] at hxy
        exact ((Finset.ne_of_mem_erase (hgW (perm k, b))) hxy.symm).elim
      | some (k, b), none =>
        simp only [eval] at hxy
        exact ((Finset.ne_of_mem_erase (hgW (perm k, b))) hxy).elim
      | some (k1, b1), some (k2, b2) =>
        simp only [eval] at hxy
        have ⟨h1, h2⟩ := Prod.mk.inj (g.injective hxy)
        exact congrArg some (Prod.ext (perm.injective h1) h2)
    have hlbl_inj : Function.Injective m4IsoLbl := by decide
    have hbit : ∀ i j : Fin 9,
        (decide (i < j) == true) →
        (match m4IsoLbl i, m4IsoLbl j with
         | some p, some q => !(p.1 == q.1) || (p.1 == 0) || hole i j
         | _, _ => true) = true := by decide
    refine ⟨⟨eval ∘ m4IsoLbl, heval_inj.comp hlbl_inj⟩, ?_⟩
    intro i j hij hfalse hadj
    change C.Adj (eval (m4IsoLbl i)) (eval (m4IsoLbl j)) at hadj
    cases hi : m4IsoLbl i with
    | none =>
      cases hj : m4IsoLbl j with
      | none => rw [hi, hj] at hadj; exact C.loopless.irrefl v₀ hadj
      | some q =>
        rw [hi, hj] at hadj
        exact hiso _ (Finset.mem_of_mem_erase (hgW _)) hadj
    | some p =>
      cases hj : m4IsoLbl j with
      | none =>
        rw [hi, hj] at hadj
        exact hiso _ (Finset.mem_of_mem_erase (hgW _)) hadj.symm
      | some q =>
        rw [hi, hj] at hadj
        have hpq : p.1 = q.1 := perm.injective (hgedge _ _ hadj)
        have hne0 : p.1 ≠ 0 := by
          intro h0
          have hq0 : q.1 = 0 := hpq.symm.trans h0
          rcases p with ⟨p1, pb⟩; rcases q with ⟨q1, qb⟩
          dsimp at h0 hq0; subst h0; subst hq0
          cases pb <;> cases qb
          · exact C.loopless.irrefl _ hadj
          · exact hk₀ (by simpa [perm, eval] using hadj)
          · exact hk₀ (by simpa [perm, eval] using hadj.symm)
          · exact C.loopless.irrefl _ hadj
        have hb := hbit i j (by simp [hij])
        rw [hi, hj] at hb
        have htrue : hole i j = true := by
          simp [hpq] at hb
          exact hb.resolve_left (by rw [← hpq]; exact hne0)
        simp only [hole, min_eq_left hij.le, max_eq_right hij.le, hfalse] at htrue
        cases htrue
  · push Not at hnonedge
    have horient (k : Fin 4) : ∃ b : Bool, ¬ C.Adj a (g (k, b)) := by
      by_cases h : C.Adj a (g (k, false))
      · refine ⟨true, fun h' => ?_⟩
        exact C.isIndepSet_neighborSet_of_triangleFree ht a h h'
          (g.injective.ne (by intro heq; cases heq)) (hnonedge k)
      · exact ⟨false, h⟩
    let sw (k : Fin 4) : Bool := (horient k).choose
    have hna (k : Fin 4) : ¬ C.Adj a (g (k, sw k)) := (horient k).choose_spec
    let eval : Sum (Fin 4 × Bool) Bool → Fin 17
      | Sum.inl (k, b) => g (k, if b then sw k else !(sw k))
      | Sum.inr false => a
      | Sum.inr true => v₀
    have heval_inj : Function.Injective eval := by
      intro x y hxy
      match x, y with
      | Sum.inl (k1, b1), Sum.inl (k2, b2) =>
        simp only [eval] at hxy
        have ⟨hk, hb⟩ := Prod.mk.inj (g.injective hxy)
        subst hk
        cases b1 <;> cases b2 <;> cases sw k1 <;> simp_all
      | Sum.inl (k, b), Sum.inr false =>
        simp only [eval] at hxy
        exact (ha (hxy ▸ Finset.mem_of_mem_erase (hgW _))).elim
      | Sum.inl (k, b), Sum.inr true =>
        simp only [eval] at hxy
        exact ((Finset.ne_of_mem_erase (hgW _)) hxy).elim
      | Sum.inr false, Sum.inl (k, b) =>
        simp only [eval] at hxy
        exact (ha (hxy.symm ▸ Finset.mem_of_mem_erase (hgW _))).elim
      | Sum.inr true, Sum.inl (k, b) =>
        simp only [eval] at hxy
        exact ((Finset.ne_of_mem_erase (hgW _)) hxy.symm).elim
      | Sum.inr false, Sum.inr false => rfl
      | Sum.inr false, Sum.inr true =>
        simp only [eval] at hxy
        exact (ha (hxy ▸ hv₀)).elim
      | Sum.inr true, Sum.inr false =>
        simp only [eval] at hxy
        exact (ha (hxy.symm ▸ hv₀)).elim
      | Sum.inr true, Sum.inr true => rfl
    have hlbl_inj : Function.Injective m4ExtLbl := by decide
    have hbit_pair : ∀ i j : Fin 9,
        (decide (i < j) == true) →
        (match m4ExtLbl i, m4ExtLbl j with
         | Sum.inl p, Sum.inl q => !(p.1 == q.1) || hole i j
         | Sum.inr false, Sum.inl q => q.2 || hole i j
         | Sum.inl p, Sum.inr false => p.2 || hole i j
         | _, _ => true) = true := by decide
    refine ⟨⟨eval ∘ m4ExtLbl, heval_inj.comp hlbl_inj⟩, ?_⟩
    intro i j hij hfalse hadj
    change C.Adj (eval (m4ExtLbl i)) (eval (m4ExtLbl j)) at hadj
    have htrue : hole i j = true := by
      have hb := hbit_pair i j (by simp [hij])
      cases hi : m4ExtLbl i with
      | inl p =>
        cases hj : m4ExtLbl j with
        | inl q =>
          rw [hi, hj] at hadj hb
          rcases p with ⟨p1, pb⟩; rcases q with ⟨q1, qb⟩
          simp only [eval] at hadj
          have hpq : p1 = q1 := hgedge (p1, if pb then sw p1 else !(sw p1))
            (q1, if qb then sw q1 else !(sw q1)) hadj
          simp [hpq] at hb; exact hb
        | inr b =>
          cases b
          · rw [hi, hj] at hadj hb
            have hp : p.2 = false := by
              cases hpb : p.2
              · rfl
              · exfalso
                rcases p with ⟨p1, pb⟩; dsimp at hpb; subst hpb
                simp only [eval, ite_true] at hadj
                exact hna p1 hadj.symm
            simp [hp] at hb; exact hb
          · rw [hi, hj] at hadj
            rcases p with ⟨p1, pb⟩; simp only [eval] at hadj
            exact (hiso _ (Finset.mem_of_mem_erase (hgW _)) hadj.symm).elim
      | inr b =>
        cases b
        · cases hj : m4ExtLbl j with
          | inl q =>
            rw [hi, hj] at hadj hb
            have hq : q.2 = false := by
              cases hqb : q.2
              · rfl
              · exfalso
                rcases q with ⟨q1, qb⟩; dsimp at hqb; subst hqb
                simp only [eval, ite_true] at hadj
                exact hna q1 hadj
            simp [hq] at hb; exact hb
          | inr b2 =>
            cases b2
            · rw [hi, hj] at hadj; exact (C.loopless.irrefl a hadj).elim
            · rw [hi, hj] at hadj; exact (hnav hadj).elim
        · cases hj : m4ExtLbl j with
          | inl q =>
            rw [hi, hj] at hadj
            rcases q with ⟨q1, qb⟩; simp only [eval] at hadj
            exact (hiso _ (Finset.mem_of_mem_erase (hgW _)) hadj).elim
          | inr b2 =>
            cases b2
            · rw [hi, hj] at hadj; exact (hnav hadj.symm).elim
            · rw [hi, hj] at hadj; exact (C.loopless.irrefl v₀ hadj).elim
    simp only [hole, min_eq_left hij.le, max_eq_right hij.le, hfalse] at htrue
    cases htrue

/-- If a ten-vertex complement induces maximum degree at most one, the host fits. -/
private theorem fits_of_matching_on_U {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    {U : Finset (Fin 17)} (hU : U.card = 10)
    (hdeg : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z) : Fits C := by
  obtain ⟨a, haU⟩ : ∃ a : Fin 17, a ∉ U := by
    by_contra! h
    have := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset (Fin 17)) ⊆ U)
    simp [hU] at this
  obtain ⟨g, hgU, hgedge⟩ := pair_matching C 5 U (by omega) hdeg
  by_cases hnonedge : ∃ k : Fin 5, ¬ C.Adj (g (k, false)) (g (k, true))
  · obtain ⟨k₀, hk₀⟩ := hnonedge
    let perm : Fin 5 ≃ Fin 5 := Equiv.swap 0 k₀
    let eval (p : Fin 5 × Bool) : Fin 17 := g (perm p.1, p.2)
    have heval_inj : Function.Injective eval := fun x y hxy => by
      have ⟨h1, h2⟩ := Prod.mk.inj (g.injective hxy)
      exact Prod.ext (perm.injective h1) h2
    have hlbl_inj : Function.Injective m5NonEdgeLbl := by decide
    have hbit : ∀ i j : Fin 9, i < j →
        (m5NonEdgeLbl i).1 = (m5NonEdgeLbl j).1 → (m5NonEdgeLbl i).1 ≠ 0 → hole i j = true := by
      decide
    refine ⟨⟨eval ∘ m5NonEdgeLbl, heval_inj.comp hlbl_inj⟩, ?_⟩
    intro i j hij hfalse hadj
    change C.Adj (eval (m5NonEdgeLbl i)) (eval (m5NonEdgeLbl j)) at hadj
    have hpq : (m5NonEdgeLbl i).1 = (m5NonEdgeLbl j).1 := perm.injective (hgedge _ _ hadj)
    have hne0 : (m5NonEdgeLbl i).1 ≠ 0 := by
      intro h0
      have hq0 : (m5NonEdgeLbl j).1 = 0 := hpq.symm.trans h0
      have hi0 : eval (m5NonEdgeLbl i) = g (k₀, (m5NonEdgeLbl i).2) := by
        simp [eval, h0, perm]
      have hj0 : eval (m5NonEdgeLbl j) = g (k₀, (m5NonEdgeLbl j).2) := by
        simp [eval, hq0, perm]
      rw [hi0, hj0] at hadj
      cases hbi : (m5NonEdgeLbl i).2 <;> cases hbj : (m5NonEdgeLbl j).2
      · rw [hbi, hbj] at hadj; exact C.loopless.irrefl _ hadj
      · rw [hbi, hbj] at hadj; exact hk₀ hadj
      · rw [hbi, hbj] at hadj; exact hk₀ hadj.symm
      · rw [hbi, hbj] at hadj; exact C.loopless.irrefl _ hadj
    have htrue := hbit i j hij hpq hne0
    simp only [hole, min_eq_left hij.le, max_eq_right hij.le, hfalse] at htrue
    cases htrue
  · push Not at hnonedge
    have horient (k : Fin 5) : ∃ b : Bool, ¬ C.Adj a (g (k, b)) := by
      by_cases h : C.Adj a (g (k, false))
      · refine ⟨true, fun h' => ?_⟩
        exact C.isIndepSet_neighborSet_of_triangleFree ht a h h'
          (g.injective.ne (by intro heq; cases heq)) (hnonedge k)
      · exact ⟨false, h⟩
    let sw (k : Fin 5) : Bool := (horient k).choose
    have hna (k : Fin 5) : ¬ C.Adj a (g (k, sw k)) := (horient k).choose_spec
    let eval : Option (Fin 5 × Bool) → Fin 17
      | none => a
      | some (k, b) => g (k, if b then sw k else !(sw k))
    have heval_inj : Function.Injective eval := by
      intro x y hxy
      match x, y with
      | none, none => rfl
      | none, some (k, b) =>
        simp only [eval] at hxy
        exact (haU (hxy ▸ hgU _)).elim
      | some (k, b), none =>
        simp only [eval] at hxy
        exact (haU (hxy.symm ▸ hgU _)).elim
      | some (k1, b1), some (k2, b2) =>
        simp only [eval] at hxy
        have ⟨hk, hb⟩ := Prod.mk.inj (g.injective hxy)
        subst hk
        cases b1 <;> cases b2 <;> cases sw k1 <;> simp_all
    have hlbl_inj : Function.Injective m5ExtLbl := by decide
    have hbit_pair : ∀ i j : Fin 9,
        (decide (i < j) == true) →
        (match m5ExtLbl i, m5ExtLbl j with
         | some p, some q => !(p.1 == q.1) || hole i j
         | none, some q => q.2 || hole i j
         | some p, none => p.2 || hole i j
         | _, _ => true) = true := by decide
    refine ⟨⟨eval ∘ m5ExtLbl, heval_inj.comp hlbl_inj⟩, ?_⟩
    intro i j hij hfalse hadj
    change C.Adj (eval (m5ExtLbl i)) (eval (m5ExtLbl j)) at hadj
    have htrue : hole i j = true := by
      have hb := hbit_pair i j (by simp [hij])
      cases hi : m5ExtLbl i with
      | none =>
        cases hj : m5ExtLbl j with
        | none => rw [hi, hj] at hadj; exact (C.loopless.irrefl a hadj).elim
        | some q =>
          rw [hi, hj] at hadj hb
          have hq : q.2 = false := by
            cases hqb : q.2
            · rfl
            · exfalso
              rcases q with ⟨q1, qb⟩; dsimp at hqb; subst hqb
              simp only [eval, ite_true] at hadj; exact hna q1 hadj
          simp [hq] at hb; exact hb
      | some p =>
        cases hj : m5ExtLbl j with
        | none =>
          rw [hi, hj] at hadj hb
          have hp : p.2 = false := by
            cases hpb : p.2
            · rfl
            · exfalso
              rcases p with ⟨p1, pb⟩; dsimp at hpb; subst hpb
              simp only [eval, ite_true] at hadj; exact hna p1 hadj.symm
          simp [hp] at hb; exact hb
        | some q =>
          rw [hi, hj] at hadj hb
          rcases p with ⟨p1, pb⟩; rcases q with ⟨q1, qb⟩
          simp only [eval] at hadj
          have hpq : p1 = q1 := hgedge (p1, if pb then sw p1 else !(sw p1))
            (q1, if qb then sw q1 else !(sw q1)) hadj
          simp [hpq] at hb; exact hb
    simp only [hole, min_eq_left hij.le, max_eq_right hij.le, hfalse] at htrue
    cases htrue

private def validHubSlots (slots : Fin 7 → Finset (Fin 9)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (slots i) (slots j)) ∧
  (∀ a ∈ slots 0, ∀ b ∈ slots 1, hole a b = true) ∧
  (∀ a ∈ slots 0, ∀ b ∈ slots 3, hole a b = true) ∧
  (∀ a ∈ slots 0, ∀ b ∈ slots 5, hole a b = true) ∧
  (∀ a ∈ slots 1, ∀ b ∈ slots 2, hole a b = true) ∧
  (∀ a ∈ slots 3, ∀ b ∈ slots 4, hole a b = true) ∧
  (∀ a ∈ slots 5, ∀ b ∈ slots 6, hole a b = true)

/-- Generic star-forest and one-hub template embedder on a nine-vertex subset W. -/
private theorem fits_hub_stars {C : SimpleGraph (Fin 17)} {W : Finset (Fin 17)} (hW : W.card = 9)
    (hub C0 L0 C1 L1 C2 L2 : Finset (Fin 17))
    (hdis : Pairwise fun i j => Disjoint (![hub, C0, L0, C1, L1, C2, L2] i) (![hub, C0, L0, C1, L1, C2, L2] j))
    (hedge : ∀ a ∈ W, ∀ b ∈ W, C.Adj a b →
      (a ∈ hub ∧ (b ∈ C0 ∨ b ∈ C1 ∨ b ∈ C2)) ∨
      (b ∈ hub ∧ (a ∈ C0 ∨ a ∈ C1 ∨ a ∈ C2)) ∨
      (a ∈ C0 ∧ b ∈ L0) ∨ (b ∈ C0 ∧ a ∈ L0) ∨
      (a ∈ C1 ∧ b ∈ L1) ∨ (b ∈ C1 ∧ a ∈ L1) ∨
      (a ∈ C2 ∧ b ∈ L2) ∨ (b ∈ C2 ∧ a ∈ L2))
    (slots : Fin 7 → Finset (Fin 9)) (hslots : validHubSlots slots)
    (hc0 : hub.card ≤ (slots 0).card)
    (hc1 : C0.card ≤ (slots 1).card) (hc2 : L0.card ≤ (slots 2).card)
    (hc3 : C1.card ≤ (slots 3).card) (hc4 : L1.card ≤ (slots 4).card)
    (hc5 : C2.card ≤ (slots 5).card) (hc6 : L2.card ≤ (slots 6).card) : Fits C := by
  let classes : Fin 7 → Finset (Fin 17) := ![hub, C0, L0, C1, L1, C2, L2]
  have hcap (i : Fin 7) : (classes i).card ≤ (slots i).card := by
    match i with
    | 0 => exact hc0
    | 1 => exact hc1
    | 2 => exact hc2
    | 3 => exact hc3
    | 4 => exact hc4
    | 5 => exact hc5
    | 6 => exact hc6
  obtain ⟨label, hl⟩ := label_classes hW classes slots hdis hslots.1 hcap
  apply fits_of_labels C label
  intro a b hab
  rcases hedge a.val a.property b.val b.property hab with
    ⟨ha, hb | hb | hb⟩ | ⟨hb, ha | ha | ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ |
    ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact hslots.2.1 _ (hl 0 a ha) _ (hl 1 b hb)
  · exact hslots.2.2.1 _ (hl 0 a ha) _ (hl 3 b hb)
  · exact hslots.2.2.2.1 _ (hl 0 a ha) _ (hl 5 b hb)
  · rw [hole_comm]; exact hslots.2.1 _ (hl 0 b hb) _ (hl 1 a ha)
  · rw [hole_comm]; exact hslots.2.2.1 _ (hl 0 b hb) _ (hl 3 a ha)
  · rw [hole_comm]; exact hslots.2.2.2.1 _ (hl 0 b hb) _ (hl 5 a ha)
  · exact hslots.2.2.2.2.1 _ (hl 1 a ha) _ (hl 2 b hb)
  · rw [hole_comm]; exact hslots.2.2.2.2.1 _ (hl 1 b hb) _ (hl 2 a ha)
  · exact hslots.2.2.2.2.2.1 _ (hl 3 a ha) _ (hl 4 b hb)
  · rw [hole_comm]; exact hslots.2.2.2.2.2.1 _ (hl 3 b hb) _ (hl 4 a ha)
  · exact hslots.2.2.2.2.2.2 _ (hl 5 a ha) _ (hl 6 b hb)
  · rw [hole_comm]; exact hslots.2.2.2.2.2.2 _ (hl 5 b hb) _ (hl 6 a ha)

/-- Helper to list up to three elements of a finset of card <= 3 sorted in descending order of f. -/
private theorem list_le_three {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hS : S.card ≤ 3) :
    ∃ (C0 C1 C2 : Finset α),
      C0.card ≤ 1 ∧ C1.card ≤ 1 ∧ C2.card ≤ 1 ∧
      (C1.Nonempty → C0.Nonempty) ∧ (C2.Nonempty → C1.Nonempty) ∧
      Disjoint C0 C1 ∧ Disjoint C0 C2 ∧ Disjoint C1 C2 ∧
      S = C0 ∪ C1 ∪ C2 ∧
      (∀ a ∈ C0, ∀ b ∈ C1, f b ≤ f a) ∧
      (∀ a ∈ C0, ∀ b ∈ C2, f b ≤ f a) ∧
      (∀ a ∈ C1, ∀ b ∈ C2, f b ≤ f a) := by
  by_cases h0 : S = ∅
  · exact ⟨∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp [h0], by simp, by simp, by simp⟩
  · obtain ⟨c0, hc0, hmax0⟩ := Finset.exists_max_image S f (Finset.nonempty_iff_ne_empty.mpr h0)
    let S1 := S.erase c0
    have hS1card : S1.card ≤ 2 := by rw [Finset.card_erase_of_mem hc0]; omega
    by_cases h1 : S1 = ∅
    · refine ⟨{c0}, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_,
        by simp, by simp, by simp⟩
      ext x
      simp only [Finset.union_empty, Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        have : x ∈ S1 := Finset.mem_erase.mpr ⟨hne, hx⟩
        simp [h1] at this
      · rintro rfl; exact hc0
    · obtain ⟨c1, hc1, hmax1⟩ := Finset.exists_max_image S1 f (Finset.nonempty_iff_ne_empty.mpr h1)
      have hc1ne : c1 ≠ c0 := Finset.ne_of_mem_erase hc1
      have hc1S : c1 ∈ S := Finset.mem_of_mem_erase hc1
      let S2 := S1.erase c1
      have hS2card : S2.card ≤ 1 := by rw [Finset.card_erase_of_mem hc1]; omega
      refine ⟨{c0}, {c1}, S2, by simp, by simp, hS2card, fun _ => ⟨c0, by simp⟩,
        fun _ => ⟨c1, by simp⟩, by simp [hc1ne.symm], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.disjoint_singleton_left.mpr fun h =>
          Finset.notMem_erase c0 S (Finset.mem_of_mem_erase h)
      · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase c1 S1)
      · ext x
        simp only [Finset.mem_union, Finset.mem_singleton, S2, S1, Finset.mem_erase]
        grind
      · intro a ha b hb
        rw [Finset.mem_singleton] at ha hb
        rw [ha, hb]
        exact hmax0 c1 hc1S
      · intro a ha b hb
        rw [Finset.mem_singleton] at ha
        rw [ha]
        exact hmax0 b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
      · intro a ha b hb
        rw [Finset.mem_singleton] at ha
        rw [ha]
        exact hmax1 b (Finset.mem_of_mem_erase hb)

/-- Embed a nine-set W that is a bipartite star forest (every vertex in J has deg <= 1 in W)
with at most three non-trivial stars of sorted leaf counts <= (4), (3,1), (2,2), or (2,1,1). -/
private theorem fits_star_forest_9 {C : SimpleGraph (Fin 17)} {W I J : Finset (Fin 17)}
    (hW : W.card = 9) (hWIJ : W = I ∪ J) (hdisIJ : Disjoint I J)
    (hI : C.IsIndepSet (I : Set (Fin 17))) (hJ : C.IsIndepSet (J : Set (Fin 17)))
    (hJdeg : ∀ v ∈ J, ∀ u1 ∈ I, ∀ u2 ∈ I, C.Adj v u1 → C.Adj v u2 → u1 = u2)
    (S : Finset (Fin 17)) (hSI : S ⊆ I)
    (hSall : ∀ u ∈ I, ∀ v ∈ J, C.Adj u v → u ∈ S)
    (hScard : S.card ≤ 3)
    (hdegS : ∀ u ∈ S, (J.filter (C.Adj u)).card ≤ 4)
    (hpair : ∀ u1 ∈ S, ∀ u2 ∈ S, u1 ≠ u2 →
      ((J.filter (C.Adj u1)).card ≤ 3 ∧ (J.filter (C.Adj u2)).card ≤ 1) ∨
      ((J.filter (C.Adj u2)).card ≤ 3 ∧ (J.filter (C.Adj u1)).card ≤ 1) ∨
      ((J.filter (C.Adj u1)).card ≤ 2 ∧ (J.filter (C.Adj u2)).card ≤ 2))
    (htriple : S.card = 3 → (∀ u ∈ S, (J.filter (C.Adj u)).card ≤ 2) ∧
      ∀ u1 ∈ S, ∀ u2 ∈ S, u1 ≠ u2 →
        (J.filter (C.Adj u1)).card ≤ 1 ∨ (J.filter (C.Adj u2)).card ≤ 1) : Fits C := by
  let L (u : Fin 17) := J.filter (C.Adj u)
  let deg (u : Fin 17) := (L u).card
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hne10, hne21, hd01, hd02, hd12, hSeq, hge01, hge02, hge12⟩ :=
    list_le_three S deg hScard
  let L0 := C0.biUnion L
  let L1 := C1.biUnion L
  let L2 := C2.biUnion L
  have hLsub (X : Finset (Fin 17)) : X.biUnion L ⊆ J :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hC0S : C0 ⊆ S := by rw [hSeq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hC1S : C1 ⊆ S := by rw [hSeq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC2S : C2 ⊆ S := by rw [hSeq]; exact Finset.subset_union_right
  have hLdis {X Y : Finset (Fin 17)} (hXS : X ⊆ S) (hYS : Y ⊆ S) (hXY : Disjoint X Y) :
      Disjoint (X.biUnion L) (Y.biUnion L) := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨u1, hu1, hv1⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨u2, hu2, hv2⟩ := Finset.mem_biUnion.mp hv2
    have heq := hJdeg v (Finset.mem_filter.mp hv1).1 u1 (hSI (hXS hu1)) u2 (hSI (hYS hu2))
      (Finset.mem_filter.mp hv1).2.symm (Finset.mem_filter.mp hv2).2.symm
    exact Finset.disjoint_left.mp hXY hu1 (heq ▸ hu2)
  have hdis7 : Pairwise fun i j =>
      Disjoint (![∅, C0, L0, C1, L1, C2, L2] i) (![∅, C0, L0, C1, L1, C2, L2] j) :=
    pairwise_disjoint_7
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (hdisIJ.mono (hC0S.trans hSI) (hLsub C0)) hd01 (hdisIJ.mono (hC0S.trans hSI) (hLsub C1))
      hd02 (hdisIJ.mono (hC0S.trans hSI) (hLsub C2))
      (hdisIJ.symm.mono (hLsub C0) (hC1S.trans hSI)) (hLdis hC0S hC1S hd01)
      (hdisIJ.symm.mono (hLsub C0) (hC2S.trans hSI)) (hLdis hC0S hC2S hd02)
      (hdisIJ.mono (hC1S.trans hSI) (hLsub C1)) hd12 (hdisIJ.mono (hC1S.trans hSI) (hLsub C2))
      (hdisIJ.symm.mono (hLsub C1) (hC2S.trans hSI)) (hLdis hC1S hC2S hd12)
      (hdisIJ.mono (hC2S.trans hSI) (hLsub C2))
  have hedge : ∀ a ∈ W, ∀ b ∈ W, C.Adj a b →
      (a ∈ (∅ : Finset (Fin 17)) ∧ (b ∈ C0 ∨ b ∈ C1 ∨ b ∈ C2)) ∨
      (b ∈ (∅ : Finset (Fin 17)) ∧ (a ∈ C0 ∨ a ∈ C1 ∨ a ∈ C2)) ∨
      (a ∈ C0 ∧ b ∈ L0) ∨ (b ∈ C0 ∧ a ∈ L0) ∨
      (a ∈ C1 ∧ b ∈ L1) ∨ (b ∈ C1 ∧ a ∈ L1) ∨
      (a ∈ C2 ∧ b ∈ L2) ∨ (b ∈ C2 ∧ a ∈ L2) := by
    intro a ha b hb hab
    rw [hWIJ, Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hI ha hb hab.ne hab).elim
    · have haS : a ∈ S := hSall a ha b hb hab
      rw [hSeq, Finset.mem_union, Finset.mem_union] at haS
      rcases haS with (ha0 | ha1) | ha2
      · exact Or.inr (Or.inr (Or.inl ⟨ha0, Finset.mem_biUnion.mpr ⟨a, ha0, Finset.mem_filter.mpr ⟨hb, hab⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, Finset.mem_biUnion.mpr ⟨a, ha1, Finset.mem_filter.mpr ⟨hb, hab⟩⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, Finset.mem_biUnion.mpr ⟨a, ha2, Finset.mem_filter.mpr ⟨hb, hab⟩⟩⟩))))))
    · have hbS : b ∈ S := hSall b hb a ha hab.symm
      rw [hSeq, Finset.mem_union, Finset.mem_union] at hbS
      rcases hbS with (hb0 | hb1) | hb2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, Finset.mem_biUnion.mpr ⟨b, hb0, Finset.mem_filter.mpr ⟨ha, hab.symm⟩⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, Finset.mem_biUnion.mpr ⟨b, hb1, Finset.mem_filter.mpr ⟨ha, hab.symm⟩⟩⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb2, Finset.mem_biUnion.mpr ⟨b, hb2, Finset.mem_filter.mpr ⟨ha, hab.symm⟩⟩⟩))))))
    · exact (hJ ha hb hab.ne hab).elim
  have hLcard {X : Finset (Fin 17)} {k : ℕ} (hX1 : X.card ≤ 1) (hX : ∀ u ∈ X, deg u ≤ k) :
      (X.biUnion L).card ≤ k := by
    by_cases hXe : X = ∅
    · simp [hXe]
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
      have heq : X = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun v hv =>
        Finset.card_le_one.mp hX1 v hv u hu⟩
      rw [heq, Finset.singleton_biUnion]
      exact hX u hu
  have hL0_4 : L0.card ≤ 4 := hLcard hC0 fun u hu => hdegS u (hC0S hu)
  by_cases hC1e : C1 = ∅
  · have hC2e : C2 = ∅ := by
      by_contra hne
      obtain ⟨c1, hc1⟩ := hne21 (Finset.nonempty_iff_ne_empty.mpr hne)
      simp [hC1e] at hc1
    exact fits_hub_stars hW ∅ C0 L0 C1 L1 C2 L2 hdis7 hedge
      ![∅, {2}, {0, 1, 3, 5}, ∅, ∅, ∅, ∅] (by unfold validHubSlots; decide)
      (by simp) hC0 hL0_4 (by simp [hC1e]) (by simp [L1, hC1e]) (by simp [hC2e]) (by simp [L2, hC2e])
  · obtain ⟨c1, hc1⟩ := Finset.nonempty_iff_ne_empty.mpr hC1e
    obtain ⟨c0, hc0⟩ := hne10 ⟨c1, hc1⟩
    have hne01 : c0 ≠ c1 := fun h => Finset.disjoint_left.mp hd01 hc0 (h ▸ hc1)
    have h01 : deg c1 ≤ deg c0 := hge01 c0 hc0 c1 hc1
    by_cases hC2e : C2 = ∅
    · rcases hpair c0 (hC0S hc0) c1 (hC1S hc1) hne01 with ⟨hd0, hd1⟩ | ⟨hd1, hd0⟩ | ⟨hd0, hd1⟩
      · have hL0 : L0.card ≤ 3 := hLcard hC0 fun u hu => by
          have : u = c0 := Finset.card_le_one.mp hC0 u hu c0 hc0; exact this ▸ hd0
        have hL1 : L1.card ≤ 1 := hLcard hC1 fun u hu => by
          have : u = c1 := Finset.card_le_one.mp hC1 u hu c1 hc1; exact this ▸ hd1
        exact fits_hub_stars hW ∅ C0 L0 C1 L1 C2 L2 hdis7 hedge
          ![∅, {2}, {0, 1, 3}, {5}, {6}, ∅, ∅] (by unfold validHubSlots; decide)
          (by simp) hC0 hL0 hC1 hL1 (by simp [hC2e]) (by simp [L2, hC2e])
      · have hL0 : L0.card ≤ 2 := hLcard hC0 fun u hu => by
          have he : u = c0 := Finset.card_le_one.mp hC0 u hu c0 hc0
          rw [he]; dsimp only [deg, L] at h01 ⊢; omega
        have hL1 : L1.card ≤ 2 := hLcard hC1 fun u hu => by
          have he : u = c1 := Finset.card_le_one.mp hC1 u hu c1 hc1
          rw [he]; dsimp only [deg, L] at h01 ⊢; omega
        exact fits_hub_stars hW ∅ C0 L0 C1 L1 C2 L2 hdis7 hedge
          ![∅, {0}, {1, 4}, {2}, {3, 5}, ∅, ∅] (by unfold validHubSlots; decide)
          (by simp) hC0 hL0 hC1 hL1 (by simp [hC2e]) (by simp [L2, hC2e])
      · have hL0 : L0.card ≤ 2 := hLcard hC0 fun u hu => by
          have : u = c0 := Finset.card_le_one.mp hC0 u hu c0 hc0; exact this ▸ hd0
        have hL1 : L1.card ≤ 2 := hLcard hC1 fun u hu => by
          have : u = c1 := Finset.card_le_one.mp hC1 u hu c1 hc1; exact this ▸ hd1
        exact fits_hub_stars hW ∅ C0 L0 C1 L1 C2 L2 hdis7 hedge
          ![∅, {0}, {1, 4}, {2}, {3, 5}, ∅, ∅] (by unfold validHubSlots; decide)
          (by simp) hC0 hL0 hC1 hL1 (by simp [hC2e]) (by simp [L2, hC2e])
    · obtain ⟨c2, hc2⟩ := Finset.nonempty_iff_ne_empty.mpr hC2e
      have hScard3 : S.card = 3 := by
        have hsum : S.card = C0.card + C1.card + C2.card := by
          rw [hSeq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
            Finset.card_union_of_disjoint hd01]
        have : 0 < C0.card := Finset.card_pos.mpr ⟨c0, hc0⟩
        have : 0 < C1.card := Finset.card_pos.mpr ⟨c1, hc1⟩
        have : 0 < C2.card := Finset.card_pos.mpr ⟨c2, hc2⟩
        omega
      have h12 : deg c2 ≤ deg c1 := hge12 c1 hc1 c2 hc2
      have htr := htriple hScard3
      have hd0 : deg c0 ≤ 2 := htr.1 c0 (hC0S hc0)
      have hd1 : deg c1 ≤ 1 := by
        rcases htr.2 c0 (hC0S hc0) c1 (hC1S hc1) hne01 with h | h <;>
          (dsimp only [deg, L] at h01 ⊢; omega)
      have hd2 : deg c2 ≤ 1 := by omega
      have hL0 : L0.card ≤ 2 := hLcard hC0 fun u hu => by
        have : u = c0 := Finset.card_le_one.mp hC0 u hu c0 hc0; exact this ▸ hd0
      have hL1 : L1.card ≤ 1 := hLcard hC1 fun u hu => by
        have : u = c1 := Finset.card_le_one.mp hC1 u hu c1 hc1; exact this ▸ hd1
      have hL2 : L2.card ≤ 1 := hLcard hC2 fun u hu => by
        have : u = c2 := Finset.card_le_one.mp hC2 u hu c2 hc2; exact this ▸ hd2
      exact fits_hub_stars hW ∅ C0 L0 C1 L1 C2 L2 hdis7 hedge
        ![∅, {0}, {1, 4}, {2}, {3}, {5}, {6}] (by unfold validHubSlots; decide)
        (by simp) hC0 hL0 hC1 hL1 hC2 hL2

/-- Embed a nine-set W with a hub y in J and at most three non-trivial centers in I whose sorted
leaf counts in J \ {y} fit into T1 = (2,1,0), T2 = (3,0), or T3 = (1,1,1). -/
private theorem fits_one_hub_9 {C : SimpleGraph (Fin 17)} {W I J : Finset (Fin 17)}
    (hW : W.card = 9) (hWIJ : W = I ∪ J) (hdisIJ : Disjoint I J)
    (hI : C.IsIndepSet (I : Set (Fin 17))) (hJ : C.IsIndepSet (J : Set (Fin 17)))
    {y : Fin 17} (hy : y ∈ J)
    (hJdeg : ∀ v ∈ J.erase y, ∀ u1 ∈ I, ∀ u2 ∈ I, C.Adj v u1 → C.Adj v u2 → u1 = u2)
    (S : Finset (Fin 17)) (hSI : S ⊆ I)
    (hSall : ∀ u ∈ I, ∀ v ∈ J, C.Adj u v → u ∈ S)
    (hScard : S.card ≤ 3)
    (hfit : (∀ u ∈ S, ((J.erase y).filter (C.Adj u)).card ≤ 1) ∨
      (S.card ≤ 2 ∧ (∀ u ∈ S, ((J.erase y).filter (C.Adj u)).card ≤ 3) ∧
        ∀ u1 ∈ S, ∀ u2 ∈ S, u1 ≠ u2 →
          ((J.erase y).filter (C.Adj u1)).card = 0 ∨ ((J.erase y).filter (C.Adj u2)).card = 0) ∨
      ((∀ u ∈ S, ((J.erase y).filter (C.Adj u)).card ≤ 2) ∧
        (∀ u1 ∈ S, ∀ u2 ∈ S, u1 ≠ u2 →
          ((J.erase y).filter (C.Adj u1)).card ≤ 1 ∨ ((J.erase y).filter (C.Adj u2)).card ≤ 1) ∧
        (S.card = 3 → ∃ u ∈ S, ((J.erase y).filter (C.Adj u)).card = 0))) : Fits C := by
  let J' := J.erase y
  let L (u : Fin 17) := J'.filter (C.Adj u)
  let deg (u : Fin 17) := (L u).card
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hne10, hne21, hd01, hd02, hd12, hSeq, hge01, hge02, hge12⟩ :=
    list_le_three S deg hScard
  let L0 := C0.biUnion L
  let L1 := C1.biUnion L
  let L2 := C2.biUnion L
  have hLsub (X : Finset (Fin 17)) : X.biUnion L ⊆ J' :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hC0S : C0 ⊆ S := by rw [hSeq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hC1S : C1 ⊆ S := by rw [hSeq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC2S : C2 ⊆ S := by rw [hSeq]; exact Finset.subset_union_right
  have hLdis {X Y : Finset (Fin 17)} (hXS : X ⊆ S) (hYS : Y ⊆ S) (hXY : Disjoint X Y) :
      Disjoint (X.biUnion L) (Y.biUnion L) := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨u1, hu1, hv1⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨u2, hu2, hv2⟩ := Finset.mem_biUnion.mp hv2
    have heq := hJdeg v (Finset.mem_filter.mp hv1).1 u1 (hSI (hXS hu1)) u2 (hSI (hYS hu2))
      (Finset.mem_filter.mp hv1).2.symm (Finset.mem_filter.mp hv2).2.symm
    exact Finset.disjoint_left.mp hXY hu1 (heq ▸ hu2)
  have hJ'sub : J' ⊆ J := Finset.erase_subset _ _
  have hyJ' : Disjoint ({y} : Finset (Fin 17)) J' :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase y J)
  have hyI : Disjoint ({y} : Finset (Fin 17)) I :=
    Finset.disjoint_singleton_left.mpr fun h => Finset.disjoint_left.mp hdisIJ h hy
  have hdis7 : Pairwise fun i j =>
      Disjoint (![{y}, C0, L0, C1, L1, C2, L2] i) (![{y}, C0, L0, C1, L1, C2, L2] j) :=
    pairwise_disjoint_7
      (hyI.mono_right (hC0S.trans hSI)) (hyJ'.mono_right (hLsub C0))
      (hyI.mono_right (hC1S.trans hSI)) (hyJ'.mono_right (hLsub C1))
      (hyI.mono_right (hC2S.trans hSI)) (hyJ'.mono_right (hLsub C2))
      (hdisIJ.mono (hC0S.trans hSI) ((hLsub C0).trans hJ'sub)) hd01
      (hdisIJ.mono (hC0S.trans hSI) ((hLsub C1).trans hJ'sub)) hd02
      (hdisIJ.mono (hC0S.trans hSI) ((hLsub C2).trans hJ'sub))
      (hdisIJ.symm.mono ((hLsub C0).trans hJ'sub) (hC1S.trans hSI)) (hLdis hC0S hC1S hd01)
      (hdisIJ.symm.mono ((hLsub C0).trans hJ'sub) (hC2S.trans hSI)) (hLdis hC0S hC2S hd02)
      (hdisIJ.mono (hC1S.trans hSI) ((hLsub C1).trans hJ'sub)) hd12
      (hdisIJ.mono (hC1S.trans hSI) ((hLsub C2).trans hJ'sub))
      (hdisIJ.symm.mono ((hLsub C1).trans hJ'sub) (hC2S.trans hSI)) (hLdis hC1S hC2S hd12)
      (hdisIJ.mono (hC2S.trans hSI) ((hLsub C2).trans hJ'sub))
  have hedge : ∀ a ∈ W, ∀ b ∈ W, C.Adj a b →
      (a ∈ ({y} : Finset (Fin 17)) ∧ (b ∈ C0 ∨ b ∈ C1 ∨ b ∈ C2)) ∨
      (b ∈ ({y} : Finset (Fin 17)) ∧ (a ∈ C0 ∨ a ∈ C1 ∨ a ∈ C2)) ∨
      (a ∈ C0 ∧ b ∈ L0) ∨ (b ∈ C0 ∧ a ∈ L0) ∨
      (a ∈ C1 ∧ b ∈ L1) ∨ (b ∈ C1 ∧ a ∈ L1) ∨
      (a ∈ C2 ∧ b ∈ L2) ∨ (b ∈ C2 ∧ a ∈ L2) := by
    intro a ha b hb hab
    rw [hWIJ, Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hI ha hb hab.ne hab).elim
    · have haS : a ∈ S := hSall a ha b hb hab
      rw [hSeq, Finset.mem_union, Finset.mem_union] at haS
      by_cases hby : b = y
      · subst hby
        rcases haS with (ha0 | ha1) | ha2
        · exact Or.inr (Or.inl ⟨Finset.mem_singleton_self _, Or.inl ha0⟩)
        · exact Or.inr (Or.inl ⟨Finset.mem_singleton_self _, Or.inr (Or.inl ha1)⟩)
        · exact Or.inr (Or.inl ⟨Finset.mem_singleton_self _, Or.inr (Or.inr ha2)⟩)
      · have hb' : b ∈ J' := Finset.mem_erase.mpr ⟨hby, hb⟩
        rcases haS with (ha0 | ha1) | ha2
        · exact Or.inr (Or.inr (Or.inl ⟨ha0, Finset.mem_biUnion.mpr ⟨a, ha0, Finset.mem_filter.mpr ⟨hb', hab⟩⟩⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, Finset.mem_biUnion.mpr ⟨a, ha1, Finset.mem_filter.mpr ⟨hb', hab⟩⟩⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, Finset.mem_biUnion.mpr ⟨a, ha2, Finset.mem_filter.mpr ⟨hb', hab⟩⟩⟩))))))
    · have hbS : b ∈ S := hSall b hb a ha hab.symm
      rw [hSeq, Finset.mem_union, Finset.mem_union] at hbS
      by_cases hay : a = y
      · subst hay
        rcases hbS with (hb0 | hb1) | hb2
        · exact Or.inl ⟨Finset.mem_singleton_self _, Or.inl hb0⟩
        · exact Or.inl ⟨Finset.mem_singleton_self _, Or.inr (Or.inl hb1)⟩
        · exact Or.inl ⟨Finset.mem_singleton_self _, Or.inr (Or.inr hb2)⟩
      · have ha' : a ∈ J' := Finset.mem_erase.mpr ⟨hay, ha⟩
        rcases hbS with (hb0 | hb1) | hb2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0, Finset.mem_biUnion.mpr ⟨b, hb0, Finset.mem_filter.mpr ⟨ha', hab.symm⟩⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb1, Finset.mem_biUnion.mpr ⟨b, hb1, Finset.mem_filter.mpr ⟨ha', hab.symm⟩⟩⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb2, Finset.mem_biUnion.mpr ⟨b, hb2, Finset.mem_filter.mpr ⟨ha', hab.symm⟩⟩⟩))))))
    · exact (hJ ha hb hab.ne hab).elim
  have hLcard {X : Finset (Fin 17)} {k : ℕ} (hX1 : X.card ≤ 1) (hX : ∀ u ∈ X, deg u ≤ k) :
      (X.biUnion L).card ≤ k := by
    by_cases hXe : X = ∅
    · simp [hXe]
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
      have heq : X = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun v hv =>
        Finset.card_le_one.mp hX1 v hv u hu⟩
      rw [heq, Finset.singleton_biUnion]
      exact hX u hu
  rcases hfit with hT3 | ⟨hS2, h3, h0⟩ | ⟨h2, h1, h0⟩
  · exact fits_hub_stars hW {y} C0 L0 C1 L1 C2 L2 hdis7 hedge
      ![{2}, {0}, {4}, {1}, {3}, {5}, {6}] (by unfold validHubSlots; decide)
      (by simp) hC0 (hLcard hC0 fun u hu => hT3 u (hC0S hu))
      hC1 (hLcard hC1 fun u hu => hT3 u (hC1S hu))
      hC2 (hLcard hC2 fun u hu => hT3 u (hC2S hu))
  · have hC2e : C2 = ∅ := by
      by_contra hne
      have hne2 := Finset.nonempty_iff_ne_empty.mpr hne
      have hne1 := hne21 hne2
      have hne0 := hne10 hne1
      have hsum : S.card = C0.card + C1.card + C2.card := by
        rw [hSeq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.card_union_of_disjoint hd01]
      have := Finset.card_pos.mpr hne0
      have := Finset.card_pos.mpr hne1
      have := Finset.card_pos.mpr hne2
      omega
    have hL0 : L0.card ≤ 3 := hLcard hC0 fun u hu => h3 u (hC0S hu)
    have hL1 : L1.card = 0 := by
      have : L1.card ≤ 0 := hLcard hC1 fun u hu => by
        obtain ⟨c0, hc0⟩ := hne10 ⟨u, hu⟩
        have hne : c0 ≠ u := fun h => Finset.disjoint_left.mp hd01 hc0 (h ▸ hu)
        have hle := hge01 c0 hc0 u hu
        dsimp only [deg, L, J'] at hle ⊢
        rcases h0 c0 (hC0S hc0) u (hC1S hu) hne with h | h <;> omega
      omega
    exact fits_hub_stars hW {y} C0 L0 C1 L1 C2 L2 hdis7 hedge
      ![{0}, {2}, {1, 3, 5}, {4}, ∅, ∅, ∅] (by unfold validHubSlots; decide)
      (by simp) hC0 hL0 hC1 (by simp [hL1]) (by simp [hC2e]) (by simp [L2, hC2e])
  · have hL0 : L0.card ≤ 2 := hLcard hC0 fun u hu => h2 u (hC0S hu)
    have hL1 : L1.card ≤ 1 := hLcard hC1 fun u hu => by
      obtain ⟨c0, hc0⟩ := hne10 ⟨u, hu⟩
      have hne : c0 ≠ u := fun h => Finset.disjoint_left.mp hd01 hc0 (h ▸ hu)
      have hle := hge01 c0 hc0 u hu
      dsimp only [deg, L, J'] at hle ⊢
      rcases h1 c0 (hC0S hc0) u (hC1S hu) hne with h | h <;> omega
    have hL2 : L2.card = 0 := by
      have : L2.card ≤ 0 := hLcard hC2 fun u hu => by
        have hne2 : C2.Nonempty := ⟨u, hu⟩
        have hne1 := hne21 hne2
        have hne0 := hne10 hne1
        have hsum : S.card = C0.card + C1.card + C2.card := by
          rw [hSeq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
            Finset.card_union_of_disjoint hd01]
        have := Finset.card_pos.mpr hne0
        have := Finset.card_pos.mpr hne1
        have := Finset.card_pos.mpr hne2
        have hS3 : S.card = 3 := by omega
        obtain ⟨w, hwS, hw0⟩ := h0 hS3
        rw [hSeq, Finset.mem_union, Finset.mem_union] at hwS
        rcases hwS with (hw0' | hw1') | hw2'
        · have hle := hge02 w hw0' u hu; dsimp only [deg, L, J'] at hle ⊢; omega
        · have hle := hge12 w hw1' u hu; dsimp only [deg, L, J'] at hle ⊢; omega
        · have heq : w = u := Finset.card_le_one.mp hC2 w hw2' u hu
          rw [← heq]; exact hw0.le
      omega
    exact fits_hub_stars hW {y} C0 L0 C1 L1 C2 L2 hdis7 hedge
      ![{2}, {0}, {1, 4}, {5}, {6}, {3}, ∅] (by unfold validHubSlots; decide)
      (by simp) hC0 hL0 hC1 hL1 hC2 (by simp [hL2])

/-- Sum of disjoint leaf counts in J over a subset S of I1 is bounded by J.card. -/
private theorem sum_leaves_le {C : SimpleGraph (Fin 17)} {I1 J S : Finset (Fin 17)}
    (hSI : S ⊆ I1)
    (hJdeg : ∀ v ∈ J, ∀ u1 ∈ I1, ∀ u2 ∈ I1, C.Adj v u1 → C.Adj v u2 → u1 = u2) :
    (∑ u ∈ S, (J.filter (C.Adj u)).card) ≤ J.card := by
  have hdis : (S : Set (Fin 17)).PairwiseDisjoint (fun u => J.filter (C.Adj u)) := by
    intro u1 hu1 u2 hu2 hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    exact hne (hJdeg v (Finset.mem_filter.mp hv1).1 u1 (hSI hu1) u2 (hSI hu2)
      (Finset.mem_filter.mp hv1).2.symm (Finset.mem_filter.mp hv2).2.symm)
  have hsub : S.biUnion (fun u => J.filter (C.Adj u)) ⊆ J :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have := Finset.card_le_card hsub
  rwa [Finset.card_biUnion hdis] at this

/-- Every ten-vertex bipartite complement Aᶜ = I1 ∪ I2 with at most one vertex of degree >= 2 in I2
forces Fits C. -/
private theorem fits_of_bipartite_one_hub {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    (hdeg7 : ∀ v, C.degree v ≤ 7)
    (height : ∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17)))
    {A I1 I2 : Finset (Fin 17)} (hA : A.card = 7)
    (hU : Aᶜ = I1 ∪ I2) (hdis12 : Disjoint I1 I2)
    (hI1 : C.IsIndepSet (I1 : Set (Fin 17))) (hI2 : C.IsIndepSet (I2 : Set (Fin 17)))
    (hge3 : ∀ v ∉ A, 3 ≤ (contacts C A v).card)
    (hno3 : ∀ c0 c1 c2 : Fin 17, c0 ∈ I1 → c1 ∈ I1 → c2 ∈ I1 →
      c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      2 ≤ (I2.filter (C.Adj c0)).card → 2 ≤ (I2.filter (C.Adj c1)).card →
      2 ≤ (I2.filter (C.Adj c2)).card →
      ∃ a ∈ A, C.Adj a c0 ∧ C.Adj a c1 ∧ C.Adj a c2)
    (hhub : (∀ v ∈ I2, ∀ u1 ∈ I1, ∀ u2 ∈ I1, C.Adj v u1 → C.Adj v u2 → u1 = u2) ∨
      ∃ y ∈ I2, ∀ v ∈ I2.erase y, ∀ u1 ∈ I1, ∀ u2 ∈ I1, C.Adj v u1 → C.Adj v u2 → u1 = u2) :
    Fits C := by
  have hUcard : (Aᶜ : Finset (Fin 17)).card = 10 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  have hI12card : I1.card + I2.card = 10 := by
    rw [← Finset.card_union_of_disjoint hdis12, ← hU, hUcard]
  have hdegU (u : Fin 17) (hu : u ∈ I1) : (I2.filter (C.Adj u)).card ≤ 4 := by
    have huU : u ∈ (Aᶜ : Finset (Fin 17)) := by rw [hU]; exact Finset.mem_union_left _ hu
    have huA : u ∉ A := Finset.mem_compl.mp huU
    have hdisAI : Disjoint (contacts C A u) (I2.filter (C.Adj u)) := by
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      have hwA := (mem_contacts.mp hw1).1
      have hwU : w ∈ (Aᶜ : Finset (Fin 17)) := by rw [hU]; exact Finset.mem_union_right _ (Finset.mem_filter.mp hw2).1
      exact (Finset.mem_compl.mp hwU) hwA
    have hsub : contacts C A u ∪ I2.filter (C.Adj u) ⊆ C.neighborFinset u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp hw with hw | hw
      · exact (mem_contacts.mp hw).2
      · exact (Finset.mem_filter.mp hw).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisAI, C.card_neighborFinset_eq_degree u] at hle
    have := hge3 u huA
    have := hdeg7 u
    omega
  rcases hhub with hnohub | ⟨y, hyI2, hJdeg⟩
  · -- Case 1: no hub in I2.
    by_cases hmatch : ∀ u ∈ I1, (I2.filter (C.Adj u)).card ≤ 1
    · apply fits_of_matching_on_U ht hUcard
      intro x hx v1 hv1 v2 hv2 hx1 hx2
      rw [hU, Finset.mem_union] at hx hv1 hv2
      rcases hx with hx | hx
      · have hv1' : v1 ∈ I2 := by rcases hv1 with h | h; exact (hI1 hx h hx1.ne hx1).elim; exact h
        have hv2' : v2 ∈ I2 := by rcases hv2 with h | h; exact (hI1 hx h hx2.ne hx2).elim; exact h
        exact Finset.card_le_one.mp (hmatch x hx)
          v1 (Finset.mem_filter.mpr ⟨hv1', hx1⟩) v2 (Finset.mem_filter.mpr ⟨hv2', hx2⟩)
      · have hv1' : v1 ∈ I1 := by rcases hv1 with h | h; exact h; exact (hI2 hx h hx1.ne hx1).elim
        have hv2' : v2 ∈ I1 := by rcases hv2 with h | h; exact h; exact (hI2 hx h hx2.ne hx2).elim
        exact hnohub x hx v1 hv1' v2 hv2' hx1 hx2
    · push Not at hmatch
      obtain ⟨u₀, hu₀, hu₀2⟩ := hmatch
      obtain ⟨c₁, hc₁, hmax⟩ := Finset.exists_max_image I1 (fun u => (I2.filter (C.Adj u)).card) ⟨u₀, hu₀⟩
      have hc₁ge2 : 2 ≤ (I2.filter (C.Adj c₁)).card := by have := hmax u₀ hu₀; omega
      let W := (Aᶜ : Finset (Fin 17)).erase c₁
      have hWcard : W.card = 9 := by
        rw [Finset.card_erase_of_mem (by rw [hU]; exact Finset.mem_union_left _ hc₁), hUcard]
      let I' := I1.erase c₁
      have hWIJ : W = I' ∪ I2 := by
        ext v
        simp only [W, I', hU, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, h | h⟩
          · exact Or.inl ⟨hne, h⟩
          · exact Or.inr h
        · rintro (⟨hne, h⟩ | h)
          · exact ⟨hne, Or.inl h⟩
          · exact ⟨fun heq => Finset.disjoint_left.mp hdis12 hc₁ (heq ▸ h), Or.inr h⟩
      let S := I'.filter (fun u => 1 ≤ (I2.filter (C.Adj u)).card)
      have hSI' : S ⊆ I' := Finset.filter_subset _ _
      have hSI1 : S ⊆ I1 := hSI'.trans (Finset.erase_subset _ _)
      have hc₁nS : c₁ ∉ S := fun h => Finset.notMem_erase c₁ I1 (hSI' h)
      have hsum := sum_leaves_le (Finset.insert_subset_iff.mpr ⟨hc₁, hSI1⟩) hnohub
      rw [Finset.sum_insert hc₁nS] at hsum
      have hSsum_plus : (∑ u ∈ S, ((I2.filter (C.Adj u)).card + 1)) ≤ 9 - (I2.filter (C.Adj c₁)).card := by
        have h1 : (∑ u ∈ S, ((I2.filter (C.Adj u)).card + 1)) =
            (∑ u ∈ S, (I2.filter (C.Adj u)).card) + S.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        have hI1pos : 1 ≤ I1.card := Finset.card_pos.mpr ⟨c₁, hc₁⟩
        have hScard_le : S.card ≤ I1.card - 1 := by
          have := Finset.card_le_card hSI'
          rw [Finset.card_erase_of_mem hc₁] at this
          omega
        omega
      have hScard_le3 : S.card ≤ 3 := by
        have h2 : 2 * S.card ≤ ∑ u ∈ S, ((I2.filter (C.Adj u)).card + 1) := by
          calc 2 * S.card = ∑ _u ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ u ∈ S, ((I2.filter (C.Adj u)).card + 1) := Finset.sum_le_sum fun u hu => by
              have := (Finset.mem_filter.mp hu).2; omega
        omega
      refine fits_star_forest_9 hWcard hWIJ (hdis12.mono_left (Finset.erase_subset _ _))
        (fun a ha b hb => hI1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)) hI2
        (fun v hv u1 hu1 u2 hu2 => hnohub v hv u1 (Finset.mem_of_mem_erase hu1) u2 (Finset.mem_of_mem_erase hu2))
        S hSI' ?_ hScard_le3 (fun u hu => hdegU u (hSI1 hu)) ?_ ?_
      · intro u hu v hv huv
        exact Finset.mem_filter.mpr ⟨hu, Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩⟩⟩
      · intro u1 hu1 u2 hu2 hne
        have hsub : {u1, u2} ⊆ S := Finset.insert_subset_iff.mpr ⟨hu1, Finset.singleton_subset_iff.mpr hu2⟩
        have hle := Finset.sum_le_sum_of_subset (f := fun u => (I2.filter (C.Adj u)).card + 1) hsub
        rw [Finset.sum_pair hne] at hle
        have h1max := hmax u1 (hSI1 hu1)
        have h2max := hmax u2 (hSI1 hu2)
        omega
      · intro hS3
        have hsum_l : (∑ u ∈ S, (I2.filter (C.Adj u)).card) ≤ 4 := by
          have h1 : (∑ u ∈ S, ((I2.filter (C.Adj u)).card + 1)) =
              (∑ u ∈ S, (I2.filter (C.Adj u)).card) + S.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          omega
        constructor
        · intro u hu
          have hrem : 2 ≤ ∑ v ∈ S.erase u, (I2.filter (C.Adj v)).card := by
            calc 2 = ∑ _v ∈ S.erase u, 1 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem hu, hS3, smul_eq_mul, mul_one]
              _ ≤ ∑ v ∈ S.erase u, (I2.filter (C.Adj v)).card := Finset.sum_le_sum fun v hv =>
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
          have hsplit := Finset.add_sum_erase S (fun v => (I2.filter (C.Adj v)).card) hu
          omega
        · intro u1 hu1 u2 hu2 hne
          have hsub : {u1, u2} ⊆ S := Finset.insert_subset_iff.mpr ⟨hu1, Finset.singleton_subset_iff.mpr hu2⟩
          obtain ⟨u3, hu3⟩ : ∃ u3 ∈ S, u3 ≠ u1 ∧ u3 ≠ u2 := by
            have hne3 : (S \ {u1, u2}).Nonempty := by
              rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, Finset.card_pair hne, hS3]
              decide
            obtain ⟨u3, hu3⟩ := hne3
            obtain ⟨hu3S, hu3n⟩ := Finset.mem_sdiff.mp hu3
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu3n
            exact ⟨u3, hu3S, hu3n.1, hu3n.2⟩
          have hsub3 : {u1, u2, u3} ⊆ S := Finset.insert_subset_iff.mpr
            ⟨hu1, Finset.insert_subset_iff.mpr ⟨hu2, Finset.singleton_subset_iff.mpr hu3.1⟩⟩
          have hle3 := Finset.sum_le_sum_of_subset (f := fun v => (I2.filter (C.Adj v)).card) hsub3
          rw [Finset.sum_insert (by simp [hne, hu3.2.1.symm]), Finset.sum_pair hu3.2.2.symm] at hle3
          have hu3ge : 1 ≤ (I2.filter (C.Adj u3)).card := (Finset.mem_filter.mp hu3.1).2
          omega
  · -- Case 2: hub y in I2 exists; every v in I2.erase y has degree <= 1 in U.
    have hI2pos : 1 ≤ I2.card := Finset.card_pos.mpr ⟨y, hyI2⟩
    have hJcard : I1.card + (I2.erase y).card = 9 := by rw [Finset.card_erase_of_mem hyI2]; omega
    let Spos := I1.filter (fun u => 1 ≤ ((I2.erase y).filter (C.Adj u)).card)
    have hSposI1 : Spos ⊆ I1 := Finset.filter_subset _ _
    have hsum_pos := sum_leaves_le hSposI1 hJdeg
    have hsum_plus : (∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1)) ≤ 9 := by
      have h1 : (∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1)) =
          (∑ u ∈ Spos, ((I2.erase y).filter (C.Adj u)).card) + Spos.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hScard_le := Finset.card_le_card hSposI1
      omega
    have hSpos_le4 : Spos.card ≤ 4 := by
      have h2 : 2 * Spos.card ≤ ∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1) := by
        calc 2 * Spos.card = ∑ _u ∈ Spos, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1) := Finset.sum_le_sum fun u hu => by
            have := (Finset.mem_filter.mp hu).2; omega
      omega
    have hl_le4 (u : Fin 17) (hu : u ∈ I1) : ((I2.erase y).filter (C.Adj u)).card ≤ 4 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset y I2))).trans (hdegU u hu)
    let Wy := (Aᶜ : Finset (Fin 17)).erase y
    have hWycard : Wy.card = 9 := by
      rw [Finset.card_erase_of_mem (by rw [hU]; exact Finset.mem_union_right _ hyI2), hUcard]
    have hWyIJ : Wy = I1 ∪ I2.erase y := by
      ext v
      simp only [Wy, hU, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨hne, h⟩
      · rintro (h | ⟨hne, h⟩)
        · exact ⟨fun heq => Finset.disjoint_left.mp hdis12 h (heq ▸ hyI2), Or.inl h⟩
        · exact ⟨hne, Or.inr h⟩
    have hSpos_all : ∀ u ∈ I1, ∀ v ∈ I2.erase y, C.Adj u v → u ∈ Spos := fun u hu v hv huv =>
      Finset.mem_filter.mpr ⟨hu, Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩⟩⟩
    by_cases hgood_y : Spos.card ≤ 3 ∧
        (∀ u1 ∈ Spos, ∀ u2 ∈ Spos, u1 ≠ u2 →
          (((I2.erase y).filter (C.Adj u1)).card ≤ 3 ∧ ((I2.erase y).filter (C.Adj u2)).card ≤ 1) ∨
          (((I2.erase y).filter (C.Adj u2)).card ≤ 3 ∧ ((I2.erase y).filter (C.Adj u1)).card ≤ 1) ∨
          (((I2.erase y).filter (C.Adj u1)).card ≤ 2 ∧ ((I2.erase y).filter (C.Adj u2)).card ≤ 2)) ∧
        (Spos.card = 3 → (∀ u ∈ Spos, ((I2.erase y).filter (C.Adj u)).card ≤ 2) ∧
          ∀ u1 ∈ Spos, ∀ u2 ∈ Spos, u1 ≠ u2 →
            ((I2.erase y).filter (C.Adj u1)).card ≤ 1 ∨ ((I2.erase y).filter (C.Adj u2)).card ≤ 1)
    · exact fits_star_forest_9 hWycard hWyIJ (hdis12.mono_right (Finset.erase_subset _ _))
        hI1 (fun a ha b hb => hI2 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb))
        hJdeg Spos hSposI1 hSpos_all hgood_y.1 (fun u hu => hl_le4 u (hSposI1 hu))
        hgood_y.2.1 hgood_y.2.2
    · have hSpos_ne : Spos.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hgood_y
        simp [h]
      obtain ⟨c₁, hc₁S, hmax⟩ := Finset.exists_max_image Spos (fun u => ((I2.erase y).filter (C.Adj u)).card) hSpos_ne
      have hc₁I1 : c₁ ∈ I1 := hSposI1 hc₁S
      let Wc := (Aᶜ : Finset (Fin 17)).erase c₁
      have hWccard : Wc.card = 9 := by
        rw [Finset.card_erase_of_mem (by rw [hU]; exact Finset.mem_union_left _ hc₁I1), hUcard]
      let Ic := I1.erase c₁
      have hWcIJ : Wc = Ic ∪ I2 := by
        ext v
        simp only [Wc, Ic, hU, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, h | h⟩
          · exact Or.inl ⟨hne, h⟩
          · exact Or.inr h
        · rintro (⟨hne, h⟩ | h)
          · exact ⟨hne, Or.inl h⟩
          · exact ⟨fun heq => Finset.disjoint_left.mp hdis12 hc₁I1 (heq ▸ h), Or.inr h⟩
      let Sc := Ic.filter (fun u => C.Adj u y ∨ 1 ≤ ((I2.erase y).filter (C.Adj u)).card)
      have hScIc : Sc ⊆ Ic := Finset.filter_subset _ _
      have hSc_all : ∀ u ∈ Ic, ∀ v ∈ I2, C.Adj u v → u ∈ Sc := by
        intro u hu v hv huv
        refine Finset.mem_filter.mpr ⟨hu, ?_⟩
        by_cases hvy : v = y
        · exact Or.inl (hvy ▸ huv)
        · exact Or.inr (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvy, hv⟩, huv⟩⟩)
      have hrem_card : (I1 \ Spos).card ≤ 9 - ∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1) := by
        have h1 : (∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1)) =
            (∑ u ∈ Spos, ((I2.erase y).filter (C.Adj u)).card) + Spos.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        have h2 := Finset.card_sdiff_of_subset hSposI1
        omega
      have hSc_le_rem : Sc.card ≤ (Spos.card - 1) + (I1 \ Spos).card := by
        have hsub : Sc ⊆ Spos.erase c₁ ∪ (I1 \ Spos) := by
          intro u hu
          have huIc := hScIc hu
          by_cases huS : u ∈ Spos
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase huIc, huS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase huIc, huS⟩)
        have hle := Finset.card_le_card hsub
        have hu := Finset.card_union_le (Spos.erase c₁) (I1 \ Spos)
        rw [Finset.card_erase_of_mem hc₁S] at hu
        omega
      have hSc_lzero (u : Fin 17) (hu : u ∈ Sc) (huS : u ∉ Spos) :
          ((I2.erase y).filter (C.Adj u)).card = 0 := by
        by_contra hne
        exact huS (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hScIc hu), by omega⟩)
      have hSpos_ge2 : 2 ≤ Spos.card := by
        by_contra! hlt
        apply hgood_y
        refine ⟨by omega, fun u1 hu1 u2 hu2 hne => ?_, fun h3 => by omega⟩
        exact (hne (Finset.card_le_one.mp (by omega) u1 hu1 u2 hu2)).elim
      by_cases hS2 : Spos.card = 2
      · obtain ⟨c₂, hc₂S, hne12⟩ : ∃ c₂ ∈ Spos, c₂ ≠ c₁ := by
          have : (Spos.erase c₁).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hc₁S, hS2]; decide
          obtain ⟨c₂, hc₂⟩ := this
          exact ⟨c₂, Finset.mem_of_mem_erase hc₂, Finset.ne_of_mem_erase hc₂⟩
        have hSpos_eq : Spos = {c₁, c₂} :=
          (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hc₁S, Finset.singleton_subset_iff.mpr hc₂S⟩)
            (by rw [Finset.card_pair hne12.symm, hS2])).symm
        have hsum2 : ∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1) =
            ((I2.erase y).filter (C.Adj c₁)).card + ((I2.erase y).filter (C.Adj c₂)).card + 2 := by
          rw [hSpos_eq, Finset.sum_pair hne12.symm]; omega
        have h12ge : ((I2.erase y).filter (C.Adj c₂)).card ≤ ((I2.erase y).filter (C.Adj c₁)).card :=
          hmax c₂ hc₂S
        have hc₂pos : 1 ≤ ((I2.erase y).filter (C.Adj c₂)).card := (Finset.mem_filter.mp hc₂S).2
        have hsum_ge5 : 5 ≤ ((I2.erase y).filter (C.Adj c₁)).card + ((I2.erase y).filter (C.Adj c₂)).card := by
          by_contra! hlt
          apply hgood_y
          refine ⟨by omega, fun u1 hu1 u2 hu2 hne => ?_, fun h3 => by omega⟩
          rw [hSpos_eq, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
          rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
          · exact (hne (h1.trans h2.symm)).elim
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
          · exact (hne (h1.trans h2.symm)).elim
        have hSc_le3 : Sc.card ≤ 3 := by omega
        apply fits_one_hub_9 hWccard hWcIJ (hdis12.mono_left (Finset.erase_subset _ _))
          (fun a ha b hb => hI1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)) hI2
          hyI2 (fun v hv u1 hu1 u2 hu2 => hJdeg v hv u1 (Finset.mem_of_mem_erase hu1) u2 (Finset.mem_of_mem_erase hu2))
          Sc hScIc hSc_all hSc_le3
        have hSce : ∀ u ∈ Sc, u ≠ c₂ → ((I2.erase y).filter (C.Adj u)).card = 0 := fun u hu hne => by
          apply hSc_lzero u hu
          intro huS
          rw [hSpos_eq, Finset.mem_insert, Finset.mem_singleton] at huS
          rcases huS with h1 | h2
          · have hm : u ∈ I1.erase c₁ := hScIc hu
            exact Finset.notMem_erase c₁ I1 (h1 ▸ hm)
          · exact hne h2
        by_cases hc₂_le2 : ((I2.erase y).filter (C.Adj c₂)).card ≤ 2
        · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
          · intro u hu
            by_cases h : u = c₂
            · exact h ▸ hc₂_le2
            · have := hSce u hu h; omega
          · intro u1 hu1 u2 hu2 hne
            by_cases h1 : u1 = c₂
            · have := hSce u2 hu2 (by intro h2; exact hne (h1.trans h2.symm)); right; omega
            · have := hSce u1 hu1 h1; left; omega
          · intro h3
            obtain ⟨u, hu, huc₂⟩ : ∃ u ∈ Sc, u ≠ c₂ := by
              have : (Sc.erase c₂).Nonempty := by
                rw [← Finset.card_pos]
                by_cases hm : c₂ ∈ Sc
                · rw [Finset.card_erase_of_mem hm, h3]; decide
                · rw [Finset.erase_eq_of_notMem hm, h3]; decide
              obtain ⟨u, hu⟩ := this
              exact ⟨u, Finset.mem_of_mem_erase hu, Finset.ne_of_mem_erase hu⟩
            exact ⟨u, hu, hSce u hu huc₂⟩
        · have hc₂3 : ((I2.erase y).filter (C.Adj c₂)).card = 3 := by have := hl_le4 c₁ hc₁I1; omega
          have hSc_le2 : Sc.card ≤ 2 := by omega
          refine Or.inr (Or.inl ⟨hSc_le2, ?_, ?_⟩)
          · intro u hu
            by_cases h : u = c₂
            · rw [h]; omega
            · have := hSce u hu h; omega
          · intro u1 hu1 u2 hu2 hne
            by_cases h1 : u1 = c₂
            · right; exact hSce u2 hu2 (by intro h2; exact hne (h1.trans h2.symm))
            · left; exact hSce u1 hu1 h1
      · by_cases hS3 : Spos.card = 3
        · have hS1ne : (Spos.erase c₁).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hc₁S, hS3]; decide
          obtain ⟨c₂, hc₂e, hmax2⟩ := Finset.exists_max_image (Spos.erase c₁)
            (fun u => ((I2.erase y).filter (C.Adj u)).card) hS1ne
          have hne12 : c₂ ≠ c₁ := Finset.ne_of_mem_erase hc₂e
          have hc₂S : c₂ ∈ Spos := Finset.mem_of_mem_erase hc₂e
          have hS2ne : ((Spos.erase c₁).erase c₂).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hc₂e, Finset.card_erase_of_mem hc₁S, hS3]
            decide
          obtain ⟨c₃, hc₃e⟩ := hS2ne
          have hne23 : c₃ ≠ c₂ := Finset.ne_of_mem_erase hc₃e
          have hne13 : c₃ ≠ c₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc₃e)
          have hc₃S : c₃ ∈ Spos := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₃e)
          have hSpos_eq : Spos = {c₁, c₂, c₃} :=
            (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hc₁S, Finset.insert_subset_iff.mpr
                ⟨hc₂S, Finset.singleton_subset_iff.mpr hc₃S⟩⟩)
              (by rw [Finset.card_insert_of_notMem (by simp [hne12.symm, hne13.symm]),
                    Finset.card_pair hne23.symm, hS3])).symm
          have hsum3 : ∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1) =
              ((I2.erase y).filter (C.Adj c₁)).card + ((I2.erase y).filter (C.Adj c₂)).card +
                ((I2.erase y).filter (C.Adj c₃)).card + 3 := by
            rw [hSpos_eq, Finset.sum_insert (by simp [hne12.symm, hne13.symm]),
              Finset.sum_pair hne23.symm]
            omega
          have h12 : ((I2.erase y).filter (C.Adj c₂)).card ≤ ((I2.erase y).filter (C.Adj c₁)).card :=
            hmax c₂ hc₂S
          have h23 : ((I2.erase y).filter (C.Adj c₃)).card ≤ ((I2.erase y).filter (C.Adj c₂)).card :=
            hmax2 c₃ (Finset.mem_of_mem_erase hc₃e)
          have h3pos : 1 ≤ ((I2.erase y).filter (C.Adj c₃)).card := (Finset.mem_filter.mp hc₃S).2
          by_cases h222 : ((I2.erase y).filter (C.Adj c₁)).card = 2 ∧
              ((I2.erase y).filter (C.Adj c₂)).card = 2 ∧
              ((I2.erase y).filter (C.Adj c₃)).card = 2
          · have hI1_eq : I1 = Spos :=
              (Finset.eq_of_subset_of_card_le hSposI1 (by
                have : (I1 \ Spos).card = 0 := by omega
                have := Finset.card_sdiff_of_subset hSposI1; omega)).symm
            have hI2card : I2.card = 7 := by rw [hI1_eq, hS3] at hI12card; omega
            by_contra hfail
            have hge3_I2 := contacts_ge_three ht height hfail hI2card hI2
            have hdeg3 (u : Fin 17) (hu : u ∈ I1) : 3 ≤ (I2.filter (C.Adj u)).card :=
              hge3_I2 u (fun h => Finset.disjoint_left.mp hdis12 hu h)
            have h1I1 : c₁ ∈ I1 := hSposI1 hc₁S
            have h2I1 : c₂ ∈ I1 := hSposI1 hc₂S
            have h3I1 : c₃ ∈ I1 := hSposI1 hc₃S
            obtain ⟨a, haA, ha1, ha2, ha3⟩ := hno3 c₁ c₂ c₃ h1I1 h2I1 h3I1
              hne12.symm hne13.symm hne23.symm
              (by have := hdeg3 c₁ h1I1; omega)
              (by have := hdeg3 c₂ h2I1; omega)
              (by have := hdeg3 c₃ h3I1; omega)
            have haI2 : a ∉ I2 := fun h => by
              have : a ∈ (Aᶜ : Finset (Fin 17)) := by rw [hU]; exact Finset.mem_union_right _ h
              exact (Finset.mem_compl.mp this) haA
            have hy_adj : C.Adj c₁ y := by
              by_contra hny
              have hEq : I2.filter (C.Adj c₁) = (I2.erase y).filter (C.Adj c₁) := by
                ext v; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨hv, h⟩ => ⟨⟨fun he => hny (he ▸ h), hv⟩, h⟩, fun ⟨⟨_, hv⟩, h⟩ => ⟨hv, h⟩⟩
              have := hdeg3 c₁ h1I1
              rw [hEq] at this
              omega
            have hJ_cover : I2.erase y = Spos.biUnion (fun u => (I2.erase y).filter (C.Adj u)) := by
              symm
              apply Finset.eq_of_subset_of_card_le
                (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
              have hdis : (Spos : Set (Fin 17)).PairwiseDisjoint (fun u => (I2.erase y).filter (C.Adj u)) := by
                intro u1 hu1 u2 hu2 hne
                refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
                exact hne (hJdeg v (Finset.mem_filter.mp hv1).1 u1 (hSposI1 hu1) u2 (hSposI1 hu2)
                  (Finset.mem_filter.mp hv1).2.symm (Finset.mem_filter.mp hv2).2.symm)
              rw [Finset.card_biUnion hdis]
              have hJ6 : (I2.erase y).card = 6 := by rw [Finset.card_erase_of_mem hyI2, hI2card]
              have : (∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1)) =
                  (∑ u ∈ Spos, ((I2.erase y).filter (C.Adj u)).card) + Spos.card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
              omega
            apply height (insert a I2) (by rw [Finset.card_insert_of_notMem haI2, hI2card])
            have hnaI2 : ∀ v ∈ I2, ¬ C.Adj a v := by
              intro v hv hav
              by_cases hvy : v = y
              · subst hvy
                exact C.isIndepSet_neighborSet_of_triangleFree ht c₁ ha1.symm hy_adj hav.ne hav
              · have hvJ : v ∈ I2.erase y := Finset.mem_erase.mpr ⟨hvy, hv⟩
                rw [hJ_cover, Finset.mem_biUnion] at hvJ
                obtain ⟨u, huS, huv⟩ := hvJ
                have huv' := (Finset.mem_filter.mp huv).2
                rw [hSpos_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huS
                rcases huS with h1 | h2 | h3
                · rw [h1] at huv'
                  exact C.isIndepSet_neighborSet_of_triangleFree ht c₁ ha1.symm huv' hav.ne hav
                · rw [h2] at huv'
                  exact C.isIndepSet_neighborSet_of_triangleFree ht c₂ ha2.symm huv' hav.ne hav
                · rw [h3] at huv'
                  exact C.isIndepSet_neighborSet_of_triangleFree ht c₃ ha3.symm huv' hav.ne hav
            intro v1 hv1 v2 hv2 hne hadj
            change v1 ∈ insert a I2 at hv1
            change v2 ∈ insert a I2 at hv2
            rw [Finset.mem_insert] at hv1 hv2
            rcases hv1 with rfl | hv1 <;> rcases hv2 with rfl | hv2
            · exact hne rfl
            · exact hnaI2 v2 hv2 hadj
            · exact hnaI2 v1 hv1 hadj.symm
            · exact hI2 hv1 hv2 hne hadj
          · have hsum_ge5 : 5 ≤ ((I2.erase y).filter (C.Adj c₁)).card +
                ((I2.erase y).filter (C.Adj c₂)).card + ((I2.erase y).filter (C.Adj c₃)).card := by
              by_contra! hlt
              apply hgood_y
              refine ⟨by omega, fun u1 hu1 u2 hu2 hne => ?_, fun _ => ⟨fun u hu => ?_, fun u1 hu1 u2 hu2 hne => ?_⟩⟩
              · rw [hSpos_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
                rcases hu1 with h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2 <;>
                  first | exact (hne (h1.trans h2.symm)).elim | (rw [h1, h2]; omega)
              · rw [hSpos_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with h | h | h <;> (rw [h]; omega)
              · rw [hSpos_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
                rcases hu1 with h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2 <;>
                  first | exact (hne (h1.trans h2.symm)).elim | (rw [h1, h2]; omega)
            have hSc_le3 : Sc.card ≤ 3 := by omega
            have hc₂_le2 : ((I2.erase y).filter (C.Adj c₂)).card ≤ 2 := by omega
            have hc₃_le1 : ((I2.erase y).filter (C.Adj c₃)).card ≤ 1 := by omega
            have hSce : ∀ u ∈ Sc, u ≠ c₂ → u ≠ c₃ → ((I2.erase y).filter (C.Adj u)).card = 0 :=
              fun u hu hn2 hn3 => by
                apply hSc_lzero u hu
                intro huS
                rw [hSpos_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at huS
                rcases huS with h1 | h2 | h3
                · have hm : u ∈ I1.erase c₁ := hScIc hu
                  exact Finset.notMem_erase c₁ I1 (h1 ▸ hm)
                · exact hn2 h2
                · exact hn3 h3
            apply fits_one_hub_9 hWccard hWcIJ (hdis12.mono_left (Finset.erase_subset _ _))
              (fun a ha b hb => hI1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)) hI2
              hyI2 (fun v hv u1 hu1 u2 hu2 => hJdeg v hv u1 (Finset.mem_of_mem_erase hu1) u2 (Finset.mem_of_mem_erase hu2))
              Sc hScIc hSc_all hSc_le3
            refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
            · intro u hu
              by_cases h2 : u = c₂
              · exact h2 ▸ hc₂_le2
              · by_cases h3 : u = c₃
                · rw [h3]; omega
                · have := hSce u hu h2 h3; omega
            · intro u1 hu1 u2 hu2 hne
              by_cases h1 : u1 = c₂
              · right
                by_cases h2 : u2 = c₃
                · exact h2 ▸ hc₃_le1
                · have := hSce u2 hu2 (by intro he; exact hne (h1.trans he.symm)) h2; omega
              · left
                by_cases h1' : u1 = c₃
                · exact h1' ▸ hc₃_le1
                · have := hSce u1 hu1 h1 h1'; omega
            · intro hSc3
              obtain ⟨u, hu, hn2, hn3⟩ : ∃ u ∈ Sc, u ≠ c₂ ∧ u ≠ c₃ := by
                have hne : (Sc \ {c₂, c₃}).Nonempty := by
                  rw [← Finset.card_pos]
                  have hle := Finset.card_sdiff_add_card_inter Sc {c₂, c₃}
                  have hi : (Sc ∩ {c₂, c₃}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans
                    (Finset.card_pair hne23.symm).le
                  omega
                obtain ⟨u, hu⟩ := hne
                obtain ⟨huS, hun⟩ := Finset.mem_sdiff.mp hu
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun
                exact ⟨u, huS, hun.1, hun.2⟩
              exact ⟨u, hu, hSce u hu hn2 hn3⟩
        · have hS4 : Spos.card = 4 := by omega
          have hsum_l_le5 : (∑ u ∈ Spos, ((I2.erase y).filter (C.Adj u)).card) ≤ 5 := by
            have h1 : (∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1)) =
                (∑ u ∈ Spos, ((I2.erase y).filter (C.Adj u)).card) + Spos.card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            omega
          have hl_rest_le1 : ∀ u ∈ Spos.erase c₁, ((I2.erase y).filter (C.Adj u)).card ≤ 1 := by
            intro u hu
            have huS := Finset.mem_of_mem_erase hu
            have hrem : 2 ≤ ∑ v ∈ (Spos.erase c₁).erase u, ((I2.erase y).filter (C.Adj v)).card := by
              calc 2 = ∑ _v ∈ (Spos.erase c₁).erase u, 1 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hc₁S,
                      hS4, smul_eq_mul, mul_one]
                _ ≤ ∑ v ∈ (Spos.erase c₁).erase u, ((I2.erase y).filter (C.Adj v)).card :=
                  Finset.sum_le_sum fun v hv =>
                    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))).2
            have hs1 := Finset.add_sum_erase Spos (fun v => ((I2.erase y).filter (C.Adj v)).card) hc₁S
            have hs2 := Finset.add_sum_erase (Spos.erase c₁) (fun v => ((I2.erase y).filter (C.Adj v)).card) hu
            have hm := hmax u huS
            omega
          by_cases hleaf_y : ∃ v₀ ∈ I1 \ Spos, C.Adj v₀ y
          · obtain ⟨v₀, hv₀diff, hv₀y⟩ := hleaf_y
            have hv₀I1 := (Finset.mem_sdiff.mp hv₀diff).1
            have hv₀nS := (Finset.mem_sdiff.mp hv₀diff).2
            have hl1_eq1 : ((I2.erase y).filter (C.Adj c₁)).card = 1 := by
              have hpos : 1 ≤ ((I2.erase y).filter (C.Adj c₁)).card := (Finset.mem_filter.mp hc₁S).2
              have hrem : 3 ≤ ∑ v ∈ Spos.erase c₁, ((I2.erase y).filter (C.Adj v)).card := by
                calc 3 = ∑ _v ∈ Spos.erase c₁, 1 := by
                      rw [Finset.sum_const, Finset.card_erase_of_mem hc₁S, hS4, smul_eq_mul, mul_one]
                  _ ≤ ∑ v ∈ Spos.erase c₁, ((I2.erase y).filter (C.Adj v)).card :=
                    Finset.sum_le_sum fun v hv =>
                      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
              have hs1 := Finset.add_sum_erase Spos (fun v => ((I2.erase y).filter (C.Adj v)).card) hc₁S
              have h1pos : 1 ≤ (I1 \ Spos).card := Finset.card_pos.mpr ⟨v₀, hv₀diff⟩
              have hsum1 : (∑ u ∈ Spos, (((I2.erase y).filter (C.Adj u)).card + 1)) =
                  (∑ u ∈ Spos, ((I2.erase y).filter (C.Adj u)).card) + Spos.card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
              omega
            have hl_all1 : ∀ u ∈ I1, ((I2.erase y).filter (C.Adj u)).card ≤ 1 := fun u hu => by
              by_cases huS : u ∈ Spos
              · have := hmax u huS; omega
              · by_contra! hgt
                exact huS (Finset.mem_filter.mpr ⟨hu, by omega⟩)
            have hyA : y ∉ A := Finset.mem_compl.mp (by rw [hU]; exact Finset.mem_union_right _ hyI2)
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have := hge3 y hyA; omega : 0 < (contacts C A y).card)
            have haA := (mem_contacts.mp ha).1
            have hay := (mem_contacts.mp ha).2
            have haWy : a ∉ Wy := fun h => (Finset.mem_compl.mp (Finset.mem_of_mem_erase h)) haA
            have hv₀Wy : v₀ ∈ Wy := by rw [hWyIJ]; exact Finset.mem_union_left _ hv₀I1
            have hnav₀ : ¬ C.Adj a v₀ := fun h =>
              C.isIndepSet_neighborSet_of_triangleFree ht y hay hv₀y.symm h.ne h
            have hiso : ∀ w ∈ Wy, ¬ C.Adj v₀ w := by
              intro w hw hvw
              rw [hWyIJ, Finset.mem_union] at hw
              rcases hw with hw | hw
              · exact hI1 hv₀I1 hw hvw.ne hvw
              · exact hv₀nS (Finset.mem_filter.mpr ⟨hv₀I1, Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hvw⟩⟩⟩)
            apply fits_of_matching_with_nonadj_iso ht hWycard _ hv₀Wy haWy hiso hnav₀
            intro x hx v1 hv1 v2 hv2 hx1 hx2
            rw [hWyIJ, Finset.mem_union] at hx hv1 hv2
            rcases hx with hx | hx
            · have hv1' : v1 ∈ I2.erase y := by rcases hv1 with h | h; exact (hI1 hx h hx1.ne hx1).elim; exact h
              have hv2' : v2 ∈ I2.erase y := by rcases hv2 with h | h; exact (hI1 hx h hx2.ne hx2).elim; exact h
              exact Finset.card_le_one.mp (hl_all1 x hx)
                v1 (Finset.mem_filter.mpr ⟨hv1', hx1⟩) v2 (Finset.mem_filter.mpr ⟨hv2', hx2⟩)
            · have hv1' : v1 ∈ I1 := by
                rcases hv1 with h | h; exact h
                exact (hI2 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase h) hx1.ne hx1).elim
              have hv2' : v2 ∈ I1 := by
                rcases hv2 with h | h; exact h
                exact (hI2 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase h) hx2.ne hx2).elim
              exact hJdeg x hx v1 hv1' v2 hv2' hx1 hx2
          · push Not at hleaf_y
            have hSc_sub : Sc ⊆ Spos.erase c₁ := by
              intro u hu
              have huIc := hScIc hu
              have hne := Finset.ne_of_mem_erase huIc
              have huI1 := Finset.mem_of_mem_erase huIc
              refine Finset.mem_erase.mpr ⟨hne, ?_⟩
              rcases (Finset.mem_filter.mp hu).2 with huy | hlpos
              · by_contra hunS
                exact hleaf_y u (Finset.mem_sdiff.mpr ⟨huI1, hunS⟩) huy
              · exact Finset.mem_filter.mpr ⟨huI1, hlpos⟩
            have hSc_le3 : Sc.card ≤ 3 := (Finset.card_le_card hSc_sub).trans
              (by rw [Finset.card_erase_of_mem hc₁S, hS4])
            apply fits_one_hub_9 hWccard hWcIJ (hdis12.mono_left (Finset.erase_subset _ _))
              (fun a ha b hb => hI1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)) hI2
              hyI2 (fun v hv u1 hu1 u2 hu2 => hJdeg v hv u1 (Finset.mem_of_mem_erase hu1) u2 (Finset.mem_of_mem_erase hu2))
              Sc hScIc hSc_all hSc_le3
            exact Or.inl fun u hu => hl_rest_le1 u (hSc_sub hu)

/-- Sunflower of three degree-at-least-two vertices in U sharing a two-element core in A forces Fits C. -/
private theorem fits_of_sunflower_three {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    (height : ∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17)))
    {A : Finset (Fin 17)} (hA : A.card = 7) (hind : C.IsIndepSet (A : Set (Fin 17)))
    (hfail : ¬ Fits C)
    (hge3 : ∀ v ∉ A, 3 ≤ (contacts C A v).card)
    (hdeg4 : ∀ v ∉ A, 4 ≤ (contacts C A v).card →
      ∀ u1 ∉ A, ∀ u2 ∉ A, C.Adj v u1 → C.Adj v u2 → u1 = u2)
    {x1 x2 x3 : Fin 17}
    (hx1 : x1 ∉ A) (hx2 : x2 ∉ A) (hx3 : x3 ∉ A)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hd1 : 2 ≤ (Aᶜ.filter (C.Adj x1)).card)
    (hd2 : 2 ≤ (Aᶜ.filter (C.Adj x2)).card)
    (hd3 : 2 ≤ (Aᶜ.filter (C.Adj x3)).card)
    (hc1 : (contacts C A x1).card = 3)
    (hc2 : (contacts C A x2).card = 3)
    (hc3 : (contacts C A x3).card = 3)
    (hcore : (contacts C A x1 ∩ contacts C A x2).card = 2)
    (hsub3 : contacts C A x1 ∩ contacts C A x2 ⊆ contacts C A x3)
    (hnd12 : contacts C A x1 ≠ contacts C A x2)
    (hnd13 : contacts C A x1 ≠ contacts C A x3)
    (hnd23 : contacts C A x2 ≠ contacts C A x3) : False := by
  have hUcard : (Aᶜ : Finset (Fin 17)).card = 10 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  let CQ := contacts C A x1 ∩ contacts C A x2
  have hpriv {x : Fin 17} (hcx : (contacts C A x).card = 3) (hCQ : CQ ⊆ contacts C A x) :
      ∃ a ∈ contacts C A x, a ∉ CQ ∧ contacts C A x = insert a CQ := by
    have hcard : (contacts C A x \ CQ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hCQ, hcx, hcore]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have ham : a ∈ contacts C A x \ CQ := by rw [ha]; exact Finset.mem_singleton_self a
    obtain ⟨haN, haC⟩ := Finset.mem_sdiff.mp ham
    refine ⟨a, haN, haC, ?_⟩
    ext z
    simp only [Finset.mem_insert]
    constructor
    · intro hz
      by_cases hzC : z ∈ CQ
      · exact Or.inr hzC
      · have : z ∈ contacts C A x \ CQ := Finset.mem_sdiff.mpr ⟨hz, hzC⟩
        rw [ha, Finset.mem_singleton] at this
        exact Or.inl this
    · rintro (rfl | hz)
      · exact haN
      · exact hCQ hz
  obtain ⟨a1, ha1N, ha1C, hNx1⟩ := hpriv hc1 Finset.inter_subset_left
  obtain ⟨a2, ha2N, ha2C, hNx2⟩ := hpriv hc2 Finset.inter_subset_right
  obtain ⟨a3, ha3N, ha3C, hNx3⟩ := hpriv hc3 hsub3
  have ha12 : a1 ≠ a2 := fun h => hnd12 (by rw [hNx1, hNx2, h])
  have ha13 : a1 ≠ a3 := fun h => hnd13 (by rw [hNx1, hNx3, h])
  have ha23 : a2 ≠ a3 := fun h => hnd23 (by rw [hNx2, hNx3, h])
  have nbr_ge4 : ∀ {xi xj xk ai aj ak : Fin 17},
      xi ∉ A → xj ∉ A → xk ∉ A →
      2 ≤ (Aᶜ.filter (C.Adj xj)).card → 2 ≤ (Aᶜ.filter (C.Adj xk)).card →
      (contacts C A xi).card = 3 → (contacts C A xj).card = 3 → (contacts C A xk).card = 3 →
      contacts C A xi = insert ai CQ → contacts C A xj = insert aj CQ → contacts C A xk = insert ak CQ →
      ai ≠ aj → ai ≠ ak → aj ≠ ak → aj ∉ CQ → ak ∉ CQ →
      aj ∈ A → ak ∈ A →
      ∀ w ∈ (Aᶜ : Finset (Fin 17)), C.Adj xi w → 4 ≤ (contacts C A w).card := by
    intro xi xj xk ai aj ak hxi hxj hxk hdj hdk hci hcj hck hNi hNj hNk hij hik hjk
      hajC hakC hajA hakA w hwU hxiw
    have hwA : w ∉ A := Finset.mem_compl.mp hwU
    have hw3 := hge3 w hwA
    by_contra! hwlt
    have hwcard : (contacts C A w).card = 3 := by omega
    have hdis_wi : Disjoint (contacts C A w) (contacts C A xi) := (disjoint_contacts ht A hxiw).symm
    have hNw_sub : contacts C A w ⊆ A \ contacts C A xi := fun z hz =>
      Finset.mem_sdiff.mpr ⟨contacts_subset C A w hz, fun h => Finset.disjoint_left.mp hdis_wi hz h⟩
    have hdis_CQ : Disjoint (contacts C A w) CQ := hdis_wi.mono_right (by rw [hNi]; exact Finset.subset_insert _ _)
    have haj_in : aj ∈ A \ contacts C A xi := Finset.mem_sdiff.mpr ⟨hajA, by rw [hNi, Finset.mem_insert]; push Not; exact ⟨hij.symm, hajC⟩⟩
    have hak_in : ak ∈ A \ contacts C A xi := Finset.mem_sdiff.mpr ⟨hakA, by rw [hNi, Finset.mem_insert]; push Not; exact ⟨hik.symm, hakC⟩⟩
    have hcard_diff : (A \ contacts C A xi).card = 4 := by
      rw [Finset.card_sdiff_of_subset (contacts_subset C A xi), hA, hci]
    have haj_or_ak : aj ∈ contacts C A w ∨ ak ∈ contacts C A w := by
      by_contra h
      push Not at h
      have hsub2 : contacts C A w ⊆ ((A \ contacts C A xi).erase aj).erase ak := by
        intro z hz
        refine Finset.mem_erase.mpr ⟨fun he => h.2 (he ▸ hz),
          Finset.mem_erase.mpr ⟨fun he => h.1 (he ▸ hz), hNw_sub hz⟩⟩
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, hak_in⟩),
        Finset.card_erase_of_mem haj_in, hcard_diff] at hle
      omega
    rcases haj_or_ak with haj | hak
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Aᶜ.filter (C.Adj xj)).card)
      have h1 : (contacts C A w ∩ contacts C A xj).card = 1 := by
        have hEq : contacts C A w ∩ contacts C A xj = {aj} := by
          ext z
          simp only [hNj, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hzw, hzj⟩ => hzj.elim id (fun hzC => (Finset.disjoint_left.mp hdis_CQ hzw hzC).elim),
            by rintro rfl; exact ⟨haj, Or.inl rfl⟩⟩
        rw [hEq, Finset.card_singleton]
      have h2 : (contacts C A w \ contacts C A xj).card = 2 := by
        have := Finset.card_sdiff_add_card_inter (contacts C A w) (contacts C A xj); omega
      exact no_2_1_of_deg_ge_two ht hfail hA hind hge3 hxj
        (Finset.mem_compl.mp (Finset.mem_filter.mp hu).1)
        (Finset.mem_compl.mp (Finset.mem_filter.mp hv).1) hwA huv
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hcj h1 h2
    · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Aᶜ.filter (C.Adj xk)).card)
      have h1 : (contacts C A w ∩ contacts C A xk).card = 1 := by
        have hEq : contacts C A w ∩ contacts C A xk = {ak} := by
          ext z
          simp only [hNk, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hzw, hzk⟩ => hzk.elim id (fun hzC => (Finset.disjoint_left.mp hdis_CQ hzw hzC).elim),
            by rintro rfl; exact ⟨hak, Or.inl rfl⟩⟩
        rw [hEq, Finset.card_singleton]
      have h2 : (contacts C A w \ contacts C A xk).card = 2 := by
        have := Finset.card_sdiff_add_card_inter (contacts C A w) (contacts C A xk); omega
      exact no_2_1_of_deg_ge_two ht hfail hA hind hge3 hxk
        (Finset.mem_compl.mp (Finset.mem_filter.mp hu).1)
        (Finset.mem_compl.mp (Finset.mem_filter.mp hv).1) hwA huv
        (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hck h1 h2
  let L1 := Aᶜ.filter (C.Adj x1)
  let L2 := Aᶜ.filter (C.Adj x2)
  let L3 := Aᶜ.filter (C.Adj x3)
  have ha1A : a1 ∈ A := contacts_subset C A x1 ha1N
  have ha2A : a2 ∈ A := contacts_subset C A x2 ha2N
  have ha3A : a3 ∈ A := contacts_subset C A x3 ha3N
  have hL1_ge4 : ∀ w ∈ L1, 4 ≤ (contacts C A w).card := fun w hw =>
    nbr_ge4 hx1 hx2 hx3 hd2 hd3 hc1 hc2 hc3 hNx1 hNx2 hNx3 ha12 ha13 ha23 ha2C ha3C ha2A ha3A
      w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
  have hL2_ge4 : ∀ w ∈ L2, 4 ≤ (contacts C A w).card := fun w hw =>
    nbr_ge4 hx2 hx1 hx3 hd1 hd3 hc2 hc1 hc3 hNx2 hNx1 hNx3 ha12.symm ha23 ha13 ha1C ha3C ha1A ha3A
      w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
  have hL3_ge4 : ∀ w ∈ L3, 4 ≤ (contacts C A w).card := fun w hw =>
    nbr_ge4 hx3 hx1 hx2 hd1 hd2 hc3 hc1 hc2 hNx3 hNx1 hNx2 ha13.symm ha23.symm ha12 ha1C ha2C ha1A ha2A
      w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
  have hL1_uniq : ∀ w ∈ L1, ∀ z ∈ (Aᶜ : Finset (Fin 17)), C.Adj w z → z = x1 := fun w hw z hz h =>
    hdeg4 w (Finset.mem_compl.mp (Finset.mem_filter.mp hw).1) (hL1_ge4 w hw)
      z (Finset.mem_compl.mp hz) x1 hx1 h (Finset.mem_filter.mp hw).2.symm
  have hL2_uniq : ∀ w ∈ L2, ∀ z ∈ (Aᶜ : Finset (Fin 17)), C.Adj w z → z = x2 := fun w hw z hz h =>
    hdeg4 w (Finset.mem_compl.mp (Finset.mem_filter.mp hw).1) (hL2_ge4 w hw)
      z (Finset.mem_compl.mp hz) x2 hx2 h (Finset.mem_filter.mp hw).2.symm
  have hL3_uniq : ∀ w ∈ L3, ∀ z ∈ (Aᶜ : Finset (Fin 17)), C.Adj w z → z = x3 := fun w hw z hz h =>
    hdeg4 w (Finset.mem_compl.mp (Finset.mem_filter.mp hw).1) (hL3_ge4 w hw)
      z (Finset.mem_compl.mp hz) x3 hx3 h (Finset.mem_filter.mp hw).2.symm
  have hdL12 : Disjoint L1 L2 := Finset.disjoint_left.mpr fun w h1 h2 =>
    h12 (hL2_uniq w h2 x1 (Finset.mem_compl.mpr hx1) (Finset.mem_filter.mp h1).2.symm)
  have hdL13 : Disjoint L1 L3 := Finset.disjoint_left.mpr fun w h1 h3 =>
    h13 (hL3_uniq w h3 x1 (Finset.mem_compl.mpr hx1) (Finset.mem_filter.mp h1).2.symm)
  have hdL23 : Disjoint L2 L3 := Finset.disjoint_left.mpr fun w h2 h3 =>
    h23 (hL3_uniq w h3 x2 (Finset.mem_compl.mpr hx2) (Finset.mem_filter.mp h2).2.symm)
  let L := L1 ∪ L2 ∪ L3
  have hLcard : L.card = L1.card + L2.card + L3.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdL13, hdL23⟩),
      Finset.card_union_of_disjoint hdL12]
  have hLx : ∀ w ∈ L, w ≠ x1 ∧ w ≠ x2 ∧ w ≠ x3 := by
    intro w hw
    have hw4 : 4 ≤ (contacts C A w).card := by
      rw [Finset.mem_union, Finset.mem_union] at hw
      rcases hw with (h | h) | h
      · exact hL1_ge4 w h
      · exact hL2_ge4 w h
      · exact hL3_ge4 w h
    exact ⟨fun h => by rw [h] at hw4; omega, fun h => by rw [h] at hw4; omega, fun h => by rw [h] at hw4; omega⟩
  have hLsubU : L ⊆ Aᶜ :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  let X3 : Finset (Fin 17) := {x1, x2, x3}
  have hX3card : X3.card = 3 := by
    have hnot : x1 ∉ ({x2, x3} : Finset (Fin 17)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h23]
  have hdisX : Disjoint L X3 := Finset.disjoint_right.mpr fun w hw hwL => by
    simp only [X3, Finset.mem_insert, Finset.mem_singleton] at hw
    have hne := hLx w hwL
    rcases hw with rfl | rfl | rfl
    · exact hne.1 rfl
    · exact hne.2.1 rfl
    · exact hne.2.2 rfl
  have hLXsubU : L ∪ X3 ⊆ Aᶜ := Finset.union_subset hLsubU
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_compl.mpr hx1,
      Finset.insert_subset_iff.mpr ⟨Finset.mem_compl.mpr hx2,
        Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hx3)⟩⟩)
  have hL_le7 : L.card ≤ 7 := by
    have hle := Finset.card_le_card hLXsubU
    rw [Finset.card_union_of_disjoint hdisX, hX3card, hUcard] at hle
    omega
  have hL_ind : C.IsIndepSet (L : Set (Fin 17)) := by
    intro u hu v hv _ huv
    change u ∈ L at hu
    change v ∈ L at hv
    have hvU := hLsubU hv
    have hne := hLx v hv
    rw [Finset.mem_union, Finset.mem_union] at hu
    rcases hu with (h | h) | h
    · exact hne.1 (hL1_uniq u h v hvU huv)
    · exact hne.2.1 (hL2_uniq u h v hvU huv)
    · exact hne.2.2 (hL3_uniq u h v hvU huv)
  have hd1' : 2 ≤ L1.card := hd1
  have hd2' : 2 ≤ L2.card := hd2
  have hd3' : 2 ≤ L3.card := hd3
  by_cases hL7 : L.card = 7
  · have hge3_L := contacts_ge_three ht height hfail hL7 hL_ind
    have hmin : L1.card ≤ 2 ∨ L2.card ≤ 2 ∨ L3.card ≤ 2 := by omega
    have hcnt (xi : Fin 17) (Li : Finset (Fin 17))
        (hxiL : xi ∉ L) (hsub : contacts C L xi ⊆ Li) : 3 ≤ Li.card :=
      (hge3_L xi hxiL).trans (Finset.card_le_card hsub)
    rcases hmin with h | h | h
    · have := hcnt x1 L1 (fun hm => (hLx x1 hm).1 rfl)
        (fun w hw => Finset.mem_filter.mpr ⟨hLsubU (mem_contacts.mp hw).1, (mem_contacts.mp hw).2⟩)
      omega
    · have := hcnt x2 L2 (fun hm => (hLx x2 hm).2.1 rfl)
        (fun w hw => Finset.mem_filter.mpr ⟨hLsubU (mem_contacts.mp hw).1, (mem_contacts.mp hw).2⟩)
      omega
    · have := hcnt x3 L3 (fun hm => (hLx x3 hm).2.2 rfl)
        (fun w hw => Finset.mem_filter.mpr ⟨hLsubU (mem_contacts.mp hw).1, (mem_contacts.mp hw).2⟩)
      omega
  · have hL6 : L.card = 6 := by omega
    have hL1_2 : L1.card = 2 := by omega
    have hrem_pos : 0 < (Aᶜ \ (L ∪ X3)).card := by
      rw [Finset.card_sdiff_of_subset hLXsubU, Finset.card_union_of_disjoint hdisX, hX3card, hUcard, hL6]
      decide
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
    obtain ⟨hzU, hzn⟩ := Finset.mem_sdiff.mp hz
    rw [Finset.mem_union] at hzn
    push Not at hzn
    have hznL : z ∉ L := hzn.1
    have hznX : z ∉ X3 := hzn.2
    simp only [X3, Finset.mem_insert, Finset.mem_singleton, not_or] at hznX
    obtain ⟨hz1, hz2, hz3⟩ := hznX
    have hnzL : ∀ w ∈ L, ¬ C.Adj z w := by
      intro w hw hzw
      rw [Finset.mem_union, Finset.mem_union] at hw
      rcases hw with (h | h) | h
      · exact hz1 (hL1_uniq w h z hzU hzw.symm)
      · exact hz2 (hL2_uniq w h z hzU hzw.symm)
      · exact hz3 (hL3_uniq w h z hzU hzw.symm)
    let L' := insert z L
    have hL'card : L'.card = 7 := by rw [Finset.card_insert_of_notMem hznL, hL6]
    have hL'ind : C.IsIndepSet (L' : Set (Fin 17)) := by
      intro u hu v hv hne huv
      change u ∈ insert z L at hu
      change v ∈ insert z L at hv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact hne rfl
      · exact hnzL v hv huv
      · exact hnzL u hu huv.symm
      · exact hL_ind hu hv hne huv
    have hge3_L' := contacts_ge_three ht height hfail hL'card hL'ind
    have hx1L' : x1 ∉ L' := by
      simp only [L', Finset.mem_insert, not_or]
      exact ⟨Ne.symm hz1, fun hm => (hLx x1 hm).1 rfl⟩
    have hsub1 : contacts C L' x1 ⊆ L1 := by
      intro w hw
      obtain ⟨hwL', hwx1⟩ := mem_contacts.mp hw
      have hwU : w ∈ (Aᶜ : Finset (Fin 17)) := by
        rw [Finset.mem_insert] at hwL'
        rcases hwL' with rfl | hwL
        · exact hzU
        · exact hLsubU hwL
      exact Finset.mem_filter.mpr ⟨hwU, hwx1⟩
    have := (hge3_L' x1 hx1L').trans (Finset.card_le_card hsub1)
    omega

/-- Main structural theorem: any triangle-free host on Fin 17 with alpha <= 7, max degree <= 7,
and an independent seven-set A admits the order-nine embedding. -/
private theorem fits_of_indep_seven (C : SimpleGraph (Fin 17)) (ht : C.CliqueFree 3)
    (hdeg7 : ∀ v, C.degree v ≤ 7)
    (height : ∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17)))
    (A : Finset (Fin 17)) (hA : A.card = 7) (hind : C.IsIndepSet (A : Set (Fin 17))) : Fits C := by
  by_contra hfail
  have hUcard : (Aᶜ : Finset (Fin 17)).card = 10 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  have hge3 : ∀ v ∉ A, 3 ≤ (contacts C A v).card := contacts_ge_three ht height hfail hA hind
  have hdist3 {u v : Fin 17} (hu : u ∉ A) (hv : v ∉ A) (huv : u ≠ v) (hn : ¬ C.Adj u v)
      (hu3 : (contacts C A u).card = 3) (hv3 : (contacts C A v).card = 3) :
      contacts C A u ≠ contacts C A v := by
    intro heq
    apply hfail (fits_of_union_le_3 hA hind hu hv huv hn ?_)
    rw [heq, Finset.union_self, hv3]
  have hdeg4 : ∀ v ∉ A, 4 ≤ (contacts C A v).card →
      ∀ u1 ∉ A, ∀ u2 ∉ A, C.Adj v u1 → C.Adj v u2 → u1 = u2 := by
    intro v hv hv4 u1 hu1 u2 hu2 h1 h2
    by_contra hne
    have hnu : ¬ C.Adj u1 u2 := C.isIndepSet_neighborSet_of_triangleFree ht v h1 h2 hne
    have hsub1 : contacts C A u1 ⊆ A \ contacts C A v := fun a ha => Finset.mem_sdiff.mpr
      ⟨contacts_subset C A u1 ha, fun hav => Finset.disjoint_left.mp (disjoint_contacts ht A h1) hav ha⟩
    have hsub2 : contacts C A u2 ⊆ A \ contacts C A v := fun a ha => Finset.mem_sdiff.mpr
      ⟨contacts_subset C A u2 ha, fun hav => Finset.disjoint_left.mp (disjoint_contacts ht A h2) hav ha⟩
    have hdiff : (A \ contacts C A v).card ≤ 3 := by
      rw [Finset.card_sdiff_of_subset (contacts_subset C A v), hA]; omega
    have hu13 : (contacts C A u1).card = 3 := by have := hge3 u1 hu1; have := Finset.card_le_card hsub1; omega
    have hu23 : (contacts C A u2).card = 3 := by have := hge3 u2 hu2; have := Finset.card_le_card hsub2; omega
    have heq1 : contacts C A u1 = A \ contacts C A v := Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : contacts C A u2 = A \ contacts C A v := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact hdist3 hu1 hu2 hne hnu hu13 hu23 (heq1.trans heq2.symm)
  let D2 := (Aᶜ : Finset (Fin 17)).filter (fun v => 2 ≤ (Aᶜ.filter (C.Adj v)).card)
  have hD2_3 : ∀ x ∈ D2, (contacts C A x).card = 3 := by
    intro x hx
    have hxU := (Finset.mem_filter.mp hx).1
    have hxA := Finset.mem_compl.mp hxU
    have hx2 := (Finset.mem_filter.mp hx).2
    have hxge := hge3 x hxA
    by_contra! hne
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Aᶜ.filter (C.Adj x)).card)
    exact huv (hdeg4 x hxA (by omega)
      u (Finset.mem_compl.mp (Finset.mem_filter.mp hu).1)
      v (Finset.mem_compl.mp (Finset.mem_filter.mp hv).1)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
  have hD2_no21 : ∀ x ∈ D2, ∀ w ∈ (Aᶜ : Finset (Fin 17)),
      ¬ ((contacts C A w ∩ contacts C A x).card = 1 ∧ (contacts C A w \ contacts C A x).card = 2) := by
    intro x hx w hw ⟨h1, h2⟩
    have hxA := Finset.mem_compl.mp (Finset.mem_filter.mp hx).1
    have hx2 := (Finset.mem_filter.mp hx).2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Aᶜ.filter (C.Adj x)).card)
    exact no_2_1_of_deg_ge_two ht hfail hA hind hge3 hxA
      (Finset.mem_compl.mp (Finset.mem_filter.mp hu).1)
      (Finset.mem_compl.mp (Finset.mem_filter.mp hv).1)
      (Finset.mem_compl.mp hw) huv
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (hD2_3 x hx) h1 h2
  have bipart_of_D2 : ∀ x ∈ D2,
      let I1 := (Aᶜ : Finset (Fin 17)).filter (fun w => 2 ≤ (contacts C A w ∩ contacts C A x).card)
      let I2 := (Aᶜ : Finset (Fin 17)) \ I1
      Aᶜ = I1 ∪ I2 ∧ Disjoint I1 I2 ∧
      C.IsIndepSet (I1 : Set (Fin 17)) ∧ C.IsIndepSet (I2 : Set (Fin 17)) := by
    intro x hx
    dsimp only
    let I1 := (Aᶜ : Finset (Fin 17)).filter (fun w => 2 ≤ (contacts C A w ∩ contacts C A x).card)
    let I2 := (Aᶜ : Finset (Fin 17)) \ I1
    have hI1sub : I1 ⊆ Aᶜ := Finset.filter_subset _ _
    have hx3 := hD2_3 x hx
    refine ⟨(Finset.union_sdiff_of_subset hI1sub).symm, Finset.disjoint_sdiff, ?_, ?_⟩
    · intro u hu v hv _ huv
      have hu2 := (Finset.mem_filter.mp hu).2
      have hv2 := (Finset.mem_filter.mp hv).2
      have hdis : Disjoint (contacts C A u ∩ contacts C A x) (contacts C A v ∩ contacts C A x) :=
        (disjoint_contacts ht A huv).mono Finset.inter_subset_left Finset.inter_subset_left
      have hsub : (contacts C A u ∩ contacts C A x) ∪ (contacts C A v ∩ contacts C A x) ⊆ contacts C A x :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis] at hle
      omega
    · intro u hu v hv _ huv
      have hge3_diff : ∀ w ∈ I2, 3 ≤ (contacts C A w \ contacts C A x).card := by
        intro w hw
        obtain ⟨hwU, hw1⟩ := Finset.mem_sdiff.mp hw
        have hwlt : (contacts C A w ∩ contacts C A x).card ≤ 1 := by
          by_contra! hge
          exact hw1 (Finset.mem_filter.mpr ⟨hwU, hge⟩)
        have hsum := Finset.card_sdiff_add_card_inter (contacts C A w) (contacts C A x)
        have hw3 := hge3 w (Finset.mem_compl.mp hwU)
        by_contra! hlt
        exact hD2_no21 x hx w hwU ⟨by omega, by omega⟩
      have hu3 := hge3_diff u hu
      have hv3 := hge3_diff v hv
      have hdis : Disjoint (contacts C A u \ contacts C A x) (contacts C A v \ contacts C A x) :=
        (disjoint_contacts ht A huv).mono Finset.sdiff_subset Finset.sdiff_subset
      have hsub : (contacts C A u \ contacts C A x) ∪ (contacts C A v \ contacts C A x) ⊆ A \ contacts C A x :=
        Finset.union_subset (Finset.sdiff_subset_sdiff (contacts_subset C A u) le_rfl)
          (Finset.sdiff_subset_sdiff (contacts_subset C A v) le_rfl)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset (contacts_subset C A x),
        hA, hx3] at hle
      omega
  by_cases hD0 : D2 = ∅
  · apply hfail (fits_of_matching_on_U ht hUcard ?_)
    intro x hx u1 hu1 u2 hu2 h1 h2
    by_contra hne
    have : x ∈ D2 := Finset.mem_filter.mpr ⟨hx,
      Finset.one_lt_card.mpr ⟨u1, Finset.mem_filter.mpr ⟨hu1, h1⟩, u2, Finset.mem_filter.mpr ⟨hu2, h2⟩, hne⟩⟩
    simp [hD0] at this
  · by_cases hD1 : D2.card = 1
    · obtain ⟨x, hxD⟩ := Finset.card_eq_one.mp hD1
      have hx : x ∈ D2 := by rw [hxD]; exact Finset.mem_singleton_self x
      have hxU := (Finset.mem_filter.mp hx).1
      have hxA := Finset.mem_compl.mp hxU
      have hx2 := (Finset.mem_filter.mp hx).2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Aᶜ.filter (C.Adj x)).card)
      obtain ⟨huU, hxu⟩ := Finset.mem_filter.mp hu
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have := hge3 x hxA; omega : 0 < (contacts C A x).card)
      obtain ⟨haA, hxa⟩ := mem_contacts.mp ha
      let W := (Aᶜ : Finset (Fin 17)).erase x
      have hWcard : W.card = 9 := by rw [Finset.card_erase_of_mem hxU, hUcard]
      have huW : u ∈ W := Finset.mem_erase.mpr ⟨hxu.ne.symm, huU⟩
      have haW : a ∉ W := fun h => (Finset.mem_compl.mp (Finset.mem_of_mem_erase h)) haA
      have hnau : ¬ C.Adj a u := fun h =>
        C.isIndepSet_neighborSet_of_triangleFree ht x hxa hxu h.ne h
      have hdegW : ∀ v ∈ W, ∀ w1 ∈ (Aᶜ : Finset (Fin 17)), ∀ w2 ∈ (Aᶜ : Finset (Fin 17)),
          C.Adj v w1 → C.Adj v w2 → w1 = w2 := by
        intro v hv w1 hw1 w2 hw2 h1 h2
        by_contra hne
        have hvD : v ∈ D2 := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hv,
          Finset.one_lt_card.mpr ⟨w1, Finset.mem_filter.mpr ⟨hw1, h1⟩, w2, Finset.mem_filter.mpr ⟨hw2, h2⟩, hne⟩⟩
        rw [hxD, Finset.mem_singleton] at hvD
        exact Finset.ne_of_mem_erase hv hvD
      have hiso : ∀ w ∈ W, ¬ C.Adj u w := fun w hw huw =>
        Finset.ne_of_mem_erase hw (hdegW u huW w (Finset.mem_of_mem_erase hw) x hxU huw hxu.symm)
      exact hfail (fits_of_matching_with_nonadj_iso ht hWcard
        (fun v hv w1 hw1 w2 hw2 => hdegW v hv w1 (Finset.mem_of_mem_erase hw1) w2 (Finset.mem_of_mem_erase hw2))
        huW haW hiso hnau)
    · have hDge2 : 2 ≤ D2.card := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD0); omega
      have hD2_inter : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y →
          Disjoint (contacts C A x) (contacts C A y) ∨ (contacts C A x ∩ contacts C A y).card = 2 := by
        intro x hx y hy hxy
        have hx3 := hD2_3 x hx
        have hy3 := hD2_3 y hy
        have hxA := Finset.mem_compl.mp (Finset.mem_filter.mp hx).1
        have hyA := Finset.mem_compl.mp (Finset.mem_filter.mp hy).1
        have hsum := Finset.card_sdiff_add_card_inter (contacts C A y) (contacts C A x)
        have h1 : (contacts C A y ∩ contacts C A x).card ≠ 1 := fun he =>
          hD2_no21 x hx y (Finset.mem_filter.mp hy).1 ⟨he, by omega⟩
        have h3 : (contacts C A y ∩ contacts C A x).card ≠ 3 := by
          intro he
          have heq : contacts C A y = contacts C A x := by
            have h1' : contacts C A y ∩ contacts C A x = contacts C A y :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2' : contacts C A y ∩ contacts C A x = contacts C A x :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact h1'.symm.trans h2'
          have hnx : ¬ C.Adj x y := fun h => by
            have hd := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_contacts ht A h)
            rw [Finset.inter_comm, hd] at he; simp at he
          exact hdist3 hxA hyA hxy hnx hx3 hy3 heq.symm
        have hle : (contacts C A y ∩ contacts C A x).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans hy3.le
        rw [Finset.inter_comm] at h1 h3 hle
        by_cases h0 : (contacts C A x ∩ contacts C A y).card = 0
        · left; rwa [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        · right; omega
      by_cases hoverlap : ∃ x ∈ D2, ∃ y ∈ D2, x ≠ y ∧ (contacts C A x ∩ contacts C A y).card = 2
      · obtain ⟨x, hxD, y, hyD, hxy, hxy2⟩ := hoverlap
        let Q := contacts C A x ∪ contacts C A y
        have hQcard : Q.card = 4 := by
          have := Finset.card_union_add_card_inter (contacts C A x) (contacts C A y)
          have := hD2_3 x hxD; have := hD2_3 y hyD
          change (contacts C A x ∪ contacts C A y).card = 4
          omega
        have hQsub : Q ⊆ A := Finset.union_subset (contacts_subset C A x) (contacts_subset C A y)
        let R := A \ Q
        have hRcard : R.card = 3 := by rw [Finset.card_sdiff_of_subset hQsub, hA, hQcard]
        by_cases hsun : ∃ z ∈ D2, z ≠ x ∧ z ≠ y ∧ contacts C A x ∩ contacts C A y ⊆ contacts C A z
        · obtain ⟨z, hzD, hzx, hzy, hsubz⟩ := hsun
          have hxA := Finset.mem_compl.mp (Finset.mem_filter.mp hxD).1
          have hyA := Finset.mem_compl.mp (Finset.mem_filter.mp hyD).1
          have hzA := Finset.mem_compl.mp (Finset.mem_filter.mp hzD).1
          have hnd {p q : Fin 17} (hp : p ∈ D2) (hq : q ∈ D2) (hpq : p ≠ q) :
              contacts C A p ≠ contacts C A q := by
            rcases hD2_inter p hp q hq hpq with hdis | h2
            · intro heq
              have hemp := Finset.disjoint_iff_inter_eq_empty.mp hdis
              rw [heq, Finset.inter_self] at hemp
              have h3 := hD2_3 q hq
              rw [hemp] at h3
              simp at h3
            · intro heq
              rw [heq, Finset.inter_self, hD2_3 q hq] at h2
              omega
          exact fits_of_sunflower_three ht height hA hind hfail hge3 hdeg4
            hxA hyA hzA hxy hzx.symm hzy.symm
            (Finset.mem_filter.mp hxD).2 (Finset.mem_filter.mp hyD).2 (Finset.mem_filter.mp hzD).2
            (hD2_3 x hxD) (hD2_3 y hyD) (hD2_3 z hzD) hxy2 hsubz
            (hnd hxD hyD hxy) (hnd hxD hzD hzx.symm) (hnd hyD hzD hzy.symm)
        · push Not at hsun
          have hD2_QR : ∀ z ∈ D2, contacts C A z ⊆ Q ∨ contacts C A z = R := by
            intro z hzD
            by_cases hzx : z = x
            · left; subst hzx; exact Finset.subset_union_left
            by_cases hzy : z = y
            · left; subst hzy; exact Finset.subset_union_right
            have hz3 := hD2_3 z hzD
            have hzx_i := hD2_inter z hzD x hxD hzx
            have hzy_i := hD2_inter z hzD y hyD hzy
            have hnc : ¬ (contacts C A x ∩ contacts C A y ⊆ contacts C A z) := hsun z hzD hzx hzy
            have hc_lt2 : (contacts C A z ∩ (contacts C A x ∩ contacts C A y)).card ≤ 1 := by
              by_contra! hge
              apply hnc
              have heq : contacts C A z ∩ (contacts C A x ∩ contacts C A y) = contacts C A x ∩ contacts C A y :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              exact Finset.inter_eq_right.mp heq
            rcases hzx_i with hdx | h2x <;> rcases hzy_i with hdy | h2y
            · right
              have hdisQ : Disjoint (contacts C A z) Q := Finset.disjoint_union_right.mpr ⟨hdx, hdy⟩
              have hsubR : contacts C A z ⊆ R := fun a ha => Finset.mem_sdiff.mpr
                ⟨contacts_subset C A z ha, fun haQ => Finset.disjoint_left.mp hdisQ ha haQ⟩
              exact Finset.eq_of_subset_of_card_le hsubR (by omega)
            · exfalso
              have hsub : contacts C A z ∩ contacts C A y ⊆ contacts C A y \ contacts C A x := fun a ha =>
                Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).2,
                  fun hax => Finset.disjoint_left.mp hdx (Finset.mem_inter.mp ha).1 hax⟩
              have hle := Finset.card_le_card hsub
              have := Finset.card_sdiff_add_card_inter (contacts C A y) (contacts C A x)
              rw [Finset.inter_comm] at this
              have := hD2_3 y hyD
              omega
            · exfalso
              have hsub : contacts C A z ∩ contacts C A x ⊆ contacts C A x \ contacts C A y := fun a ha =>
                Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).2,
                  fun hay => Finset.disjoint_left.mp hdy (Finset.mem_inter.mp ha).1 hay⟩
              have hle := Finset.card_le_card hsub
              have := Finset.card_sdiff_add_card_inter (contacts C A x) (contacts C A y)
              have := hD2_3 x hxD
              omega
            · left
              have hsub1 : (contacts C A z ∩ contacts C A x) ∪ (contacts C A z ∩ contacts C A y) ⊆ contacts C A z :=
                Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
              have hinc := Finset.card_union_add_card_inter
                (contacts C A z ∩ contacts C A x) (contacts C A z ∩ contacts C A y)
              have hinter_eq : (contacts C A z ∩ contacts C A x) ∩ (contacts C A z ∩ contacts C A y) =
                  contacts C A z ∩ (contacts C A x ∩ contacts C A y) := by
                ext a; simp [and_left_comm]
              rw [hinter_eq] at hinc
              have heq : (contacts C A z ∩ contacts C A x) ∪ (contacts C A z ∩ contacts C A y) = contacts C A z :=
                Finset.eq_of_subset_of_card_le hsub1 (by omega)
              rw [← heq]
              exact Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
                (Finset.inter_subset_right.trans Finset.subset_union_right)
          let I1 := (Aᶜ : Finset (Fin 17)).filter (fun w => 2 ≤ (contacts C A w ∩ contacts C A x).card)
          let I2 := (Aᶜ : Finset (Fin 17)) \ I1
          obtain ⟨hUI12, hdis12, hI1, hI2⟩ := bipart_of_D2 x hxD
          have hD2_I2_R : ∀ z ∈ D2, z ∈ I2 → contacts C A z = R := by
            intro z hzD hz2
            rcases hD2_QR z hzD with hzQ | hzR
            · exfalso
              have hinc := Finset.card_union_add_card_inter (contacts C A z) (contacts C A x)
              have hle := Finset.card_le_card (Finset.union_subset hzQ Finset.subset_union_left)
              have hz3 := hD2_3 z hzD; have hx3 := hD2_3 x hxD
              have hz1 : z ∈ I1 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzD).1, by omega⟩
              exact (Finset.mem_sdiff.mp hz2).2 hz1
            · exact hzR
          have hD2_I2_uniq : ∀ z1 ∈ I2, ∀ z2 ∈ I2, z1 ∈ D2 → z2 ∈ D2 → z1 = z2 := by
            intro z1 hz1 z2 hz2 h1D h2D
            by_contra hne
            have h1A := Finset.mem_compl.mp (Finset.mem_filter.mp h1D).1
            have h2A := Finset.mem_compl.mp (Finset.mem_filter.mp h2D).1
            have hn : ¬ C.Adj z1 z2 := fun h => hI2 hz1 hz2 hne h
            exact hdist3 h1A h2A hne hn (hD2_3 z1 h1D) (hD2_3 z2 h2D)
              ((hD2_I2_R z1 h1D hz1).trans (hD2_I2_R z2 h2D hz2).symm)
          have hD2_I1_Q : ∀ z ∈ D2, z ∈ I1 → contacts C A z ⊆ Q := by
            intro z hzD hz1
            rcases hD2_QR z hzD with hzQ | hzR
            · exact hzQ
            · exfalso
              have h2 := (Finset.mem_filter.mp hz1).2
              have hdis : Disjoint (contacts C A z) (contacts C A x) := by
                rw [hzR]; exact Finset.disjoint_left.mpr fun a ha1 ha2 =>
                  (Finset.mem_sdiff.mp ha1).2 (Finset.mem_union_left _ ha2)
              rw [Finset.disjoint_iff_inter_eq_empty.mp hdis] at h2
              simp at h2
          apply hfail
          apply fits_of_bipartite_one_hub ht hdeg7 height hA hUI12 hdis12 hI1 hI2 hge3
          · intro c0 c1 c2 h0 h1 h2 _ _ _ hd0 hd1 hd2
            have toD2 : ∀ c ∈ I1, 2 ≤ (I2.filter (C.Adj c)).card → c ∈ D2 := fun c hc hd => by
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hd.trans ?_⟩
              exact Finset.card_le_card (Finset.filter_subset_filter _
                (by rw [hUI12]; exact Finset.subset_union_right))
            have h0D := toD2 c0 h0 hd0
            have h1D := toD2 c1 h1 hd1
            have h2D := toD2 c2 h2 hd2
            have h0Q := hD2_I1_Q c0 h0D h0
            have h1Q := hD2_I1_Q c1 h1D h1
            have h2Q := hD2_I1_Q c2 h2D h2
            have hmiss : ((Q \ contacts C A c0) ∪ (Q \ contacts C A c1) ∪ (Q \ contacts C A c2)).card < Q.card := by
              have hc0 : (Q \ contacts C A c0).card = 1 := by rw [Finset.card_sdiff_of_subset h0Q, hQcard, hD2_3 c0 h0D]
              have hc1 : (Q \ contacts C A c1).card = 1 := by rw [Finset.card_sdiff_of_subset h1Q, hQcard, hD2_3 c1 h1D]
              have hc2 : (Q \ contacts C A c2).card = 1 := by rw [Finset.card_sdiff_of_subset h2Q, hQcard, hD2_3 c2 h2D]
              have hu1 := Finset.card_union_le ((Q \ contacts C A c0) ∪ (Q \ contacts C A c1)) (Q \ contacts C A c2)
              have hu2 := Finset.card_union_le (Q \ contacts C A c0) (Q \ contacts C A c1)
              omega
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by
              have hsub : (Q \ contacts C A c0) ∪ (Q \ contacts C A c1) ∪ (Q \ contacts C A c2) ⊆ Q :=
                Finset.union_subset (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset)
                  Finset.sdiff_subset
              rw [Finset.card_sdiff_of_subset hsub]; omega :
              0 < (Q \ ((Q \ contacts C A c0) ∪ (Q \ contacts C A c1) ∪ (Q \ contacts C A c2))).card)
            obtain ⟨haQ, han⟩ := Finset.mem_sdiff.mp ha
            simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at han
            exact ⟨a, hQsub haQ,
              (mem_contacts.mp (han.1.1 haQ)).2.symm,
              (mem_contacts.mp (han.1.2 haQ)).2.symm,
              (mem_contacts.mp (han.2 haQ)).2.symm⟩
          · by_cases hr : ∃ r ∈ I2, r ∈ D2
            · obtain ⟨r, hr2, hrD⟩ := hr
              refine Or.inr ⟨r, hr2, fun v hv u1 hu1 u2 hu2 h1 h2 => ?_⟩
              by_contra hne
              have hv2 := Finset.mem_of_mem_erase hv
              have hvD : v ∈ D2 := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv2).1,
                Finset.one_lt_card.mpr ⟨u1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1).1, h1⟩,
                  u2, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu2).1, h2⟩, hne⟩⟩
              exact Finset.ne_of_mem_erase hv (hD2_I2_uniq v hv2 r hr2 hvD hrD)
            · push Not at hr
              refine Or.inl fun v hv u1 hu1 u2 hu2 h1 h2 => ?_
              by_contra hne
              exact hr v hv (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,
                Finset.one_lt_card.mpr ⟨u1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1).1, h1⟩,
                  u2, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu2).1, h2⟩, hne⟩⟩)
      · push Not at hoverlap
        obtain ⟨x, hxD, y, hyD, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < D2.card)
        have hdis_all : ∀ p ∈ D2, ∀ q ∈ D2, p ≠ q → Disjoint (contacts C A p) (contacts C A q) :=
          fun p hp q hq hpq => (hD2_inter p hp q hq hpq).resolve_right (hoverlap p hp q hq hpq)
        have hD2_eq : D2 = {x, y} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hzD
            by_contra hne
            push Not at hne
            have hdxy := hdis_all x hxD y hyD hxy
            have hdxz := hdis_all x hxD z hzD hne.1.symm
            have hdyz := hdis_all y hyD z hzD hne.2.symm
            have hdis3 : Disjoint (contacts C A x ∪ contacts C A y) (contacts C A z) :=
              Finset.disjoint_union_left.mpr ⟨hdxz, hdyz⟩
            have hle := Finset.card_le_card (Finset.union_subset
              (Finset.union_subset (contacts_subset C A x) (contacts_subset C A y)) (contacts_subset C A z))
            rw [Finset.card_union_of_disjoint hdis3, Finset.card_union_of_disjoint hdxy,
              hD2_3 x hxD, hD2_3 y hyD, hD2_3 z hzD, hA] at hle
            omega
          · rintro (rfl | rfl) <;> assumption
        let I1 := (Aᶜ : Finset (Fin 17)).filter (fun w => 2 ≤ (contacts C A w ∩ contacts C A x).card)
        let I2 := (Aᶜ : Finset (Fin 17)) \ I1
        obtain ⟨hUI12, hdis12, hI1, hI2⟩ := bipart_of_D2 x hxD
        have hy2 : y ∈ I2 := by
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hyD).1, fun h => ?_⟩
          have h2 := (Finset.mem_filter.mp h).2
          rw [Finset.disjoint_iff_inter_eq_empty.mp (hdis_all x hxD y hyD hxy).symm] at h2
          simp at h2
        apply hfail
        apply fits_of_bipartite_one_hub ht hdeg7 height hA hUI12 hdis12 hI1 hI2 hge3
        · intro c0 c1 c2 h0 h1 h2 h01 h02 h12 hd0 hd1 hd2
          exfalso
          have toD2 : ∀ c ∈ I1, 2 ≤ (I2.filter (C.Adj c)).card → c ∈ D2 := fun c hc hd => by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hd.trans ?_⟩
            exact Finset.card_le_card (Finset.filter_subset_filter _
              (by rw [hUI12]; exact Finset.subset_union_right))
          have h0D := toD2 c0 h0 hd0
          have h1D := toD2 c1 h1 hd1
          have h2D := toD2 c2 h2 hd2
          rw [hD2_eq, Finset.mem_insert, Finset.mem_singleton] at h0D h1D h2D
          rcases h0D with h0x | h0y <;> rcases h1D with h1x | h1y <;> rcases h2D with h2x | h2y
          · exact h01 (h0x.trans h1x.symm)
          · exact h01 (h0x.trans h1x.symm)
          · exact h02 (h0x.trans h2x.symm)
          · exact h12 (h1y.trans h2y.symm)
          · exact h12 (h1x.trans h2x.symm)
          · exact h02 (h0y.trans h2y.symm)
          · exact h01 (h0y.trans h1y.symm)
          · exact h01 (h0y.trans h1y.symm)
        · refine Or.inr ⟨y, hy2, fun v hv u1 hu1 u2 hu2 h1 h2 => ?_⟩
          by_contra hne
          have hv2 := Finset.mem_of_mem_erase hv
          have hvD : v ∈ D2 := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv2).1,
            Finset.one_lt_card.mpr ⟨u1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1).1, h1⟩,
              u2, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu2).1, h2⟩, hne⟩⟩
          rw [hD2_eq, Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with hvx | hvy
          · have hx1 : x ∈ I1 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxD).1, by
              rw [Finset.inter_self, hD2_3 x hxD]; decide⟩
            exact (Finset.mem_sdiff.mp hv2).2 (hvx.symm ▸ hx1)
          · exact Finset.ne_of_mem_erase hv hvy

end Erdos1182OrderNineH1

open Erdos1182OrderNineH1 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro C ht hdeg7 height hprefix _
  let A : Finset (Fin 17) := Finset.univ.filter fun i => i.val < 7
  have hA : A.card = 7 := by decide
  apply fits_of_indep_seven C ht hdeg7 height A hA
  intro x hx y hy _
  exact hprefix x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
