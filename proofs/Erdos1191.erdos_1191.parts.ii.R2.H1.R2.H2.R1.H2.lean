import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic

/-!
The unordered edges of the forbidden-difference graph inject into the list of
forbidden differences by the Sidon property. Turán's bound on its complement
then gives a clique large enough to thin the original set.
-/

open scoped Sym2 Classical
open Finset SimpleGraph

private def sidonGap {S : Finset ℕ} (a b : ↥S) : ℕ :=
  max a.val b.val - min a.val b.val

private theorem sidonGap_comm {S : Finset ℕ} (a b : ↥S) : sidonGap a b = sidonGap b a := by
  simp only [sidonGap, max_comm a.val b.val, min_comm a.val b.val]

private def forbiddenGraph (S F : Finset ℕ) : SimpleGraph ↥S where
  Adj a b := a ≠ b ∧ sidonGap a b ∈ F
  symm := by
    constructor
    intro a b hab
    exact ⟨hab.1.symm, sidonGap_comm a b ▸ hab.2⟩
  loopless := ⟨fun a ha => ha.1 rfl⟩

private def edgeGap (S : Finset ℕ) : Sym2 ↥S → ℕ :=
  Sym2.lift ⟨sidonGap, sidonGap_comm⟩

private theorem equal_ordered_gaps {S : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    {a b c d : ↥S} (hab : a.val < b.val) (hcd : c.val < d.val)
    (hgap : sidonGap a b = sidonGap c d) : s(a, b) = s(c, d) := by
  simp only [sidonGap, max_eq_right hab.le, min_eq_left hab.le,
    max_eq_right hcd.le, min_eq_left hcd.le] at hgap
  rcases hS b.val b.property c.val c.property d.val d.property a.val a.property
    (by omega) with ⟨hbd, hca⟩ | ⟨hba, _⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hca.symm, Subtype.ext hbd⟩)
  · omega

private theorem forbidden_edges_le (S F : Finset ℕ)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,
      a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    (forbiddenGraph S F).edgeFinset.card ≤ F.card := by
  classical
  let G := forbiddenGraph S F
  have maps : ∀ e ∈ G.edgeFinset, edgeGap S e ∈ F := by
    intro e
    induction e using Sym2.inductionOn with
    | hf a b =>
      intro he
      have hab : G.Adj a b := by simpa using he
      change a ≠ b ∧ sidonGap a b ∈ F at hab
      exact hab.2
  have inj : Set.InjOn (edgeGap S) (G.edgeFinset : Set (Sym2 ↥S)) := by
    intro e₁ he₁ e₂ he₂ h
    revert he₁ he₂ h
    refine Sym2.inductionOn₂ e₁ e₂ ?_
    intro a b c d he₁ he₂ h
    have hab : G.Adj a b := by simpa using he₁
    have hcd : G.Adj c d := by simpa using he₂
    change a ≠ b ∧ sidonGap a b ∈ F at hab
    change c ≠ d ∧ sidonGap c d ∈ F at hcd
    have swap (u v : ↥S) : s(u, v) = s(v, u) :=
      Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
    change sidonGap a b = sidonGap c d at h
    rcases lt_or_gt_of_ne (fun h => hab.1 (Subtype.ext h)) with hab' | hab'
    · rcases lt_or_gt_of_ne (fun h => hcd.1 (Subtype.ext h)) with hcd' | hcd'
      · exact equal_ordered_gaps hS hab' hcd' h
      · exact (equal_ordered_gaps hS hab' hcd' (h.trans (sidonGap_comm c d))).trans (swap d c)
    · rcases lt_or_gt_of_ne (fun h => hcd.1 (Subtype.ext h)) with hcd' | hcd'
      · exact (swap a b).trans (equal_ordered_gaps hS hab' hcd' ((sidonGap_comm b a).trans h))
      · exact (swap a b).trans ((equal_ordered_gaps hS hab' hcd'
          ((sidonGap_comm b a).trans (h.trans (sidonGap_comm c d)))).trans (swap d c))
  exact Finset.card_le_card_of_injOn (edgeGap S) maps inj

-- Apply Turán's theorem to the complement of the forbidden-edge graph.
private theorem clique_of_sparse_complement {V : Type} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hV : 0 < Fintype.card V)
    (sparse : G.edgeFinset.card ≤ Fintype.card V * k) :
    ∃ C : Finset V, Gᶜ.IsClique C ∧ Fintype.card V ≤ C.card * (2 * k + 1) := by
  classical
  let n := Fintype.card V
  let r := Gᶜ.cliqueNum
  obtain ⟨C, hc, hcard⟩ := Gᶜ.exists_isNClique_cliqueNum
  have hfree : Gᶜ.CliqueFree (r + 1) := by
    intro A hA
    have hb := hA.1.card_le_cliqueNum
    change A.card ≤ r at hb
    have hcardA := hA.2
    omega
  have hr : 1 ≤ r := by
    by_contra! hn
    have he : r = 0 := by omega
    have he' : IsEmpty V := cliqueFree_one.mp (by simpa only [he, zero_add] using hfree)
    exact (Nat.ne_of_gt hV) (Fintype.card_eq_zero_iff.mpr he')
  have hE : Gᶜ.edgeFinset.card + G.edgeFinset.card = n.choose 2 := by
    have hd : Disjoint Gᶜ.edgeFinset G.edgeFinset :=
      disjoint_edgeFinset.mpr disjoint_compl_left
    have hu : Gᶜ.edgeFinset ∪ G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e
      induction e using Sym2.inductionOn with
      | hf a b =>
        simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
        constructor
        · rintro (h | h)
          · exact h.1
          · exact h.ne
        · intro hab
          by_cases h : G.Adj a b
          · exact Or.inr h
          · exact Or.inl ⟨hab, h⟩
    rw [← Finset.card_union_of_disjoint hd, hu, card_edgeFinset_top_eq_card_choose_two]
  have hC : Gᶜ.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card := by
    rw [card_edgeFinset_turanGraph]
    exact hfree.card_edgeFinset_le
  have hT : 2 * r * Gᶜ.edgeFinset.card ≤ (r - 1) * n ^ 2 :=
    (Nat.mul_le_mul_left (2 * r) hC).trans mul_card_edgeFinset_turanGraph_le
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2 _, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have hsquare : n * (n - 1) + n = n ^ 2 := by
    have h := congrArg (fun x : ℕ => n * x) (Nat.sub_add_cancel (show 1 ≤ n from hV))
    nlinarith only [h]
  -- Add the edge counts of the graph and its complement before applying the bound.
  have hmain : n ^ 2 ≤ r * (2 * G.edgeFinset.card + n) := by
    have he := congrArg (fun x : ℕ => 2 * r * x) hE
    have hch := congrArg (fun x : ℕ => r * x) hchoose
    have hsq := congrArg (fun x : ℕ => r * x) hsquare
    have hmul := congrArg (fun x : ℕ => x * n ^ 2) (Nat.sub_add_cancel hr)
    nlinarith only [he, hch, hsq, hmul, hT]
  have hrel : 2 * G.edgeFinset.card + n ≤ n * (2 * k + 1) := by
    change G.edgeFinset.card ≤ n * k at sparse
    nlinarith only [sparse]
  have hproduct : n * n ≤ n * (r * (2 * k + 1)) := calc
    n * n = n ^ 2 := (pow_two n).symm
    _ ≤ r * (n * (2 * k + 1)) := hmain.trans (Nat.mul_le_mul_left r hrel)
    _ = _ := by ring
  have hsize : n ≤ r * (2 * k + 1) := Nat.le_of_mul_le_mul_left hproduct hV
  exact ⟨C, hc, hcard ▸ hsize⟩

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R1.H2 := by
  intro S F k hS hF
  classical
  by_cases hS0 : S = ∅
  · subst S
    exact ⟨∅, by simp, by simp⟩
  let G := forbiddenGraph S F
  have hV : 0 < Fintype.card ↥S := by simpa using Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
  have hsparse : G.edgeFinset.card ≤ Fintype.card ↥S * k :=
    (forbidden_edges_le S F hS).trans (by simpa using hF)
  obtain ⟨C, hC, hsize⟩ := clique_of_sparse_complement G k hV hsparse
  refine ⟨C.image Subtype.val, ?_, ?_, ?_⟩
  · simp only [Finset.subset_iff, Finset.mem_image]
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  · rw [Finset.card_image_of_injective C Subtype.val_injective]
    simpa using hsize
  · intro a ha b hb hba hbad
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have hne : u ≠ v := fun h => hba.ne (congrArg Subtype.val h).symm
    have hgood := (SimpleGraph.compl_adj G u v).mp (hC hu hv hne)
    apply hgood.2
    exact ⟨hne, by simpa only [sidonGap, max_eq_left hba.le, min_eq_right hba.le] using hbad⟩
