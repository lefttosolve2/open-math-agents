import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1
import Mathlib

/-!
Removing a vertex with at most one remaining neighbor preserves extendibility
of a five-coloring with the required palette degeneracy. On a remaining set
of maximum degree two, its graph square has maximum degree four. Coloring the
square with five colors makes each vertex and its neighbors have distinct
colors, which bounds the degree in each restricted palette.
-/

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H1_R1

open Finset SimpleGraph OMA.S_opg_degenerate_colorings_of_planar_graphs
open scoped Classical

noncomputable section

private def Neighbors {V : Type} (A : V → V → Prop) (U : Finset V) (v : V) : Finset V :=
  U.filter (A v)

private def ProperOn {V : Type} (A : V → V → Prop) (U : Finset V) (f : V → Fin 5) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, A a b → f a ≠ f b

private def PaletteOn {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  ∃ f : Fin n → Fin 5, ProperOn G.Adj U f ∧
    ∀ (K : Finset (Fin 5)), 1 ≤ K.card → K.card ≤ 4 →
      ∀ T ⊆ U, (∀ v ∈ T, f v ∈ K) → T.Nonempty →
        ∃ v ∈ T, (Neighbors G.Adj T v).card ≤ K.card - 1

private lemma neighbors_mono {V : Type} (A : V → V → Prop) {U W : Finset V} (h : U ⊆ W) (v : V) :
    Neighbors A U v ⊆ Neighbors A W v :=
  filter_subset_filter _ h

private lemma recolor {V : Type} [DecidableEq V] (A : V → V → Prop) (hsym : ∀ ⦃a b⦄, A a b → A b a)
    (hirr : ∀ a, ¬ A a a)
    (U : Finset V) (v : V) (f : V → Fin 5) (hf : ProperOn A (U.erase v) f)
    (hv : (Neighbors A U v).card < 5) :
    ∃ g : V → Fin 5, ProperOn A U g ∧ ∀ a, a ≠ v → g a = f a := by
  let used := (Neighbors A U v).image f
  have hused : used.card < (univ : Finset (Fin 5)).card := by
    simpa using card_image_le.trans_lt hv
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card hused
  let g (a : V) := if a = v then c else f a
  have hfresh {b : V} (hb : b ∈ U) (hadj : A v b) : f b ≠ c := fun h =>
    hc (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hadj⟩,h⟩)
  refine ⟨g,?_,fun a ha => if_neg ha⟩
  intro a ha b hb hab
  by_cases hav : a = v
  · subst a
    have hbv : b ≠ v := fun e => hirr v (e ▸ hab)
    simpa [g,hbv] using (hfresh hb hab).symm
  · by_cases hbv : b = v
    · subst b
      simpa [g,hav] using hfresh ha (hsym hab)
    · simpa [g,hav,hbv] using hf a (mem_erase.mpr ⟨hav,ha⟩) b (mem_erase.mpr ⟨hbv,hb⟩) hab

private lemma extend_leaf {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (v : Fin n)
    (hd : (Neighbors G.Adj U v).card ≤ 1) (h : PaletteOn G (U.erase v)) : PaletteOn G U := by
  obtain ⟨f,hf,hpal⟩ := h
  obtain ⟨g,hg,he⟩ := recolor G.Adj (fun {_ _} h => h.symm) (fun _ h => h.ne rfl) U v f hf (by omega)
  refine ⟨g,hg,?_⟩
  intro K hK hK4 T hTU hc hT
  by_cases hv : v ∈ T
  · refine ⟨v,hv,?_⟩
    by_cases h1 : K.card ≤ 1
    · have hempty : Neighbors G.Adj T v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hwT,hadj⟩ := mem_filter.mp hw
        exact hg v (hTU hv) w (hTU hwT) hadj (card_le_one.mp h1 _ (hc v hv) _ (hc w hwT))
      simp [hempty]
    · exact (card_le_card (neighbors_mono G.Adj hTU v)).trans (hd.trans (by omega))
  · have hsub : T ⊆ U.erase v := fun w hw =>
      mem_erase.mpr ⟨fun e => hv (e ▸ hw),hTU hw⟩
    exact hpal K hK hK4 T hsub (fun w hw => (he w (fun e => hv (e ▸ hw))) ▸ hc w hw) hT

private def Square {V : Type} (G : SimpleGraph V) (U : Finset V) (a b : V) : Prop :=
  a ≠ b ∧ (G.Adj a b ∨ ∃ w ∈ U, G.Adj a w ∧ G.Adj w b)

private lemma square_symm {V : Type} (G : SimpleGraph V) (U : Finset V) :
    ∀ ⦃a b⦄, Square G U a b → Square G U b a := by
  intro a b h
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with h | ⟨w,hw,haw,hwb⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨w,hw,hwb.symm,haw.symm⟩

private lemma square_degree {V : Type} (G : SimpleGraph V) (U : Finset V)
    (h : ∀ v ∈ U, (Neighbors G.Adj U v).card ≤ 2) (v : V) (hv : v ∈ U) :
    (Neighbors (Square G U) U v).card ≤ 4 := by
  let N := Neighbors G.Adj U v
  let P (w : V) := (Neighbors G.Adj U w).erase v
  have hsub : Neighbors (Square G U) U v ⊆ N ∪ N.biUnion P := by
    intro b hb
    obtain ⟨hbU,hne,hab | ⟨w,hw,haw,hwb⟩⟩ := mem_filter.mp hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hbU,hab⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,haw⟩,
        mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hbU,hwb⟩⟩⟩)
  have hP (w : V) (hw : w ∈ N) : (P w).card ≤ 1 := by
    obtain ⟨hwU,hadj⟩ := mem_filter.mp hw
    have hmem : v ∈ Neighbors G.Adj U w := mem_filter.mpr ⟨hv,hadj.symm⟩
    dsimp only [P]
    rw [card_erase_of_mem hmem]
    have := h w hwU
    omega
  have hN : N.card ≤ 2 := h v hv
  have hB : (N.biUnion P).card ≤ N.card * 1 := card_biUnion_le_card_mul _ _ _ hP
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

private lemma greedy {V : Type} [DecidableEq V] (A : V → V → Prop) (hsym : ∀ ⦃a b⦄, A a b → A b a)
    (hirr : ∀ a, ¬ A a a)
    (U : Finset V) (h : ∀ v ∈ U, (Neighbors A U v).card < 5) :
    ∃ f : V → Fin 5, ProperOn A U f := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
    · exact ⟨fun _ => 0, by simp [ProperOn]⟩
    obtain ⟨f,hf⟩ := ih (U.erase v) (erase_ssubset hv) (by
      intro w hw
      exact (card_le_card (neighbors_mono A (erase_subset _ _) w)).trans_lt (h w (mem_of_mem_erase hw)))
    obtain ⟨g,hg,_⟩ := recolor A hsym hirr U v f hf (h v hv)
    exact ⟨g,hg⟩

private lemma color_degree_two {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hdeg : ∀ v ∈ U, (Neighbors G.Adj U v).card ≤ 2) : PaletteOn G U := by
  obtain ⟨f,hf⟩ := greedy (Square G U) (square_symm G U) (fun _ h => h.1 rfl) U
    (fun v hv => (square_degree G U hdeg v hv).trans_lt (by decide))
  have hproper : ProperOn G.Adj U f := fun a ha b hb hab => hf a ha b hb ⟨hab.ne,Or.inl hab⟩
  refine ⟨f,hproper,?_⟩
  intro K hK _ T hTU hc hT
  obtain ⟨v,hv⟩ := hT
  let S := insert v (Neighbors G.Adj T v)
  have hsub : S ⊆ T := insert_subset hv (filter_subset _ _)
  have hinj : Set.InjOn f (S : Set (Fin n)) := by
    intro a ha b hb heq
    by_contra hne
    have haT : a ∈ T := hsub ha
    have hbT : b ∈ T := hsub hb
    have hS : Square G U a b := by
      refine ⟨hne,?_⟩
      rcases mem_insert.mp (mem_coe.mp ha) with hav | haN
      · subst a
        exact Or.inl ((mem_filter.mp ((mem_insert.mp (mem_coe.mp hb)).resolve_left (Ne.symm hne))).2)
      · rcases mem_insert.mp (mem_coe.mp hb) with hbv | hbN
        · subst b
          exact Or.inl (mem_filter.mp haN).2.symm
        · exact Or.inr ⟨v,hTU hv,(mem_filter.mp haN).2.symm,(mem_filter.mp hbN).2⟩
    exact hf a (hTU haT) b (hTU hbT) hS heq
  have hKsub : S.image f ⊆ K := fun _ h => by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact hc w (hsub hw)
  have hle := card_le_card hKsub
  have hnot : v ∉ Neighbors G.Adj T v := fun hv => (mem_filter.mp hv).2.ne rfl
  rw [card_image_of_injOn hinj,card_insert_of_notMem hnot] at hle
  exact ⟨v,hv,by omega⟩

/-- A remaining induced core has minimum degree two, a degree-two vertex, and a vertex of higher degree. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 6 ≤ n → ¬ G.IsAcyclic → G.CliqueFree 3 → Planar G →
    ∀ U : Finset (Fin n), (∀ v ∈ U, 2 ≤ (Neighbors G.Adj U v).card) →
      (∃ v ∈ U, (Neighbors G.Adj U v).card = 2) →
      (∃ v ∈ U, 3 ≤ (Neighbors G.Adj U v).card) → PaletteOn G U

/-- A remaining induced core has minimum degree at least three. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 6 ≤ n → ¬ G.IsAcyclic → G.CliqueFree 3 → Planar G →
    ∀ U : Finset (Fin n), U.Nonempty → (∀ v ∈ U, 3 ≤ (Neighbors G.Adj U v).card) → PaletteOn G U

theorem main : H1 → H2 → OMA.R_opg_degenerate_colorings_of_planar_graphs_R1.H1 := by
  intro h1 h2 n G hn hcyc hcf hplan
  have reduce (U : Finset (Fin n)) : PaletteOn G U := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases hlow : ∃ v ∈ U, (Neighbors G.Adj U v).card ≤ 1
      · obtain ⟨v,hv,hd⟩ := hlow
        exact extend_leaf G U v hd (ih (U.erase v) (erase_ssubset hv))
      by_cases htwo : ∀ v ∈ U, (Neighbors G.Adj U v).card ≤ 2
      · exact color_degree_two G U htwo
      push Not at hlow htwo
      obtain ⟨v,hv,hd⟩ := htwo
      by_cases hmin : ∀ v ∈ U, 3 ≤ (Neighbors G.Adj U v).card
      · exact h2 n G hn hcyc hcf hplan U ⟨v,hv⟩ hmin
      push Not at hmin
      obtain ⟨w,hw,hdw⟩ := hmin
      exact h1 n G hn hcyc hcf hplan U (fun a ha => hlow a ha) ⟨w,hw,by have := hlow w hw; omega⟩
        ⟨v,hv,hd⟩
  obtain ⟨f,hf,hpal⟩ := reduce univ
  let C : G.Coloring (Fin 5) := Coloring.mk f (fun {a b} hab => hf a (mem_univ _) b (mem_univ _) hab)
  refine ⟨C,?_⟩
  intro K hK hK4 T hT hne
  obtain ⟨v,hv,hdeg⟩ := hpal K hK hK4 T (subset_univ _) (fun w hw => hT w hw) hne
  refine ⟨v,hv,?_⟩
  convert hdeg using 2
  congr 1

end

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H1_R1
