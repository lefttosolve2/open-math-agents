import OMAReductions.R_wpc_list_edge_colouring_conjecture_R1_H2_R1

/-!
Reduction of `wpc-list-edge-colouring-conjecture.R1.H2.R1.H2` by vertex-degree bounds,
line-graph core peeling, and the simple-graph / multigraph dichotomy.

We unconditionally establish two structural reductions:
1. Every vertex is incident to at most `chromaticIndex ends` edges.
2. If the line graph admits no nonempty `chromaticIndex ends`-core (every nonempty edge subset
   contains an edge with strictly fewer than `chromaticIndex ends` conflicting edges in the
   subset), then greedy list colouring along a peeling order solves any list assignment of
   size `chromaticIndex ends`.

The remaining instances therefore carry a nonempty `chromaticIndex ends`-core in the line graph
and split into simple graphs (`H1`) and proper multigraphs with parallel edges (`H2`).
-/

namespace OMA.R_wpc_list_edge_colouring_conjecture_R1_H2_R1_H2_R1

open OMA.S_wpc_list_edge_colouring_conjecture
open scoped Classical

private lemma adj_symm {V E : Type} {ends : E → Sym2 V} {e f : E}
    (h : Adj ends e f) : Adj ends f e :=
  ⟨h.1.symm, let ⟨v, hv1, hv2⟩ := h.2; ⟨v, hv2, hv1⟩⟩

private lemma exists_optimal_coloring {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  have hne : {k : ℕ | ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < k}.Nonempty := by
    refine ⟨Fintype.card E, fun e => (Fintype.equivFin E e).val, ?_, fun e => (Fintype.equivFin E e).isLt⟩
    intro e f hef hEq
    exact hef.1 ((Fintype.equivFin E).injective (Fin.ext hEq))
  exact Nat.sInf_mem hne

private lemma vertex_deg_le_chromaticIndex {V E : Type} [Fintype E] (ends : E → Sym2 V) (v : V) :
    (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≤ chromaticIndex ends := by
  obtain ⟨c, hcprop, hclt⟩ := exists_optimal_coloring ends
  let S := Finset.univ.filter (fun e : E => v ∈ ends e)
  have hinj : Set.InjOn c (S : Set E) := by
    intro e he f hf hEq
    by_contra hne
    have hve : v ∈ ends e := (Finset.mem_filter.mp he).2
    have hvf : v ∈ ends f := (Finset.mem_filter.mp hf).2
    exact hcprop e f ⟨hne, v, hve, hvf⟩ hEq
  have hsub : S.image c ⊆ Finset.range (chromaticIndex ends) := by
    intro col hcol
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hcol
    exact Finset.mem_range.mpr (hclt e)
  calc
    S.card = (S.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (chromaticIndex ends)).card := Finset.card_le_card hsub
    _ = chromaticIndex ends := Finset.card_range _

private lemma list_color_on_finset_of_no_core {V E : Type} (ends : E → Sym2 V) (k : ℕ)
    (L : E → Finset ℕ) (hL : ∀ e, k ≤ (L e).card)
    (hno_core : ∀ S : Finset E, S.Nonempty → ∃ e ∈ S, (S.filter (Adj ends e)).card < k) :
    ∀ n : ℕ, ∀ S : Finset E, S.card = n →
      ∃ c : E → ℕ, (∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f) ∧ (∀ e ∈ S, c e ∈ L e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ => 0, by simp, by simp⟩
    · obtain ⟨e, heS, hdeg⟩ := hno_core S hSne
      let S' := S.erase e
      have hcard' : S'.card < n := by
        rw [← hScard]
        exact Finset.card_erase_lt_of_mem heS
      obtain ⟨c', hprop', hmem'⟩ := ih S'.card hcard' S' rfl
      let nbrs := S'.filter (Adj ends e)
      let used := nbrs.image c'
      have hsub : nbrs ⊆ S.filter (Adj ends e) := by
        intro f hf
        have hf' := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hf'.1, hf'.2⟩
      have hused_lt : used.card < (L e).card := calc
        used.card ≤ nbrs.card := Finset.card_image_le
        _ ≤ (S.filter (Adj ends e)).card := Finset.card_le_card hsub
        _ < k := hdeg
        _ ≤ (L e).card := hL e
      have hdiff : (L e \ used).Nonempty := Finset.sdiff_nonempty.mpr (fun h => by
        have := Finset.card_le_card h
        omega)
      obtain ⟨col, hcol⟩ := hdiff
      have hcol_mem : col ∈ L e := (Finset.mem_sdiff.mp hcol).1
      have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
      refine ⟨Function.update c' e col, ?_, ?_⟩
      · intro x hx y hy hxy
        by_cases hxe : x = e
        · subst hxe
          have hye : y ≠ x := hxy.1.symm
          have hy' : y ∈ S' := Finset.mem_erase.mpr ⟨hye, hy⟩
          have hy_nbr : y ∈ nbrs := Finset.mem_filter.mpr ⟨hy', hxy⟩
          simp only [Function.update_self, Function.update_of_ne hye]
          intro hEq
          exact hcol_not (Finset.mem_image.mpr ⟨y, hy_nbr, hEq.symm⟩)
        · by_cases hye : y = e
          · subst hye
            have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxe, hx⟩
            have hx_nbr : x ∈ nbrs := Finset.mem_filter.mpr ⟨hx', adj_symm hxy⟩
            simp only [Function.update_self, Function.update_of_ne hxe]
            intro hEq
            exact hcol_not (Finset.mem_image.mpr ⟨x, hx_nbr, hEq⟩)
          · simp only [Function.update_of_ne hxe, Function.update_of_ne hye]
            exact hprop' x (Finset.mem_erase.mpr ⟨hxe, hx⟩) y (Finset.mem_erase.mpr ⟨hye, hy⟩) hxy
      · intro x hx
        by_cases hxe : x = e
        · subst hxe
          simpa using hcol_mem
        · simpa [Function.update_of_ne hxe] using hmem' x (Finset.mem_erase.mpr ⟨hxe, hx⟩)

/-- Simple graphs with a nonempty `χ'(G)`-core in the line graph, vertex degrees at most
`χ'(G)`, chromatic index at least `4`, more than `2 χ'(G) + 1` edges, and a small colour pot. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    Function.Injective ends →
    (¬ ∃ side : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u, v) → side u ≠ side v) →
    (∀ e f : E, Relation.ReflTransGen (Adj ends) e f) →
    4 ≤ chromaticIndex ends →
    2 * chromaticIndex ends + 1 < Fintype.card E →
    (∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≤ chromaticIndex ends) →
    (∃ S : Finset E, S.Nonempty ∧ ∀ e ∈ S, chromaticIndex ends ≤ (S.filter (Adj ends e)).card) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    (Finset.univ.biUnion L).card < Fintype.card E →
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

/-- Proper multigraphs (having at least one pair of parallel edges) with a nonempty
`χ'(G)`-core in the line graph, vertex degrees at most `χ'(G)`, chromatic index at least `4`,
more than `2 χ'(G) + 1` edges, and a small colour pot. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    ¬ Function.Injective ends →
    (¬ ∃ side : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u, v) → side u ≠ side v) →
    (∀ e f : E, Relation.ReflTransGen (Adj ends) e f) →
    4 ≤ chromaticIndex ends →
    2 * chromaticIndex ends + 1 < Fintype.card E →
    (∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≤ chromaticIndex ends) →
    (∃ S : Finset E, S.Nonempty ∧ ∀ e ∈ S, chromaticIndex ends ≤ (S.filter (Adj ends e)).card) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    (Finset.univ.biUnion L).card < Fintype.card E →
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

theorem main : H1 → H2 → OMA.R_wpc_list_edge_colouring_conjecture_R1_H2_R1.H2 := by
  intro hsimple hmulti V E _ ends hloop hnobip hconn hk hcard L hL hpot
  by_cases hcore :
      ∃ S : Finset E, S.Nonempty ∧ ∀ e ∈ S, chromaticIndex ends ≤ (S.filter (Adj ends e)).card
  · have hdeg : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≤ chromaticIndex ends :=
      vertex_deg_le_chromaticIndex ends
    by_cases hinj : Function.Injective ends
    · exact hsimple V E ends hloop hinj hnobip hconn hk hcard hdeg hcore L hL hpot
    · exact hmulti V E ends hloop hinj hnobip hconn hk hcard hdeg hcore L hL hpot
  · have hno_core : ∀ S : Finset E, S.Nonempty →
        ∃ e ∈ S, (S.filter (Adj ends e)).card < chromaticIndex ends := by
      intro S hSne
      by_contra h
      push Not at h
      exact hcore ⟨S, hSne, h⟩
    obtain ⟨c, hcprop, hcmem⟩ :=
      list_color_on_finset_of_no_core ends (chromaticIndex ends) L (fun e => (hL e).ge)
        hno_core (Finset.univ : Finset E).card Finset.univ rfl
    exact ⟨c, fun e f hef => hcprop e (Finset.mem_univ e) f (Finset.mem_univ f) hef,
      fun e => hcmem e (Finset.mem_univ e)⟩

end OMA.R_wpc_list_edge_colouring_conjecture_R1_H2_R1_H2_R1
