import OMAReductions.R_Erdos713_erdos_713_parts_i_R4_H2_R1

/-!
Proof of `Erdos713.erdos_713.parts.i.R4.H2.R1.H1`.

Given a connected, non-acyclic, bipartite graph `J` on `[Fintype V]` with `∀ v, 2 ≤ J.degree v`:
1. Using `e := Fintype.equivFin V`, transport `J` via the graph isomorphism
   `iso : J ≃g J.map e.toEmbedding`.
2. Isomorphism preserves bipartiteness (`Colorable.of_hom`), connectedness (`Connected`),
   non-acyclicity (transporting any cycle walk along `iso`), degrees (`iso.degree_eq`), and
   `extremalNumber` (via `iso.toCopy.isContained.extremalNumber_le` in both directions).
3. For the `4 ≤ r` bound: since `J'` is connected, `Fin r` is nonempty (`v₀ : Fin r`); `deg v₀ ≥ 2`
   gives two distinct neighbors `u ≠ w` of `v₀`, which share the opposite color to `v₀` in a
   `2`-coloring `c : J'.Coloring (Fin 2)`. Since `deg u ≥ 2`, `u` has a neighbor `z ≠ v₀`, which
   must have `c z ≠ c u = c w`, forcing `{v₀, u, w, z}` to have `4` distinct vertices (`4 ≤ r`).
   Handshaking then gives `2 * |E(J')| = ∑ v, deg v ≥ 2 * r ≥ 8`, so `4 ≤ |E(J')|`.
-/

namespace OMA.P_Erdos713_erdos_713_parts_i_R4_H2_R1_H1

open SimpleGraph Finset
open scoped Classical

private lemma four_le_card_of_bipartite_minDeg {r : ℕ} (J : SimpleGraph (Fin r))
    (hne : Nonempty (Fin r)) (hbip : J.IsBipartite) (hdeg : ∀ v, 2 ≤ J.degree v) :
    4 ≤ r ∧ 4 ≤ J.edgeFinset.card := by
  obtain ⟨v₀⟩ := hne
  obtain ⟨c⟩ := hbip
  have h1 : 1 < (J.neighborFinset v₀).card := by
    rw [card_neighborFinset_eq_degree]; exact hdeg v₀
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp h1
  rw [mem_neighborFinset] at hu hw
  have h2 : 1 < (J.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]; exact hdeg u
  obtain ⟨z, hz, hzv₀⟩ := Finset.exists_mem_ne h2 v₀
  rw [mem_neighborFinset] at hz
  have hcu : c u ≠ c v₀ := c.valid hu.symm
  have hcw : c w ≠ c v₀ := c.valid hw.symm
  have hcz : c z ≠ c u := c.valid hz.symm
  have hcuw : c u = c w := by
    have h0 := (c v₀).isLt; have h1' := (c u).isLt; have h2' := (c w).isLt
    ext
    have hne1 : (c u).val ≠ (c v₀).val := fun h => hcu (Fin.ext h)
    have hne2 : (c w).val ≠ (c v₀).val := fun h => hcw (Fin.ext h)
    omega
  have hzw : z ≠ w := fun h => hcz (h ▸ hcuw.symm)
  have hzu : z ≠ u := fun h => hcz (h ▸ rfl)
  have hv₀u : v₀ ≠ u := J.ne_of_adj hu
  have hv₀w : v₀ ≠ w := J.ne_of_adj hw
  have h4 : 4 ≤ r := by
    let S : Finset (Fin r) := {v₀, u, w, z}
    have hcard : S.card = 4 := by
      have h_v₀ : v₀ ∉ ({u, w, z} : Finset (Fin r)) := by
        simp [hv₀u, hv₀w, hzv₀.symm]
      have h_u : u ∉ ({w, z} : Finset (Fin r)) := by
        simp [huw, hzu.symm]
      have h_w : w ∉ ({z} : Finset (Fin r)) := by
        simp [hzw.symm]
      simp only [S, card_insert_of_notMem h_v₀, card_insert_of_notMem h_u,
        card_insert_of_notMem h_w, card_singleton]
    have hle : S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (subset_univ S)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hhand := J.sum_degrees_eq_twice_card_edges
  have hsum : 2 * r ≤ ∑ v : Fin r, J.degree v := by
    calc 2 * r = ∑ _v : Fin r, 2 := by simp [mul_comm]
      _ ≤ ∑ v : Fin r, J.degree v := Finset.sum_le_sum fun v _ => hdeg v
  exact ⟨h4, by omega⟩

end OMA.P_Erdos713_erdos_713_parts_i_R4_H2_R1_H1

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R4_H2_R1.H1 := by
  intro V _ J hbip hconn hcyc hdeg
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let J' : SimpleGraph (Fin (Fintype.card V)) := J.comap e.symm
  let iso : J ≃g J' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [J'] }
  have hbip' : J'.IsBipartite := SimpleGraph.Colorable.of_hom iso.symm.toHom hbip
  obtain ⟨v₀⟩ := hconn.nonempty
  haveI : Nonempty (Fin (Fintype.card V)) := ⟨e v₀⟩
  have hconn' : J'.Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    refine ⟨(p.map iso.toHom).copy ?_ ?_⟩ <;> simp [iso]
  have hcyc' : ¬ J'.IsAcyclic := by
    intro hacyc
    apply hcyc
    intro v p hp
    exact hacyc (p.map iso.toHom) (hp.map iso.injective)
  have hdeg' : ∀ v, 2 ≤ J'.degree v := by
    intro v
    have h1 : J.degree (e.symm v) = J'.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        simpa [J'] using hw
      · intro w₁ _ w₂ _ hEq
        exact e.injective hEq
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hw
    rw [← h1]
    exact hdeg (e.symm v)
  have h4 := OMA.P_Erdos713_erdos_713_parts_i_R4_H2_R1_H1.four_le_card_of_bipartite_minDeg
    J' ⟨e v₀⟩ hbip' hdeg'
  refine ⟨Fintype.card V, J', h4.1, h4.2, hbip', hconn', hcyc', hdeg', fun n => ?_⟩
  have hc1 : SimpleGraph.IsContained J J' := ⟨iso.toCopy⟩
  have hc2 : SimpleGraph.IsContained J' J := ⟨iso.symm.toCopy⟩
  exact le_antisymm (hc1.extremalNumber_le (n := n)) (hc2.extremalNumber_le (n := n))
