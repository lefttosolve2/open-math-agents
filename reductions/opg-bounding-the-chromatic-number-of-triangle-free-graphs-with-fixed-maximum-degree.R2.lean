import OMAStatements.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree
import Mathlib

/-!
Reduction of the Kostochka–Reed chromatic number bound for triangle-free graphs
(`opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree`) to
connected, non-bipartite, triangle-free graphs of maximum degree `Δ ≥ 4` and minimum degree at
least `⌈Δ/2⌉ + 2`.

We prove unconditionally:
1. Triangle-freeness (`G.CliqueFree 3`) and maximum degree upper bounds are hereditary under
   induced subgraphs.
2. Any vertex of degree strictly smaller than `k` can be peeled inductively from a `k`-coloring;
   since `Δ < (Δ + 1) / 2 + 2` for every `Δ ≤ 3`, this automatically discharges all `Δ ≤ 3`.
3. `2`-colorable graphs and disconnected graphs assemble directly into `((Δ + 1) / 2 + 2)`-
   colorings by strong induction on `|V|`.
4. For `Δ ∈ {4, 5}`, the minimum-degree condition `(Δ + 1) / 2 + 2 ≤ G.degree v` forces exact
   `Δ`-regularity (`∀ v, G.degree v = G.maxDegree`) and target color bound `G.maxDegree`.

The remaining frontier splits into the regular small-degree cases `4 ≤ Δ ≤ 5` (`H1`) and
`6 ≤ Δ` (`H2`).
-/

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2

open SimpleGraph
open scoped Classical

private lemma cliqueFree_induce {V : Type} {G : SimpleGraph V} {n : ℕ} (S : Set V)
    (hcf : G.CliqueFree n) : (G.induce S).CliqueFree n := by
  intro T hT
  have hinj : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
  refine hcf (T.image Subtype.val) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hT.1 ha hb (fun h => hxy (congrArg Subtype.val h))
  · rw [Finset.card_image_of_injective T hinj, hT.2]

private lemma maxDegree_induce_le {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hinj : Function.Injective (Subtype.val : S → V) := Subtype.val_injective
  have hsub : ((G.induce S).neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.1 := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact (G.mem_neighborFinset v.1 w.1).mpr (((G.induce S).mem_neighborFinset v w).mp hw)
  have hcard : (G.induce S).degree v ≤ G.degree v.1 := by
    rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card hsub
  exact hcard.trans (G.degree_le_maxDegree v.1)

private lemma colorable_of_peel {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {v : V}
    (hlt : G.degree v < k) (hsub : (G.induce {x : V | x ≠ v}).Colorable k) :
    G.Colorable k := by
  classical
  obtain ⟨f⟩ := hsub
  let used : Finset (Fin k) :=
    (G.neighborFinset v).attach.image (fun u =>
      f ⟨u.1, (G.ne_of_adj ((G.mem_neighborFinset v u.1).mp u.2)).symm⟩)
  have hused : used.card < Fintype.card (Fin k) := by
    calc
      used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = (G.neighborFinset v).card := Finset.card_attach
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ < k := hlt
      _ = Fintype.card (Fin k) := (Fintype.card_fin k).symm
  have hex : ∃ c : Fin k, c ∉ used := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ used from fun x _ => hall x)
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨cv, hcv⟩ := hex
  refine ⟨⟨fun x => if hx : x = v then cv else f ⟨x, hx⟩, ?_⟩⟩
  intro a b hab
  by_cases hav : a = v
  · subst hav
    have hbv : b ≠ a := (G.ne_of_adj hab).symm
    simp only [dite_true, dif_neg hbv]
    intro hEq
    have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
    exact hcv (Finset.mem_image.mpr ⟨⟨b, hb_mem⟩, Finset.mem_attach _ _, hEq.symm⟩)
  · by_cases hbv : b = v
    · subst hbv
      simp only [dif_neg hav, dite_true]
      intro hEq
      have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
      exact hcv (Finset.mem_image.mpr ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, hEq⟩)
    · simp only [dif_neg hav, dif_neg hbv]
      exact f.valid (show (G.induce {x : V | x ≠ v}).Adj ⟨a, hav⟩ ⟨b, hbv⟩ from hab)

private lemma colorable_of_components {V : Type} (G : SimpleGraph V) (k : ℕ)
    (hcomp : ∀ C : G.ConnectedComponent,
      (G.induce {v : V | G.connectedComponentMk v = C}).Colorable k) :
    G.Colorable k := by
  let fC : ∀ C : G.ConnectedComponent,
      (G.induce {v : V | G.connectedComponentMk v = C}).Coloring (Fin k) :=
    fun C => Classical.choice (hcomp C)
  have hcast : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (x : V)
      (hx : G.connectedComponentMk x = C₁),
      fC C₁ ⟨x, hx⟩ = fC C₂ ⟨x, hx.trans h⟩ := by
    rintro C _ rfl x hx
    rfl
  refine ⟨⟨fun v => fC (G.connectedComponentMk v) ⟨v, rfl⟩, ?_⟩⟩
  intro u v huv
  have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.sound huv.reachable
  have hval := (fC (G.connectedComponentMk u)).valid
    (show (G.induce {x : V | G.connectedComponentMk x = G.connectedComponentMk u}).Adj
      ⟨u, rfl⟩ ⟨v, hC.symm⟩ from huv)
  rw [hcast hC v hC.symm] at hval
  exact hval

/-- Small regular cases (`4 ≤ Δ ≤ 5`): every connected, non-bipartite, triangle-free `Δ`-regular
graph is `Δ`-colorable. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → G.Connected → ¬ G.Colorable 2 →
    4 ≤ G.maxDegree → G.maxDegree ≤ 5 →
    (∀ v : V, G.degree v = G.maxDegree) →
    G.Colorable G.maxDegree

/-- Higher maximum degrees (`6 ≤ Δ`): every connected, non-bipartite, triangle-free graph of
maximum degree `Δ ≥ 6` and minimum degree at least `(Δ + 1) / 2 + 2` is `((Δ + 1) / 2 + 2)`-
colorable. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.CliqueFree 3 → G.Connected → ¬ G.Colorable 2 →
    6 ≤ G.maxDegree →
    (∀ v : V, (G.maxDegree + 1) / 2 + 2 ≤ G.degree v) →
    G.Colorable ((G.maxDegree + 1) / 2 + 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree.main := by
  intro h1 h2 V _ G instDec hcf
  have reduce_all : ∀ n : ℕ, ∀ (W : Type) [Fintype W], Fintype.card W = n →
      ∀ (H : SimpleGraph W) [DecidableRel H.Adj], H.CliqueFree 3 →
        H.Colorable ((H.maxDegree + 1) / 2 + 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ hcard H _ hcfH
      by_cases h2col : H.Colorable 2
      · exact h2col.mono (by omega)
      · by_cases hlow : ∃ v : W, H.degree v < (H.maxDegree + 1) / 2 + 2
        · obtain ⟨v, hv⟩ := hlow
          let S : Set W := {x : W | x ≠ v}
          have hcardS : Fintype.card S < n := by
            rw [← hcard]
            have hsub : (Finset.univ.filter (fun x : W => x ∈ S)) ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
              have : v ∈ Finset.univ.filter (fun x : W => x ∈ S) := by rw [hEq]; exact Finset.mem_univ v
              exact (Finset.mem_filter.mp this).2 rfl
            have hlt := Finset.card_lt_card hsub
            simpa [Fintype.card_subtype] using hlt
          have hsub := ih (Fintype.card S) hcardS S rfl (H.induce S) (cliqueFree_induce S hcfH)
          have hmd : (H.induce S).maxDegree ≤ H.maxDegree := maxDegree_induce_le H S
          have hmono : ((H.induce S).maxDegree + 1) / 2 + 2 ≤ (H.maxDegree + 1) / 2 + 2 :=
            Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right hmd 1)) 2
          exact colorable_of_peel hv (hsub.mono hmono)
        · push Not at hlow
          have hmin : ∀ v : W, (H.maxDegree + 1) / 2 + 2 ≤ H.degree v := hlow
          by_cases hconn : H.Connected
          · have hne : Nonempty W := hconn.nonempty
            obtain ⟨v₀⟩ := hne
            have hdeg4 : 4 ≤ H.maxDegree := by
              have h1 := hmin v₀
              have h2 := H.degree_le_maxDegree v₀
              omega
            by_cases hle5 : H.maxDegree ≤ 5
            · have hreg : ∀ v : W, H.degree v = H.maxDegree := by
                intro v
                have h1 := hmin v
                have h2 := H.degree_le_maxDegree v
                omega
              have hEqk : H.maxDegree = (H.maxDegree + 1) / 2 + 2 := by omega
              rw [← hEqk]
              exact h1 W H hcfH hconn h2col hdeg4 hle5 hreg
            · exact h2 W H hcfH hconn h2col (by omega) hmin
          · apply colorable_of_components H ((H.maxDegree + 1) / 2 + 2)
            intro C
            let S : Set W := {v : W | H.connectedComponentMk v = C}
            have hcardS : Fintype.card S < n := by
              rw [← hcard]
              have hne_all : ∃ w : W, w ∉ S := by
                by_contra hall
                push Not at hall
                apply hconn
                obtain ⟨v₀, _⟩ := C.exists_rep
                have : Nonempty W := ⟨v₀⟩
                exact ⟨fun a b => ConnectedComponent.exact ((hall a).trans (hall b).symm)⟩
              obtain ⟨w, hw⟩ := hne_all
              have hsub : (Finset.univ.filter (fun v : W => v ∈ S)) ⊂ Finset.univ := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
                have : w ∈ Finset.univ.filter (fun v : W => v ∈ S) := by rw [hEq]; exact Finset.mem_univ w
                exact hw (Finset.mem_filter.mp this).2
              have hlt := Finset.card_lt_card hsub
              simpa [Fintype.card_subtype] using hlt
            have hsub := ih (Fintype.card S) hcardS S rfl (H.induce S) (cliqueFree_induce S hcfH)
            have hmd : (H.induce S).maxDegree ≤ H.maxDegree := maxDegree_induce_le H S
            have hmono : ((H.induce S).maxDegree + 1) / 2 + 2 ≤ (H.maxDegree + 1) / 2 + 2 :=
              Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right hmd 1)) 2
            exact hsub.mono hmono
  exact (reduce_all (Fintype.card V) V rfl G hcf).chromaticNumber_le

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2
