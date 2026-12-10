import OMAStatements.S_opg_the_borodin_kostochka_conjecture

/-!
# Borodin-Kostochka conjecture: connected-component decomposition and density split

Unconditionally proves:
1. Greedy `(Δ + 1)`-coloring (handling `ω = Δ + 1`) and bipartite `2`-coloring.
2. Full connected-component reduction for `10 ≤ G.maxDegree`: every component of maximum
   degree at most `8` is greedily `9`-colorable (`9 ≤ Δ - 1`), and components of maximum
   degree `9` or `≥ 10` reduce cleanly to the three subgoals below.

Reduces `OMA.S_opg_the_borodin_kostochka_conjecture.main` to three orthogonal hypotheses:
- `H1`: the sharp threshold case `G.maxDegree = 9` (non-bipartite, `ω ≤ 9`),
- `H2`: connected dense non-bipartite graphs with `10 ≤ G.maxDegree` and `2 * |V| ≤ 3 * Δ`,
- `H3`: connected sparse non-bipartite graphs with `10 ≤ G.maxDegree` and `3 * Δ < 2 * |V|`.
-/

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R2

open Classical SimpleGraph

private lemma cliqueNum_le_maxDegree_add_one {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cliqueNum ≤ G.maxDegree + 1 := by
  obtain ⟨s, hs_clq, hs_card⟩ := G.exists_isNClique_cliqueNum
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp at hs_card; omega
  · have hsub : s.erase v ⊆ G.neighborFinset v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      exact (mem_neighborFinset G v w).mpr (hs_clq hv hw.2 hw.1.symm)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, hs_card, G.card_neighborFinset_eq_degree] at hcard
    have := G.degree_le_maxDegree v
    omega

private lemma greedy_colorable {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Colorable (G.maxDegree + 1) := by
  have hS : ∀ S : Finset V, ∃ c : V → Fin (G.maxDegree + 1),
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let used : Finset (Fin (G.maxDegree + 1)) := (s.filter (G.Adj a)).image c
      have hused : used.card < (Finset.univ : Finset (Fin (G.maxDegree + 1))).card := by
        have h1 : used.card ≤ G.maxDegree :=
          (Finset.card_image_le).trans
            ((Finset.card_le_card fun w hw => (mem_neighborFinset G a w).mpr (Finset.mem_filter.mp hw).2).trans
              (by rw [G.card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree a))
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun x => if x = a then col else c x, ?_⟩
      intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl (G.ne_of_adj huv)
      · have hva : v ≠ u := fun h => ha (h ▸ hv)
        simp only [↓reduceIte, if_neg hva]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩, heq.symm⟩)
      · have hua : u ≠ v := fun h => ha (h ▸ hu)
        simp only [if_neg hua, ↓reduceIte]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv.symm⟩, heq⟩)
      · have hua : u ≠ a := fun h => ha (h ▸ hu)
        have hva : v ≠ a := fun h => ha (h ▸ hv)
        simp only [if_neg hua, if_neg hva]
        exact hc u hu v hv huv
  obtain ⟨c, hc⟩ := hS Finset.univ
  exact ⟨Coloring.mk c (fun {u v} huv => hc u (Finset.mem_univ _) v (Finset.mem_univ _) huv)⟩

private lemma induce_component_connected {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce {v : V | G.connectedComponentMk v = C}).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  have : Nonempty {v : V | G.connectedComponentMk v = C} := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (a.2.trans b.2.symm)
  suffices ∀ {x y : V} (w : G.Walk x y) (hx : G.connectedComponentMk x = C)
      (hy : G.connectedComponentMk y = C),
      (G.induce {v : V | G.connectedComponentMk v = C}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from this p a.2 b.2
  intro x y w
  induction w with
  | nil => intro hx _; exact Reachable.refl _
  | @cons u v w huv p ih =>
    intro hu hw
    have hv : G.connectedComponentMk v = C :=
      (ConnectedComponent.sound huv.reachable).symm.trans hu
    have huv' : (G.induce {v : V | G.connectedComponentMk v = C}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    exact huv'.reachable.trans (ih hv hw)

private lemma induce_maxDegree_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Set V) [Fintype P] [DecidableRel (G.induce P).Adj] :
    (G.induce P).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hle : (G.induce P).degree v ≤ G.degree v.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw; rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢; exact hw
    · intro a _ b _ h; exact Subtype.ext h
  exact hle.trans (G.degree_le_maxDegree v.1)

private lemma induce_cliqueNum_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (P : Set V) [Fintype P] :
    (G.induce P).cliqueNum ≤ G.cliqueNum := by
  obtain ⟨s, hs, hsc⟩ := (G.induce P).exists_isNClique_cliqueNum
  have hclq : G.IsClique ((s.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
    intro x hx y hy hne
    rw [Finset.coe_map, Set.mem_image] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact hs ha hb (fun h => hne (congrArg Subtype.val h))
  have hle := SimpleGraph.IsClique.card_le_cliqueNum (tc := hclq)
  rwa [Finset.card_map, hsc] at hle

/-- Threshold case `G.maxDegree = 9` (non-bipartite, `G.cliqueNum ≤ 9`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 9 → G.cliqueNum ≤ 9 → ¬ G.Colorable 2 →
      G.chromaticNumber ≤ ((max 8 G.cliqueNum : ℕ) : ℕ∞)

/-- Connected dense non-bipartite graphs with `10 ≤ G.maxDegree`, `G.cliqueNum ≤ G.maxDegree`,
and `2 * Fintype.card V ≤ 3 * G.maxDegree`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 10 ≤ G.maxDegree → G.cliqueNum ≤ G.maxDegree → ¬ G.Colorable 2 →
    2 * Fintype.card V ≤ 3 * G.maxDegree →
      G.chromaticNumber ≤ ((max (G.maxDegree - 1) G.cliqueNum : ℕ) : ℕ∞)

/-- Connected sparse non-bipartite graphs with `10 ≤ G.maxDegree`, `G.cliqueNum ≤ G.maxDegree`,
and `3 * G.maxDegree < 2 * Fintype.card V`. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 10 ≤ G.maxDegree → G.cliqueNum ≤ G.maxDegree → ¬ G.Colorable 2 →
    3 * G.maxDegree < 2 * Fintype.card V →
      G.chromaticNumber ≤ ((max (G.maxDegree - 1) G.cliqueNum : ℕ) : ℕ∞)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_the_borodin_kostochka_conjecture.main := by
  intro h1 h2 h3 V _ G _ hΔ
  let M : ℕ := max (G.maxDegree - 1) G.cliqueNum
  by_cases h9 : G.maxDegree = 9
  · by_cases hbip : G.Colorable 2
    · exact le_trans hbip.chromaticNumber_le (by exact_mod_cast (by omega : 2 ≤ M))
    · have hω_le := cliqueNum_le_maxDegree_add_one G
      by_cases hω10 : G.cliqueNum = 10
      · exact le_trans (greedy_colorable G).chromaticNumber_le
          (by exact_mod_cast (by dsimp [M]; omega : G.maxDegree + 1 ≤ M))
      · have hres := h1 V G h9 (by omega) hbip
        simpa [M, h9] using hres
  · have h10 : 10 ≤ G.maxDegree := by omega
    suffices hcol : G.Colorable M from hcol.chromaticNumber_le
    have hcomp : ∀ C : G.ConnectedComponent,
        (G.induce {v : V | G.connectedComponentMk v = C}).Colorable M := by
      intro C
      let GC := G.induce {v : V | G.connectedComponentMk v = C}
      have hΔC : GC.maxDegree ≤ G.maxDegree := induce_maxDegree_le G _
      have hωC : GC.cliqueNum ≤ G.cliqueNum := induce_cliqueNum_le G _
      by_cases hle8 : GC.maxDegree ≤ 8
      · exact (greedy_colorable GC).mono (by dsimp [M]; omega)
      · by_cases hbip : GC.Colorable 2
        · exact hbip.mono (by dsimp [M]; omega)
        · have hωC_le := cliqueNum_le_maxDegree_add_one GC
          by_cases htop : GC.cliqueNum = GC.maxDegree + 1
          · exact (greedy_colorable GC).mono (by dsimp [M]; omega)
          · by_cases hC9 : GC.maxDegree = 9
            · have hχ := h1 _ GC hC9 (by omega) hbip
              have hcolC : GC.Colorable (max 8 GC.cliqueNum) :=
                (GC.chromaticNumber_le_iff_colorable).mp (by simpa using hχ)
              exact hcolC.mono (by dsimp [M]; omega)
            · have hC10 : 10 ≤ GC.maxDegree := by omega
              have hconn : GC.Connected := induce_component_connected G C
              have hχ : GC.chromaticNumber ≤ ((max (GC.maxDegree - 1) GC.cliqueNum : ℕ) : ℕ∞) := by
                by_cases hdense : 2 * Fintype.card {v : V | G.connectedComponentMk v = C} ≤ 3 * GC.maxDegree
                · exact h2 _ GC hconn hC10 (by omega) hbip hdense
                · exact h3 _ GC hconn hC10 (by omega) hbip (by omega)
              have hcolC : GC.Colorable (max (GC.maxDegree - 1) GC.cliqueNum) :=
                (GC.chromaticNumber_le_iff_colorable).mp (by simpa using hχ)
              exact hcolC.mono (by dsimp [M]; omega)
    let colC := fun C => Classical.choice (hcomp C)
    refine ⟨Coloring.mk (fun v => colC (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
    intro u v huv
    have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound huv.reachable
    have hcast : ∀ C₁ C₂ (h : C₁ = C₂) (x : V) (hx₁ : G.connectedComponentMk x = C₁)
        (hx₂ : G.connectedComponentMk x = C₂),
        colC C₂ ⟨x, hx₂⟩ = colC C₁ ⟨x, hx₁⟩ := by
      intro C₁ C₂ h x hx₁ hx₂
      subst h; rfl
    rw [hcast (G.connectedComponentMk u) (G.connectedComponentMk v) hC v hC.symm rfl]
    exact (colC (G.connectedComponentMk u)).valid huv

end OMA.R_opg_the_borodin_kostochka_conjecture_R2
