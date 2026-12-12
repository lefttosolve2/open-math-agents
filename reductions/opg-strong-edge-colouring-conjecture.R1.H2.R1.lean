import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1

-- Reduction opg-strong-edge-colouring-conjecture.R1.H2.R1 of step opg-strong-edge-colouring-conjecture.R1.H2
-- Credit: @para1lel

namespace OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R1

open OMA.S_opg_strong_edge_colouring_conjecture

/-- Every finite graph of maximum degree at most `d` is an induced subgraph of a
finite `d`-regular graph. Each round takes two copies and joins the two copies of
each vertex whose degree is below `d`. -/
private lemma regularCompletion (d k : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) → (∀ v, d - G.degree v ≤ k) →
      ∃ (W : Type) (H : SimpleGraph W), Finite W ∧
        (∀ w, (H.neighborSet w).ncard = d) ∧ Nonempty (G ↪g H) := by
  classical
  induction k with
  | zero =>
    intro V _ G _ hle hgap
    refine ⟨V, G, inferInstance, ?_, ⟨RelEmbedding.refl _⟩⟩
    intro v
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset_def]
    have hv := hle v
    have hg := hgap v
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  | succ k ih =>
    intro V _ G _ hle hgap
    let D : SimpleGraph (V × Bool) :=
      { Adj := fun x y => (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨
          (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ G.degree x.1 < d)
        symm := ⟨fun x y h => h.elim
          (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
          (fun h => Or.inr ⟨h.1.symm, Ne.symm h.2.1, h.1 ▸ h.2.2⟩)⟩
        loopless := ⟨fun x h => h.elim (fun h => G.loopless.irrefl x.1 h.2)
          (fun h => h.2.1 rfl)⟩ }
    let _ : DecidableRel D.Adj := Classical.decRel _
    have hdegree (x : V × Bool) :
        D.degree x = G.degree x.1 + if G.degree x.1 < d then 1 else 0 := by
      let A : Finset (V × Bool) := G.neighborFinset x.1 ×ˢ {x.2}
      have hA : A.card = G.degree x.1 := by simp [A]
      have hmem (y : V × Bool) : y ∈ A ↔ x.2 = y.2 ∧ G.Adj x.1 y.1 := by
        simp only [A, Finset.mem_product, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
        exact and_comm.trans (and_congr eq_comm Iff.rfl)
      have hflip (y : V × Bool) : y = (x.1, !x.2) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
        rw [Prod.ext_iff, Bool.eq_not_iff]
        exact and_congr eq_comm ne_comm
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hx : G.degree x.1 < d
      · have heq : D.neighborFinset x = insert (x.1, !x.2) A := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hflip, hmem]
          change (_ ∨ (_ ∧ _ ∧ G.degree x.1 < d)) ↔ _
          simp only [hx, and_true, or_comm]
        have hnot : (x.1, !x.2) ∉ A := by
          rw [hmem]
          exact fun h => G.loopless.irrefl x.1 h.2
        rw [heq, Finset.card_insert_of_notMem hnot, hA, if_pos hx]
      · have heq : D.neighborFinset x = A := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, hmem]
          change (_ ∨ (_ ∧ _ ∧ G.degree x.1 < d)) ↔ _
          simp only [hx, and_false, or_false]
        rw [heq, hA, if_neg hx, Nat.add_zero]
    have hDle (x : V × Bool) : D.degree x ≤ d := by
      rw [hdegree]
      have := hle x.1
      split <;> omega
    have hDgap (x : V × Bool) : d - D.degree x ≤ k := by
      rw [hdegree]
      have := hgap x.1
      split <;> omega
    let e : G ↪g D :=
      { toFun := fun v => (v, false)
        inj' := fun _ _ h => congrArg Prod.fst h
        map_rel_iff' := by
          intro x y
          change D.Adj (x, false) (y, false) ↔ G.Adj x y
          simp [D] }
    obtain ⟨W, H, hW, hH, ⟨f⟩⟩ := ih (V × Bool) D hDle hDgap
    exact ⟨W, H, hW, hH, ⟨e.trans f⟩⟩

/-- Induced embeddings preserve strong edge colourings under restriction. -/
private lemma restrictColouring {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {m : ℕ} (c : H.edgeSet → Fin m) (hc : IsStrongEdgeColouring H c) :
    IsStrongEdgeColouring G (c ∘ f.mapEdgeSet) := by
  intro e e' he hcolour x hx y hy
  have hx' : f x ∈ (f.mapEdgeSet e : Sym2 W) := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  have hy' : f y ∈ (f.mapEdgeSet e' : Sym2 W) := Sym2.mem_map.mpr ⟨y, hy, rfl⟩
  obtain ⟨hne, hnadj⟩ := hc (f.mapEdgeSet e) (f.mapEdgeSet e')
    (fun h => he (f.mapEdgeSet.injective h)) hcolour (f x) hx' (f y) hy'
  exact ⟨fun h => hne (congrArg f h), fun h => hnadj (f.map_adj_iff.mpr h)⟩

/-- The strong edge-colouring bound for regular graphs of even degree at least four. -/
def H1 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → Even d →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsRegularOfDegree d →
      ∃ (m : ℕ) (c : H.edgeSet → Fin m), IsStrongEdgeColouring H c ∧ 4 * m ≤ 5 * d ^ 2

/-- The strong edge-colouring bound for regular graphs of odd degree at least five. -/
def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → Odd d →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsRegularOfDegree d →
      ∃ (m : ℕ) (c : H.edgeSet → Fin m),
        IsStrongEdgeColouring H c ∧ 4 * m + 2 * d ≤ 5 * d ^ 2 + 1

theorem main : H1 → H2 → OMA.R_opg_strong_edge_colouring_conjecture_R1.H2 := by
  intro evenCase oddCase V _ G _ hmin
  classical
  let d := G.maxDegree
  obtain ⟨W, H, hW, hH, ⟨f⟩⟩ := regularCompletion d d V G
    (SimpleGraph.degree_le_maxDegree G) (fun v => Nat.sub_le _ _)
  let _ : Finite W := hW
  let _ : Fintype W := Fintype.ofFinite W
  have hreg : H.IsRegularOfDegree d := by
    intro w
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card,
      SimpleGraph.card_neighborSet_eq_degree] using hH w
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨m, c, hc, hm⟩ := evenCase d hmin he W H hreg
    exact ⟨m, c ∘ f.mapEdgeSet, restrictColouring f c hc, fun _ => hm,
      fun h => (Nat.not_odd_iff_even.mpr he h).elim⟩
  · obtain ⟨m, c, hc, hm⟩ := oddCase d hmin ho W H hreg
    exact ⟨m, c ∘ f.mapEdgeSet, restrictColouring f c hc,
      fun h => (Nat.not_even_iff_odd.mpr ho h).elim, fun _ => hm⟩

end OMA.R_opg_strong_edge_colouring_conjecture_R1_H2_R1
