import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H2_R1

/-!
The parity of the edge count on a triple is invariant under vertex switching.
In a putative matched deck, every card isomorphism therefore fixes each vertex
fixed by the two-graph automorphism group. An edge between such vertices is
visible in all but two cards, so the two original graphs agree on that edge.
Three fixed vertices identify a switch center by two incident edges and hence
give reconstruction. With exactly two fixed vertices, a nontrivial mate must
be the double switch at those vertices, up to isomorphism.
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_switching_reconstruction_conjecture
open OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1
open scoped Classical

private theorem switch_preserves_triangle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x a b c : V) :
    (((switch G x).Adj a b ↔ (switch G x).Adj b c) ↔ (switch G x).Adj c a) ↔
      ((G.Adj a b ↔ G.Adj b c) ↔ G.Adj c a) := by
  by_cases ab : a = b
  · subst b
    simp [(switch G x).adj_comm c a, G.adj_comm c a]
  by_cases bc : b = c
  · subst c
    simp [(switch G x).adj_comm b a, G.adj_comm b a]
  by_cases ca : c = a
  · subst c
    simp [(switch G x).adj_comm b a, G.adj_comm b a]
  have between (a b : V) (ne : a ≠ b) :
      (switch G x).Adj a b ↔ (if a = x ∨ b = x then ¬ G.Adj a b else G.Adj a b) :=
    (switch_adj G x a b).trans (and_iff_right ne)
  rw [between a b ab, between b c bc, between c a ca]
  by_cases ax : a = x
  · have bx : b ≠ x := fun hit => ab (ax.trans hit.symm)
    have cx : c ≠ x := fun hit => ca (hit.trans ax.symm)
    rw [if_pos (Or.inl ax), if_neg (not_or.mpr ⟨bx, cx⟩), if_pos (Or.inr ax)]
    tauto
  · by_cases bx : b = x
    · have cx : c ≠ x := fun hit => bc (bx.trans hit.symm)
      rw [if_pos (Or.inr bx), if_pos (Or.inl bx), if_neg (not_or.mpr ⟨cx, ax⟩)]
      tauto
    · by_cases cx : c = x
      · rw [if_neg (not_or.mpr ⟨ax, bx⟩), if_pos (Or.inr cx), if_pos (Or.inl cx)]
        tauto
      · rw [if_neg (not_or.mpr ⟨ax, bx⟩), if_neg (not_or.mpr ⟨bx, cx⟩),
          if_neg (not_or.mpr ⟨cx, ax⟩)]

private theorem edge_between_fixed_vertices {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (large : 5 ≤ Fintype.card V) (σ : V ≃ V) {a b : V} (ab : a ≠ b)
    (cardEdges : ∀ x,
      (if a = x ∨ b = x then ¬ G.Adj a b else G.Adj a b) ↔
      (if a = σ x ∨ b = σ x then ¬ H.Adj a b else H.Adj a b)) :
    G.Adj a b ↔ H.Adj a b := by
  by_contra different
  have covered : (Finset.univ : Finset V) ⊆ {a, b} ∪ {σ.symm a, σ.symm b} := by
    intro x _
    by_cases hit : a = x ∨ b = x
    · rcases hit with h | h <;> simp [h]
    have imageHit : a = σ x ∨ b = σ x := by
      by_contra miss
      apply different
      simpa only [if_neg hit, if_neg miss] using cardEdges x
    rcases imageHit with h | h
    · have hx : σ.symm a = x := by simp [h]
      simp [hx]
    · have hx : σ.symm b = x := by simp [h]
      simp [hx]
  have count := (Finset.card_le_card covered).trans (Finset.card_union_le _ _)
  have other : σ.symm a ≠ σ.symm b := fun h => ab (σ.symm.injective h)
  simp [ab, other] at count
  omega

/-- The remaining configurations with at most one vertex fixed by all
automorphisms of the associated two-graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    16 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    ∀ (A : Matrix V V ℚ), (∀ x y, A x y = if x = y then 0 else if G.Adj x y then 1 else -1) →
    ∀ u v : V, u ≠ v → ¬ Irreducible A.charpoly →
    (∀ r < Fintype.card V, (∑ x, ∑ y, (if x = u ∨ x = v then (1 : ℚ) else 0) * (A ^ r) x y *
      (1 - (if y = u ∨ y = v then 1 else 0))) = 0) →
    (let odd (a b c : V) : Prop := (G.Adj a b ↔ G.Adj b c) ↔ G.Adj c a
     let fixed (z : V) := ∀ p : V ≃ V, (∀ a b c, odd (p a) (p b) (p c) ↔ odd a b c) → p z = z
     ∀ a b, fixed a → fixed b → a = b) →
    (∃ σ : V ≃ V, ∀ x, Nonempty (switch G x ≃g switch (switch (switch G u) v) (σ x))) →
    Nonempty (G ≃g switch (switch G u) v)

/-- The double switch at the two vertices individually fixed by the
two-graph automorphism group. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    16 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    ∀ (A : Matrix V V ℚ), (∀ x y, A x y = if x = y then 0 else if G.Adj x y then 1 else -1) →
    ∀ u v : V, u ≠ v → ¬ Irreducible A.charpoly →
    (∀ r < Fintype.card V, (∑ x, ∑ y, (if x = u ∨ x = v then (1 : ℚ) else 0) * (A ^ r) x y *
      (1 - (if y = u ∨ y = v then 1 else 0))) = 0) →
    (let odd (a b c : V) : Prop := (G.Adj a b ↔ G.Adj b c) ↔ G.Adj c a
     let fixed (z : V) := ∀ p : V ≃ V, (∀ a b c, odd (p a) (p b) (p c) ↔ odd a b c) → p z = z
     fixed u ∧ fixed v ∧ ∀ z, fixed z → z = u ∨ z = v) →
    (∃ σ : V ≃ V, ∀ x, Nonempty (switch G x ≃g switch (switch (switch G u) v) (σ x))) →
    Nonempty (G ≃g switch (switch G u) v)

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1.H2 := by
  classical
  intro smallFixed doubleFixed V _ _ G _ large divisible A hA u v uv reducible moments deck
  let H := switch (switch G u) v
  obtain ⟨σ, cards⟩ := deck
  let odd (T : SimpleGraph V) (a b c : V) : Prop := (T.Adj a b ↔ T.Adj b c) ↔ T.Adj c a
  let fixed (z : V) := ∀ p : V ≃ V, (∀ a b c, odd G (p a) (p b) (p c) ↔ odd G a b c) → p z = z
  have sw (T : SimpleGraph V) [DecidableRel T.Adj] (x a b c : V) :
      odd (switch T x) a b c ↔ odd T a b c :=
    switch_preserves_triangle T x a b c
  have oddH (a b c : V) : odd H a b c ↔ odd G a b c :=
    (sw (switch G u) v a b c).trans (sw G u a b c)
  have fixCard {x y z : V} (f : switch G x ≃g switch H y) (hz : fixed z) : f z = z := by
    apply hz f.toEquiv
    intro a b c
    change odd G (f a) (f b) (f c) ↔ odd G a b c
    rw [← oddH (f a) (f b) (f c), ← sw H y (f a) (f b) (f c), ← sw G x a b c]
    simp [odd, f.map_rel_iff]
  have cardEdges {a b : V} (ab : a ≠ b) (ha : fixed a) (hb : fixed b) (x : V) :
      (if a = x ∨ b = x then ¬ G.Adj a b else G.Adj a b) ↔
      (if a = σ x ∨ b = σ x then ¬ H.Adj a b else H.Adj a b) := by
    obtain ⟨f⟩ := cards x
    have relation : (switch H (σ x)).Adj (f a) (f b) ↔ (switch G x).Adj a b := f.map_rel_iff
    rw [fixCard f ha, fixCard f hb] at relation
    simpa [switch_adj, ab] using relation.symm
  have center {a b : V} (ab : a ≠ b) (ha : fixed a) (hb : fixed b) : σ a = a ∨ σ a = b := by
    by_contra missed
    have avoid : ¬ (a = σ a ∨ b = σ a) := fun h => missed (h.imp Eq.symm Eq.symm)
    have comparison := cardEdges ab ha hb a
    have edge := edge_between_fixed_vertices (by omega) σ ab (cardEdges ab ha hb)
    have bad : ¬ G.Adj a b ↔ G.Adj a b := by simpa [avoid, ← edge] using comparison
    tauto
  have aligned {a : V} (ha : fixed a) (same : σ a = a) : Nonempty (G ≃g H) := by
    obtain ⟨f⟩ := cards a
    have inv := iso_switch f a
    rw [fixCard f ha, same, switch_twice, switch_twice] at inv
    exact inv
  by_cases unique : ∀ a b, fixed a → fixed b → a = b
  · exact smallFixed V G large divisible A hA u v uv reducible moments unique ⟨σ, cards⟩
  push Not at unique
  obtain ⟨a, b, ha, hb, ab⟩ := unique
  rcases center ab ha hb with same | paired
  · exact aligned ha same
  have onlyFixed (z : V) (hz : fixed z) : z = a ∨ z = b := by
    by_contra neither
    push Not at neither
    rcases center (Ne.symm neither.1) ha hz with same | hz'
    · exact ab (same.symm.trans paired)
    · exact neither.2 (hz'.symm.trans paired)
  obtain ⟨f⟩ := cards a
  have partner := iso_switch f b
  rw [fixCard f hb, paired, switch_twice] at partner
  obtain ⟨g⟩ := partner
  have transport : ∃ τ : V ≃ V, ∀ x,
      Nonempty (switch G x ≃g switch (switch (switch G a) b) (τ x)) := by
    refine ⟨σ.trans g.symm.toEquiv, ?_⟩
    intro x
    obtain ⟨left⟩ := cards x
    obtain ⟨right⟩ := iso_switch g.symm (σ x)
    exact ⟨left.trans right⟩
  let S (T : SimpleGraph V) : Matrix V V ℚ :=
    Matrix.of (fun x y => if x = y then 0 else if T.Adj x y then 1 else -1)
  have sign (T : SimpleGraph V) (x y : V) : S T x y = if x = y then 0 else if T.Adj x y then 1 else -1 := rfl
  have sameA : A = S G := by
    ext x y
    rw [hA x y, sign G x y]
    by_cases eq : x = y <;> by_cases adj : G.Adj x y <;> simp [eq, adj]
  have pairedMoments (r : ℕ) :
      (∑ x, ∑ y, (if x = a ∨ x = b then (1 : ℚ) else 0) * (A ^ r) x y *
        (1 - (if y = a ∨ y = b then 1 else 0))) = 0 := by
    rw [sameA]
    exact partner_moments sign G H (by omega) σ cards a b ab g r
  obtain ⟨back⟩ := doubleFixed V G large divisible A hA a b ab reducible (fun r _ => pairedMoments r)
    ⟨ha, hb, onlyFixed⟩ transport
  exact ⟨back.trans g⟩

end OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1_H2_R1
