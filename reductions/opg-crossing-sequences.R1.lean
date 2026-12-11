import OMAStatements.S_opg_crossing_sequences

/-!
# Weighted drawings for crossing sequences

At an ordinary crossing of edges of weights `p` and `q`, the weighted drawing
pays `p * q`. To simulate the weights, replace every edge of weight `w` by `w`
length-two paths with distinct internal vertices. This is the thick-edge gadget
of DeVos, Mohar and Šámal (arXiv:0911.0452, Section 2).
-/

namespace OMA.R_opg_crossing_sequences_R1

open OMA.S_opg_crossing_sequences
open scoped BigOperators

private noncomputable def weightedCost {v : ℕ} {G : SimpleGraph (Fin v)}
    {S : ClosedSurface} (w : Edge G → ℕ) (D : Drawing G S.space)
    (hfin : D.crossings.Finite) : ℕ := by
  classical
  letI : Fintype (Edge G) := Fintype.ofFinite _
  exact ∑ x ∈ hfin.toFinset,
    ∏ e ∈ (Finset.univ.filter fun e : Edge G => x ∈ D.edgeImage e), w e

private def WeightedFeasible {v : ℕ} (G : SimpleGraph (Fin v)) (w : Edge G → ℕ)
    (kind : SurfaceKind) (g b : ℕ) : Prop :=
  ∃ (S : ClosedSurface) (D : Drawing G S.space) (hfin : D.crossings.Finite),
    HasGenus S kind g ∧ D.HasOrdinaryCrossings ∧ weightedCost w D hfin ≤ b

private abbrev CableVertex {v : ℕ} {G : SimpleGraph (Fin v)} (w : Edge G → ℕ) :=
  Fin v ⊕ (Σ e : Edge G, Fin (w e))

private def cableIncidence {v : ℕ} {G : SimpleGraph (Fin v)} (w : Edge G → ℕ) :
    CableVertex w → CableVertex w → Prop
  | .inl u, .inr ⟨e, _⟩ => u = e.1.1 ∨ u = e.1.2
  | _, _ => False

private noncomputable def cableGraph {v : ℕ} {G : SimpleGraph (Fin v)} (w : Edge G → ℕ) :
    SimpleGraph (Fin (Nat.card (CableVertex w))) :=
  (SimpleGraph.fromRel (cableIncidence w)).comap (Finite.equivFin (CableVertex w)).symm

private def UnweightedFeasible {v : ℕ} (G : SimpleGraph (Fin v))
    (kind : SurfaceKind) (g b : ℕ) : Prop :=
  ∃ c ≤ b, HasDrawingWithCrossings G kind g c

/-- Construct a positive integral weighted graph with the prescribed minimum costs. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℕ), StrictAnti a → a (Fin.last n) = 0 →
    ∀ kind : SurfaceKind, ∃ (v : ℕ) (G : SimpleGraph (Fin v)) (w : Edge G → ℕ),
      (∀ e, 0 < w e) ∧
      ∀ (i : Fin (n + 1)) (b : ℕ), WeightedFeasible G w kind i.val b ↔ a i ≤ b

/-- Expanding the weighted edges into length-two paths respects the crossing budget. -/
def H2 : Prop :=
  ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (w : Edge G → ℕ), (∀ e, 0 < w e) →
    ∀ (kind : SurfaceKind) (g b : ℕ),
      WeightedFeasible G w kind g b → UnweightedFeasible (cableGraph w) kind g b

/-- A drawing of the expanded graph gives a weighted drawing within the same budget. -/
def H3 : Prop :=
  ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (w : Edge G → ℕ), (∀ e, 0 < w e) →
    ∀ (kind : SurfaceKind) (g b : ℕ),
      UnweightedFeasible (cableGraph w) kind g b → WeightedFeasible G w kind g b

theorem main :
    H1 → H2 → H3 → type_of% @OMA.S_opg_crossing_sequences.main := by
  intro h1 h2 h3 n a ha hzero kind
  obtain ⟨v, G, w, hpos, hprofile⟩ := h1 n a ha hzero kind
  refine ⟨_, cableGraph w, fun i => ?_⟩
  have minimum : ∀ c, HasDrawingWithCrossings (cableGraph w) kind i.val c → a i ≤ c :=
    fun c hc => (hprofile i c).1 (h3 v G w hpos kind i.val c ⟨c, le_rfl, hc⟩)
  obtain ⟨c, hle, hd⟩ :=
    h2 v G w hpos kind i.val (a i) ((hprofile i (a i)).2 le_rfl)
  have heq : c = a i := le_antisymm hle (minimum c hd)
  exact ⟨heq ▸ hd, minimum⟩

end OMA.R_opg_crossing_sequences_R1
