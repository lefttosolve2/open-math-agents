import FormalConjectures.ErdosProblems.«60»

-- Reduction Erdos60.erdos_60.variants.two_copies.R5
-- Credit: @para1lel

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R5
open SimpleGraph Filter

/-- Delete a vertex on the unique square. Its two cycle neighbors and its opposite
    vertex give the unique unordered pair with a common neighbor in the attachment. -/
def H1 : Prop := ∀ n (G : SimpleGraph (Fin n)),
  Nat.card {H : G.Subgraph // Nonempty (H.coe ≃g cycleGraph 4)} = 1 →
  ∃ (V : Type) (_ : Finite V) (F : SimpleGraph V) (S : Finset V),
    n = Nat.card V + 1 ∧ (cycleGraph 4).Free F ∧
    Nat.card G.edgeSet = Nat.card F.edgeSet + S.card ∧
    Nat.card (Σ t : V, {p : Sym2 V // ¬p.IsDiag ∧ ∀ x ∈ p, x ∈ S ∧ F.Adj t x}) = 1

/-- Removing one endpoint leaves an independent attachment. The removed endpoint
    shares a common neighbor with exactly one vertex of the remaining set. -/
def H2 : Prop := ∀ (V : Type) [Finite V] (F : SimpleGraph V) (S : Finset V),
  Nat.card (Σ t : V, {p : Sym2 V // ¬p.IsDiag ∧ ∀ x ∈ p, x ∈ S ∧ F.Adj t x}) = 1 →
  ∃ (I : Finset V) (a : V), a ∉ I ∧ S.card = I.card + 1 ∧
    (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ ∃ t, F.Adj t x ∧ F.Adj t y) ∧
    ∃! b : V, b ∈ I ∧ ∃ t, F.Adj t a ∧ F.Adj t b

/-- For large orders, adjoining an independent attachment with such a private
    neighbor falls strictly below the four-cycle-free extremal edge count. -/
def H3 : Prop := ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Finite V] (F : SimpleGraph V)
    (I : Finset V) (a : V), n = Nat.card V + 1 → (cycleGraph 4).Free F → a ∉ I →
    (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ ∃ t, F.Adj t x ∧ F.Adj t y) →
    (∃! b : V, b ∈ I ∧ ∃ t, F.Adj t a ∧ F.Adj t b) →
    Nat.card F.edgeSet + I.card < extremalNumber n (cycleGraph 4)

theorem main : H1 → H2 → H3 → type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro h1 h2 h3
  filter_upwards [h3] with n h G inst hex
  classical
  by_contra! hlt
  have hcopy : cycleGraph 4 ⊑ G := IsContained.of_extremalNumber_lt_card_edgeFinset (by simpa using hex)
  obtain ⟨K,⟨e⟩⟩ := isContained_iff_exists_iso_subgraph.mp hcopy
  let A := {H : G.Subgraph // Nonempty (H.coe ≃g cycleGraph 4)}
  have hp : 0 < Nat.card A := Nat.card_pos_iff.mpr ⟨⟨K,⟨e.symm⟩⟩,inferInstance⟩
  change Nat.card A < 2 at hlt
  obtain ⟨V,hfin,F,S,hn,hf,hedge,hs⟩ := h1 n G (by change Nat.card A = 1; omega)
  letI := hfin
  obtain ⟨I,a,ha,hc,hi,hu⟩ := h2 V F S hs
  have hh := h V F I a hn hf ha hi hu
  have he : Nat.card G.edgeSet = G.edgeFinset.card := by simp [edgeFinset_card]
  omega

end OMA.R_Erdos60_erdos_60_variants_two_copies_R5
