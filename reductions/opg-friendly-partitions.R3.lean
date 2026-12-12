import OMAStatements.S_opg_friendly_partitions
import Mathlib

/-!
# The edge boundary profile of a graph without an internal partition

Credit: @tyagishubham177
Source: https://www.openproblemgarden.org/op/friendly_partitions
Related: Lin and Zeng, https://arxiv.org/abs/2610.19014

For a symmetric objective, failure of two disjoint deletion minima
forces the minimum value at fixed size to increase strictly up to
half the order. For edge cuts this gives a local inequality with no
exceptional vertices on a slightly larger side of an optimal cut.
-/

namespace OMA.R_opg_friendly_partitions_R3

open Finset OMA.S_opg_friendly_partitions
open scoped Classical

/-- Descent on the smaller side, or through its complement. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : Finset (Fin n) → ℕ), (∀ S, f Sᶜ = f S) →
    (¬ ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ x ∈ A, f A ≤ f (A.erase x)) ∧ (∀ x ∈ B, f B ≤ f (B.erase x))) →
    ∀ S : Finset (Fin n), S.Nonempty → 2*S.card ≤ n →
      ∃ T : Finset (Fin n), T.card + 1 = S.card ∧ f T < f S

/-- Extract a labelled cut function. An even degree may be raised
by one using a matching in the complement, with one extra vertex
when the original order is odd. -/
def H2 : Prop :=
  ∀ r d : ℕ, (d = r ∨ (Even r ∧ d = r+1)) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], 4*r+4 ≤ Fintype.card V → H.IsRegularOfDegree r →
      (¬ ∃ U : Finset V, IsFriendlyPartition H U) →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → ℕ),
    Fintype.card V ≤ n ∧ G.IsRegularOfDegree d ∧
    (∀ S, f S = ∑ v ∈ S, (univ.filter (fun w => G.Adj v w ∧ w ∉ S)).card) ∧
    (∀ S, f Sᶜ = f S) ∧
    ¬ ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ x ∈ A, f A ≤ f (A.erase x)) ∧ (∀ x ∈ B, f B ≤ f (B.erase x))

/-- At degrees five and eight, the strict profile alone is impossible
at large orders. No partition hypothesis is needed here. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → ℕ),
    ((d = 5 ∧ 1550 ≤ n) ∨ (d = 8 ∧ 1200 ≤ n)) →
    G.IsRegularOfDegree d → (∀ S, f S = ∑ v ∈ S, (univ.filter (fun w => G.Adj v w ∧ w ∉ S)).card) →
    (∀ S : Finset (Fin n), S.Nonempty → 2*S.card ≤ n →
      ∃ T : Finset (Fin n), T.card + 1 = S.card ∧ f T < f S) → False

/-- Remaining odd degrees. Only graphs with a strictly increasing
minimum boundary up to half size need to be considered. -/
def H4 : Prop :=
  ∀ d : ℕ, Odd d → d ≠ 5 →
    ∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → ℕ),
    N ≤ n → G.IsRegularOfDegree d →
    (∀ S, f S = ∑ v ∈ S, (univ.filter (fun w => G.Adj v w ∧ w ∉ S)).card) →
    (∀ S : Finset (Fin n), S.Nonempty → 2*S.card ≤ n →
      ∃ T : Finset (Fin n), T.card + 1 = S.card ∧ f T < f S) →
    ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ x ∈ A, f A ≤ f (A.erase x)) ∧ (∀ x ∈ B, f B ≤ f (B.erase x))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_friendly_partitions.main := by
  intro descend extractCut special oddCase r
  obtain ⟨d, choice, casesD⟩ : ∃ d : ℕ, (d = r ∨ (Even r ∧ d = r+1)) ∧
      (d = 5 ∨ d = 8 ∨ (Odd d ∧ d ≠ 5)) := by
    by_cases he : Even r
    · by_cases eight : r = 8
      · exact ⟨r, Or.inl rfl, Or.inr (Or.inl eight)⟩
      refine ⟨r+1, Or.inr ⟨he, rfl⟩, ?_⟩
      by_cases five : r+1 = 5
      · exact Or.inl five
      obtain ⟨a, ha⟩ := he
      exact Or.inr (Or.inr ⟨⟨a, by omega⟩, five⟩)
    · refine ⟨r, Or.inl rfl, ?_⟩
      by_cases five : r = 5
      · exact Or.inl five
      exact Or.inr (Or.inr ⟨(Nat.not_even_iff_odd.mp he), five⟩)
  obtain ⟨N, tailBound⟩ : ∃ N : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
      (f : Finset (Fin n) → ℕ), N ≤ n → G.IsRegularOfDegree d →
      (∀ S, f S = ∑ v ∈ S, (univ.filter (fun w => G.Adj v w ∧ w ∉ S)).card) →
      (∀ S : Finset (Fin n), S.Nonempty → 2*S.card ≤ n →
      ∃ T : Finset (Fin n), T.card + 1 = S.card ∧ f T < f S) →
      ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ x ∈ A, f A ≤ f (A.erase x)) ∧ (∀ x ∈ B, f B ≤ f (B.erase x)) := by
    rcases casesD with h | h | ⟨ho, hne⟩
    · exact ⟨1550, fun n G f hn hg hf hs =>
        (special n d G f (Or.inl ⟨h, hn⟩) hg hf hs).elim⟩
    · exact ⟨1200, fun n G f hn hg hf hs =>
        (special n d G f (Or.inr ⟨h, hn⟩) hg hf hs).elim⟩
    · exact oddCase d ho hne
  refine ⟨max N (4*r+4), ?_⟩
  intro V fint dec H adj hsize reg
  by_contra bad
  obtain ⟨n, G, f, hn, hg, hf, symmF, none⟩ :=
    extractCut r d choice V H (by omega) reg bad
  exact none (tailBound n G f (by omega) hg hf (descend n f symmF none))

end OMA.R_opg_friendly_partitions_R3
