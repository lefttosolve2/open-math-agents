import OMAReductions.R_arxiv_2310_05248_R1
import Mathlib

/-!
# Two small labels in a minimal obstruction to a spanning Berge path

Credit: @tyagishubham177
Problem: https://arxiv.org/abs/2310.05248, Conjecture 1.

Delete a point of largest incidence degree. Mark the starting vertex and
the successors of the path gaps whose labels contain the deleted point.
Two marks in a spare label missing the point allow an insertion by
reversing the intervening segment. Distinct spare labels through the
point allow a direct insertion if they occur at consecutive vertices.
-/

namespace OMA.R_arxiv_2310_05248_R1_H1_R1

open Finset
open scoped Classical

/-- Incidence averaging and the three obstructions to an insertion.
U lists unused labels, I those through the deleted point v, M the marks. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (B : Fin n → Finset (Fin m)),
    2 ≤ m → m ≤ n + 1 → (∀ y, 2 ≤ (B y).card) →
    ∀ (v : Fin m) (U I : Finset (Fin n)) (M : Finset (Fin m)),
      ((∀ x, (univ.filter fun y => x ∈ B y).card ≤ (univ.filter fun y => v ∈ B y).card) ∧
      U.Nonempty ∧ (∀ y, y ∈ I ↔ y ∈ U ∧ v ∈ B y) ∧
      M.card + I.card = (univ.filter fun y => v ∈ B y).card + 1 ∧ v ∉ M ∧
      (∀ y ∈ U, v ∉ B y → (M ∩ B y).card ≤ 1) ∧
      (∀ y ∈ I, Disjoint M (B y) ∧ ∃ x, x ∉ M ∪ B y) ∧
      ∀ y ∈ I, ∀ z ∈ I, y ≠ z → ∃ R : Finset (Fin m),
        R.card + 1 = (B y).card ∧ Disjoint R (B z) ∧ ∃ x, x ∉ R ∪ B z) →
      ∃ a b, a ≠ b ∧ (B a).card + (B b).card ≤ m

/-- Extract forbidden cuts from a path on all but a maximum-degree vertex. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (B : Fin n → Finset (Fin m)),
    2 ≤ m → m ≤ n + 1 → (∀ y, 2 ≤ (B y).card) →
    let path := fun S : Finset (Fin m) =>
      ∃ (p : ℕ → Fin m) (e : ℕ → Fin n), Set.InjOn p (Set.Iio S.card) ∧
        (∀ i < S.card, p i ∈ S) ∧ Set.InjOn e (Set.Iio (S.card - 1)) ∧
        ∀ i, i + 1 < S.card → p i ∈ B (e i) ∧ p (i + 1) ∈ B (e i)
    (∀ x, path (univ.erase x)) → ¬ path univ →
    ∃ (v : Fin m) (U I : Finset (Fin n)) (M : Finset (Fin m)),
      (∀ x, (univ.filter fun y => x ∈ B y).card ≤ (univ.filter fun y => v ∈ B y).card) ∧
      U.Nonempty ∧ (∀ y, y ∈ I ↔ y ∈ U ∧ v ∈ B y) ∧
      M.card + I.card = (univ.filter fun y => v ∈ B y).card + 1 ∧ v ∉ M ∧
      (∀ y ∈ U, v ∉ B y → (M ∩ B y).card ≤ 1) ∧
      (∀ y ∈ I, Disjoint M (B y) ∧ ∃ x, x ∉ M ∪ B y) ∧
      ∀ y ∈ I, ∀ z ∈ I, y ≠ z → ∃ R : Finset (Fin m),
        R.card + 1 = (B y).card ∧ Disjoint R (B z) ∧ ∃ x, x ∉ R ∪ B z

/-- Minimize first the number of points and then the incidences.
Every surviving incidence has a tight witness for its necessity. -/
def H3 : Prop :=
  ∀ (s t : ℕ) (G : SimpleGraph (Fin s ⊕ Fin t)), 4 ≤ s →
    OMA.S_arxiv_2310_05248.deficiency G = 1 →
    (∀ a b : Fin s, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin t, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    (¬ ∃ (k : ℕ) (start finish : Fin k → Fin s ⊕ Fin t)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ OMA.S_arxiv_2310_05248.deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin s, ∃ i, Sum.inl x ∈ (paths i).val.support) →
    ∃ (m n : ℕ) (B : Fin n → Finset (Fin m)),
      2 ≤ m ∧ m ≤ n + 1 ∧ (∀ y, 2 ≤ (B y).card) ∧
      (∀ S : Finset (Fin m), S.card ≤ (univ.filter fun y => 2 ≤ (B y ∩ S).card).card + 1) ∧
      (∀ y, ∀ x ∈ B y, ∃ S : Finset (Fin m), x ∈ S ∧ (B y ∩ S).card = 2 ∧
        (univ.filter fun z => 2 ≤ (B z ∩ S).card).card + 1 = S.card) ∧
      let path := fun S : Finset (Fin m) =>
        ∃ (p : ℕ → Fin m) (e : ℕ → Fin n), Set.InjOn p (Set.Iio S.card) ∧
          (∀ i < S.card, p i ∈ S) ∧ Set.InjOn e (Set.Iio (S.card - 1)) ∧
          ∀ i, i + 1 < S.card → p i ∈ B (e i) ∧ p (i + 1) ∈ B (e i)
      (∀ x, path (univ.erase x)) ∧ ¬ path univ

/-- Residual case with two distinct labels of combined size at most m. -/
def H4 : Prop :=
  ∀ (m n : ℕ) (B : Fin n → Finset (Fin m)),
    2 ≤ m → m ≤ n + 1 → (∀ y, 2 ≤ (B y).card) →
    ((∀ S : Finset (Fin m), S.card ≤ (univ.filter fun y => 2 ≤ (B y ∩ S).card).card + 1) ∧
      (∀ y, ∀ x ∈ B y, ∃ S : Finset (Fin m), x ∈ S ∧ (B y ∩ S).card = 2 ∧
        (univ.filter fun z => 2 ≤ (B z ∩ S).card).card + 1 = S.card)) →
    (∃ a b, a ≠ b ∧ (B a).card + (B b).card ≤ m) →
    let path := fun S : Finset (Fin m) =>
      ∃ (p : ℕ → Fin m) (e : ℕ → Fin n), Set.InjOn p (Set.Iio S.card) ∧
        (∀ i < S.card, p i ∈ S) ∧ Set.InjOn e (Set.Iio (S.card - 1)) ∧
        ∀ i, i + 1 < S.card → p i ∈ B (e i) ∧ p (i + 1) ∈ B (e i)
    (∀ x, path (univ.erase x)) → path univ

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2310_05248_R1.H1 := by
  intro count cuts shrink sparse s t G hs _ hd hl hr
  by_contra noCover
  obtain ⟨m, n, B, hm, hn, size, hall, tight, smaller, bad⟩ :=
    shrink s t G hs hd hl hr noCover
  obtain ⟨v, U, I, M, blocked⟩ := cuts m n B hm hn size smaller bad
  have pair := count m n B hm hn size v U I M blocked
  exact bad (sparse m n B hm hn size ⟨hall, tight⟩ pair smaller)

end OMA.R_arxiv_2310_05248_R1_H1_R1
