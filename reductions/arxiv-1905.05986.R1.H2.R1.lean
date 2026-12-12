import OMAReductions.R_arxiv_1905_05986_R1
import Mathlib

/-!
# Packing caterpillars using the degree sum in a Hamiltonian closure

Credit: @tyagishubham177
Source: https://arxiv.org/abs/1905.05986

Remove extra leaves as a forest of legs. Add the remaining paths,
shortest first, with a temporary vertex forcing the two endpoints.
In the closed graph all original vertices of degree at least three
form a clique. The argument uses a total budget on lost neighbors.
-/

namespace OMA.R_arxiv_1905_05986_R1_H2_R1

open Finset OMA.S_arxiv_1905_05986
open scoped Classical

/-- The temporary vertex is excluded from the lists of nonneighbors F.
The degrees d include it. The allowances a are summed only over
original vertices. -/
def H1 : Prop :=
  ∀ (m s : ℕ) (d a : Fin m → ℕ) (F : Fin m → Finset (Fin m)),
    4*s+2 ≤ m → (∑ x, a x) + 2*s+2 ≤ m →
    (∀ x, m ≤ d x + 2*s + a x) →
    (∀ x, x ∉ F x ∧ m ≤ d x + (F x).card + 1 ∧
      ∀ y ∈ F x, x ∈ F y ∧ d x + d y ≤ m) →
    ∀ x, 3 ≤ d x → ∀ y ∈ F x, d y ≤ 2

/-- A failed greedy path extension in the large range produces a
nonedge between two vertices of degree at least three in the closure.
This part does not require a restriction on never-leaf columns. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), 5 ≤ k → 4*k ≤ n →
    ((∀ i j, 0 < D i j) ∧ (∀ i, (∑ j, D i j) + 2 = 2 * n) ∧
      ∀ j i l, D i j = 1 → D l j = 1 → i = l) →
    (¬ ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i j, deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet) →
    ∃ (m s : ℕ) (d a : Fin m → ℕ) (F : Fin m → Finset (Fin m)),
    4*s+2 ≤ m ∧ (∑ x, a x) + 2*s+2 ≤ m ∧
    (∀ x, m ≤ d x + 2*s + a x) ∧
    (∀ x, x ∉ F x ∧ m ≤ d x + (F x).card + 1 ∧
      ∀ y ∈ F x, x ∈ F y ∧ d x + d y ≤ m) ∧
    ∃ x, 3 ≤ d x ∧ ∃ y ∈ F x, 3 ≤ d y

/-- At most four rows or the all-path boundary. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), (k ≤ 4 ∨ n ≤ 2*k+1) →
    ((∀ i j, 0 < D i j) ∧ (∀ i, (∑ j, D i j) + 2 = 2 * n) ∧
      ∀ j i l, D i j = 1 → D l j = 1 → i = l) →
    (univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1)).card = 1 →
    ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i j, deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet

/-- Dense residual instances strictly above the boundary. -/
def H4 : Prop :=
  ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), 5 ≤ k → 2*k+1 < n → n < 4*k →
    ((∀ i j, 0 < D i j) ∧ (∀ i, (∑ j, D i j) + 2 = 2 * n) ∧
      ∀ j i l, D i j = 1 → D l j = 1 → i = l) →
    (univ.filter (fun j : Fin n => ∀ i, D i j ≠ 1)).card = 1 →
    ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
      (∀ i j, deg (T i) j = D i j) ∧
      ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1905_05986_R1.H2 := by
  intro coreClique obstruction base dense n k D h hcount
  by_cases small : k ≤ 4 ∨ n ≤ 2*k+1
  · exact base n k D small h hcount
  have hk : 5 ≤ k := by omega
  by_cases size : 4*k ≤ n
  · by_contra hbad
    obtain ⟨m, s, d, a, F, hm, budget, bound, cond, x, hx, y, hy, high⟩ :=
      obstruction n k D hk size h hbad
    have low := coreClique m s d a F hm budget bound cond x hx y hy
    omega
  · exact dense n k D hk (by omega) (by omega) h hcount

end OMA.R_arxiv_1905_05986_R1_H2_R1
