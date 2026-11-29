import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

-- Join the first three points of each transversal in a tripartite graph.
-- Its designated triangles are edge-disjoint since two points determine a line.
-- Triangle removal forces cubically many triangles. Only quadratically many
-- can be collinear, since each line has at most four points in the union.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (n : ℕ) (f : ℝ² →ₗ[ℝ] ℝ)
    (B : Fin 4 → Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
    N ≤ n → (Finset.univ.biUnion B).card ≤ n →
    NonCollinearFor 5 (↑(Finset.univ.biUnion B) : Set ℝ²) →
    (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, f x < f y) →
    (∀ e ∈ E, e.1 ∈ B 0 ∧ e.2 ∈ B 3 ∧
      (∃ x ∈ B 1, x ∈ line[ℝ, e.1, e.2]) ∧
      (∃ y ∈ B 2, y ∈ line[ℝ, e.1, e.2])) →
    ε * (n : ℝ) ^ 2 ≤ E.card →
    ∃ C : Finset (Fin 3 → ℝ²), η * (n : ℝ) ^ 3 ≤ C.card ∧
      ∀ t ∈ C, (∀ i : Fin 3, t i ∈ B i.castSucc) ∧
        t 2 ∉ line[ℝ, t 0, t 1] ∧
        ∀ i j : Fin 3, i < j → ∃ z ∈ B 3, z ∈ line[ℝ, t i, t j] ∧
          ∀ k : Fin 3, ∃ w ∈ B k.castSucc, w ∈ line[ℝ, t i, t j]

-- Count noncollinear triangles all of whose side lines meet every strip.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (f : ℝ² →ₗ[ℝ] ℝ)
    (B : Fin 4 → Finset ℝ²) (C : Finset (Fin 3 → ℝ²)),
    N ≤ n → (Finset.univ.biUnion B).card ≤ n →
    NonCollinearFor 5 (↑(Finset.univ.biUnion B) : Set ℝ²) →
    (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, f x < f y) →
    (∀ t ∈ C, (∀ i : Fin 3, t i ∈ B i.castSucc) ∧
        t 2 ∉ line[ℝ, t 0, t 1] ∧
        ∀ i j : Fin 3, i < j → ∃ z ∈ B 3, z ∈ line[ℝ, t i, t j] ∧
          ∀ k : Fin 3, ∃ w ∈ B k.castSucc, w ∈ line[ℝ, t i, t j]) →
    (C.card : ℝ) < ε * (n : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro extract sparse ε hε
  obtain ⟨η, hη, N, many⟩ := extract ε hε
  obtain ⟨M, few⟩ := sparse η hη
  refine ⟨max N M, ?_⟩
  intro n f B E hn hsize hnc hord hedge
  by_contra! hdense
  obtain ⟨C, hmass, hC⟩ := many n f B E ((le_max_left _ _).trans hn)
    hsize hnc hord hedge hdense
  exact (not_lt_of_ge hmass) (few n f B C ((le_max_right _ _).trans hn)
    hsize hnc hord hC)

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
