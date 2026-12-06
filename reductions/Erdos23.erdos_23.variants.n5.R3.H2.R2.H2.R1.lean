import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2

/- Sparse, intermediate and dense inputs admit different proof strategies.
The boundary at 100 separates the sparse enumeration from the neighborhood
analysis, and the boundary at 113 isolates the dense cut argument. -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    G.edgeFinset.card ≤ 99 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    100 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 112 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    113 ≤ G.edgeFinset.card →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H2 := by
  intro sparse intermediate dense G hTriangle hDegree hFive
  by_cases hLow : G.edgeFinset.card ≤ 99
  · exact sparse G hTriangle hDegree hFive hLow
  by_cases hMid : G.edgeFinset.card ≤ 112
  · exact intermediate G hTriangle hDegree hFive (by omega) hMid
  · exact dense G hTriangle hDegree hFive (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1
