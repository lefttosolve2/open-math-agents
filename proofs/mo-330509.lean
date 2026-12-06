import OMAStatements.S_mo_330509
import Mathlib

/-!
# Proof of MO 330509: Size of a one-factor

By `SimpleGraph.sum_degrees_eq_twice_card_edges`, summing degree `1` over `Fin n` gives
`n = 2 * edgeCount G`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  classical
  intro n G hdeg
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h1 : (∑ v : Fin n, G.degree v) = n := by
    calc
      (∑ v : Fin n, G.degree v) = ∑ _v : Fin n, 1 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hv := hdeg v
        dsimp [OMA.S_mo_330509.vertexDegree] at hv
        simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
          ← Nat.card_eq_fintype_card] at hv ⊢
        exact hv
      _ = n := by simp
  have he : OMA.S_mo_330509.edgeCount G = G.edgeFinset.card := rfl
  rw [he]
  omega
