import OMAStatements.S_mo_330509
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G hdegree
  classical
  have hdegree' : ∀ v : Fin n, G.degree v = 1 := by
    intro v
    simpa [OMA.S_mo_330509.vertexDegree] using hdegree v
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdegree'] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  change 2 * G.edgeFinset.card = n
  exact hsum.symm
