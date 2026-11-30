import OMAStatements.S_mo_330509
import Mathlib

open OMA.S_mo_330509 in
theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G h
  classical
  unfold edgeCount
  unfold vertexDegree at h
  have hsum := G.sum_degrees_eq_twice_card_edges
  have e : ∀ v, G.degree v = 1 := fun v => by convert h v
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  convert hsum.symm
