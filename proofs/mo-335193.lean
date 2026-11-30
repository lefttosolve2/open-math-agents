import OMAStatements.S_mo_335193
import Mathlib

open OMA.S_mo_335193

private theorem oriented_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (e : Sym2 V) :
    orientedIncidence G v e * orientedIncidence G v e =
      G.incMatrix ℤ v e := by
  by_cases he : e ∈ G.incidenceSet v
  · by_cases hf : v = e.out.1
    · simp [orientedIncidence, he, hf, SimpleGraph.incMatrix_apply']
    · simp [orientedIncidence, he, hf, SimpleGraph.incMatrix_apply']
  · simp [orientedIncidence, he, SimpleGraph.incMatrix_apply']

private theorem oriented_opposite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (e : Sym2 V) (hne : u ≠ v) :
    orientedIncidence G u e * orientedIncidence G v e =
      -(G.incMatrix ℤ u e * G.incMatrix ℤ v e) := by
  by_cases hu : e ∈ G.incidenceSet u
  · by_cases hv : e ∈ G.incidenceSet v
    · have hout : (s(e.out.1, e.out.2) : Sym2 V) = e := by
        exact Quot.out_eq e
      have hmu : u = e.out.1 ∨ u = e.out.2 := by
        have hmem : u ∈ (s(e.out.1, e.out.2) : Sym2 V) := by
          rw [hout]; exact hu.2
        exact Sym2.mem_iff.mp hmem
      have hmv : v = e.out.1 ∨ v = e.out.2 := by
        have hmem : v ∈ (s(e.out.1, e.out.2) : Sym2 V) := by
          rw [hout]; exact hv.2
        exact Sym2.mem_iff.mp hmem
      by_cases huf : u = e.out.1
      · have hvf : v ≠ e.out.1 := by
          intro h
          exact hne (huf.trans h.symm)
        simp [orientedIncidence, hu, hv, huf, hvf, SimpleGraph.incMatrix_apply']
      · have hus : u = e.out.2 := hmu.resolve_left huf
        have hvf : v = e.out.1 := by
          rcases hmv with h | h
          · exact h
          · exact False.elim (hne (hus.trans h.symm))
        have hfirst : e ∈ G.incidenceSet e.out.1 := by rw [← hvf]; exact hv
        simp [orientedIncidence, hu, hv, huf, hvf, hfirst, SimpleGraph.incMatrix_apply']
    · simp [orientedIncidence, hv, SimpleGraph.incMatrix_apply']
  · simp [orientedIncidence, hu, SimpleGraph.incMatrix_apply']

private theorem core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V (Sym2 V) ℤ)
    (hsq : ∀ u e, B u e * B u e = G.incMatrix ℤ u e)
    (hop : ∀ u v e, u ≠ v →
       B u e * B v e = -(G.incMatrix ℤ u e * G.incMatrix ℤ v e)) :
    B * B.transpose = G.lapMatrix ℤ := by
  classical
  ext u v
  by_cases h : u = v
  · subst v
    have hh :
        (B * B.transpose) u u =
          (G.incMatrix ℤ * (G.incMatrix ℤ).transpose) u u := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl (fun e _ => (hsq u e).trans (by
        simp [SimpleGraph.incMatrix_apply']))
    rw [hh, G.incMatrix_mul_transpose (R := ℤ)]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply]
  · have hh :
        (B * B.transpose) u v =
          -((G.incMatrix ℤ * (G.incMatrix ℤ).transpose) u v) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun e _ => hop u v e h)
    rw [hh, G.incMatrix_mul_transpose (R := ℤ)]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, h]

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V _ _ G _
  exact core G (orientedIncidence G) (oriented_sq G) (oriented_opposite G)
