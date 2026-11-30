import OMAStatements.S_mo_335193
import Mathlib
open Matrix

-- Credit: @jaredwilder
private theorem diag_sign {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (e : Sym2 V) :
    OMA.S_mo_335193.orientedIncidence G v e * OMA.S_mo_335193.orientedIncidence G v e =
      G.incMatrix ℤ v e := by
  by_cases he : e ∈ G.incidenceSet v
  · by_cases hv : v = e.out.1
    · simp [OMA.S_mo_335193.orientedIncidence, SimpleGraph.incMatrix_apply', he, hv]
    · simp [OMA.S_mo_335193.orientedIncidence, SimpleGraph.incMatrix_apply', he, hv]
  · simp [OMA.S_mo_335193.orientedIncidence, SimpleGraph.incMatrix_apply', he]

private theorem sign_opp {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (h : u ≠ v) (e : Sym2 V) :
    OMA.S_mo_335193.orientedIncidence G u e * OMA.S_mo_335193.orientedIncidence G v e =
      -(G.incMatrix ℤ u e * G.incMatrix ℤ v e) := by
  by_cases hu : e ∈ G.incidenceSet u
  · by_cases hv : e ∈ G.incidenceSet v
    · have hmem_u : u ∈ e := hu.2
      have hmem_v : v ∈ e := hv.2
      have hout : s(e.out.1, e.out.2) = e := by rw [Sym2.mk, e.out_eq]
      have hu' : u = e.out.1 ∨ u = e.out.2 := by
        have hs : u ∈ s(e.out.1, e.out.2) := hout.symm ▸ hmem_u
        exact Sym2.mem_iff.mp hs
      have hv' : v = e.out.1 ∨ v = e.out.2 := by
        have hs : v ∈ s(e.out.1, e.out.2) := hout.symm ▸ hmem_v
        exact Sym2.mem_iff.mp hs
      by_cases hufirst : u = e.out.1
      · have hvnot : v ≠ e.out.1 := by
          intro hvfirst
          exact h (hufirst.trans hvfirst.symm)
        simp [OMA.S_mo_335193.orientedIncidence, SimpleGraph.incMatrix_apply', hu, hv, hufirst, hvnot]
      · have husecond : u = e.out.2 := hu'.resolve_left hufirst
        have hvfirst : v = e.out.1 := by
          rcases hv' with hvfirst | hvsecond
          · exact hvfirst
          · exact (h (husecond.trans hvsecond.symm)).elim
        have hvout : e ∈ G.incidenceSet e.out.1 := by rw [← hvfirst]; exact hv
        simp [OMA.S_mo_335193.orientedIncidence, SimpleGraph.incMatrix_apply', hu, hv, hufirst, hvfirst, hvout]
    · simp [OMA.S_mo_335193.orientedIncidence, SimpleGraph.incMatrix_apply', hu, hv]
  · simp [OMA.S_mo_335193.orientedIncidence, SimpleGraph.incMatrix_apply', hu]

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V _ _ G _
  classical
  ext u v
  by_cases h : u = v
  · subst v
    have hh :
        (OMA.S_mo_335193.orientedIncidence G *
          (OMA.S_mo_335193.orientedIncidence G).transpose) u u =
        (G.incMatrix ℤ * (G.incMatrix ℤ).transpose) u u := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro e _
      rw [diag_sign G u e]
      by_cases he : e ∈ G.incidenceSet u
      · simp [SimpleGraph.incMatrix_apply', he]
      · simp [SimpleGraph.incMatrix_apply', he]
    rw [hh, G.incMatrix_mul_transpose (R := ℤ)]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply]
  · have hh :
        (OMA.S_mo_335193.orientedIncidence G *
          (OMA.S_mo_335193.orientedIncidence G).transpose) u v =
        -((G.incMatrix ℤ * (G.incMatrix ℤ).transpose) u v) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun e _ => sign_opp G u v h e)
    rw [hh, G.incMatrix_mul_transpose (R := ℤ)]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, h]
