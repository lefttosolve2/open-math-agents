import OMAStatements.S_mo_335193
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V _ _ G _
  classical
  ext u v
  by_cases huv : u = v
  · subst v
    have hsq (e : Sym2 V) :
        OMA.S_mo_335193.orientedIncidence G u e *
          OMA.S_mo_335193.orientedIncidence G u e =
          G.incMatrix ℤ u e := by
      by_cases he : e ∈ G.incidenceSet u
      · simp only [OMA.S_mo_335193.orientedIncidence,
          SimpleGraph.incMatrix_apply', if_pos he]
        split_ifs <;> norm_num
      · simp [OMA.S_mo_335193.orientedIncidence,
          SimpleGraph.incMatrix_apply', he]
    have hdiag :
        (OMA.S_mo_335193.orientedIncidence G *
          (OMA.S_mo_335193.orientedIncidence G)ᵀ) u u =
        (G.incMatrix ℤ * (G.incMatrix ℤ)ᵀ) u u := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl (fun e _ => (hsq e).trans
        (by simp [SimpleGraph.incMatrix_apply']))
    rw [hdiag, G.incMatrix_mul_transpose (R := ℤ)]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply]
  · have hsgn (e : Sym2 V) (hu : e ∈ G.incidenceSet u)
        (hv : e ∈ G.incidenceSet v) :
        (if u = e.out.1 then (1 : ℤ) else -1) *
          (if v = e.out.1 then (1 : ℤ) else -1) = -1 := by
      have hpair : e = s(u, v) := by
        have hmem := G.incidenceSet_inter_incidenceSet_subset huv ⟨hu, hv⟩
        simpa using hmem
      have he : e.out.1 = u ∨ e.out.1 = v := by
        have hm : e.out.1 ∈ s(u, v) := by
          rw [← hpair]
          exact Sym2.out_fst_mem e
        simpa using hm
      rcases he with he | he
      · rw [he]
        simp [Ne.symm huv]
      · rw [he]
        simp [huv]
    have hneg (e : Sym2 V) :
        OMA.S_mo_335193.orientedIncidence G u e *
          OMA.S_mo_335193.orientedIncidence G v e =
        -(G.incMatrix ℤ u e * G.incMatrix ℤ v e) := by
      by_cases hu : e ∈ G.incidenceSet u
      · by_cases hv : e ∈ G.incidenceSet v
        · simp only [OMA.S_mo_335193.orientedIncidence,
            SimpleGraph.incMatrix_apply', if_pos hu, if_pos hv,
            one_mul]
          exact hsgn e hu hv
        · simp [OMA.S_mo_335193.orientedIncidence,
            SimpleGraph.incMatrix_apply', hu, hv]
      · simp [OMA.S_mo_335193.orientedIncidence,
          SimpleGraph.incMatrix_apply', hu]
    have hoff :
        (OMA.S_mo_335193.orientedIncidence G *
          (OMA.S_mo_335193.orientedIncidence G)ᵀ) u v =
        -((G.incMatrix ℤ * (G.incMatrix ℤ)ᵀ) u v) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun e _ => hneg e)
    rw [hoff, G.incMatrix_mul_transpose (R := ℤ)]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, huv]
