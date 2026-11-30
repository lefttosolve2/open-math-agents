import OMAStatements.S_mo_335193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V _ _ G _
  classical
  let B : Matrix V (Sym2 V) ℤ := OMA.S_mo_335193.orientedIncidence G
  have hsq (u : V) (e : Sym2 V) :
      B u e * B u e =
        G.incMatrix ℤ u e * G.incMatrix ℤ u e := by
    by_cases h : e ∈ G.incidenceSet u
    · simp [B, OMA.S_mo_335193.orientedIncidence,
        G.incMatrix_apply', h]
      split_ifs <;> norm_num
    · simp [B, OMA.S_mo_335193.orientedIncidence,
        G.incMatrix_apply', h]
  have hop (u v : V) (e : Sym2 V) (hne : u ≠ v) :
      B u e * B v e = -(G.incMatrix ℤ u e * G.incMatrix ℤ v e) := by
    by_cases hu : e ∈ G.incidenceSet u
    · by_cases hv : e ∈ G.incidenceSet v
      · have he : e = s(u, v) :=
          (Sym2.mem_and_mem_iff hne).mp ⟨hu.2, hv.2⟩
        have hout : s(e.out.1, e.out.2) = s(u, v) :=
          e.out_eq.trans he
        rcases Sym2.eq_iff.mp hout with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · simp [B, OMA.S_mo_335193.orientedIncidence,
            G.incMatrix_apply', hu, hv, he1, hne, Ne.symm hne]
        · simp [B, OMA.S_mo_335193.orientedIncidence,
            G.incMatrix_apply', hu, hv, he1, hne]
      · simp [B, OMA.S_mo_335193.orientedIncidence,
          G.incMatrix_apply', hu, hv]
    · simp [B, OMA.S_mo_335193.orientedIncidence,
        G.incMatrix_apply', hu]
  change B * B.transpose = G.lapMatrix ℤ
  ext u v
  by_cases h : u = v
  · subst v
    have hh :
        (B * B.transpose) u u =
          (G.incMatrix ℤ * (G.incMatrix ℤ).transpose) u u := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl (fun e _ => hsq u e)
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
