import OMAStatements.S_arxiv_1910_03305

namespace OMA.P_arxiv_1910_03305

open OMA.S_arxiv_1910_03305
open scoped BigOperators Matrix
open MvPolynomial

private lemma exists_ne_zero_mulVec_iff_all_minors_zero {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℂ) :
    (∃ β : Fin k → ℂ, β ≠ 0 ∧ M.mulVec β = 0) ↔
      ∀ rows : Fin k ↪ Fin m, (M.submatrix rows id).det = 0 := by
  constructor
  · rintro ⟨β, hβ, hMβ⟩ rows
    by_contra hdet
    have hunit : IsUnit (M.submatrix rows id).det := isUnit_iff_ne_zero.mpr hdet
    have hsub : (M.submatrix rows id).mulVec β = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct] using congrFun hMβ (rows i)
    have hβ0 : β = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hsub
    exact hβ hβ0
  · intro hminors
    by_contra hno
    push Not at hno
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot (f := M.mulVecLin)]
      rw [Submodule.eq_bot_iff]
      intro β hβ
      by_contra hne
      exact hno β hne hβ
    -- Since M.mulVecLin is injective, the rank of Mᵀ is k, so M's rows span (Fin k → ℂ)
    have hlinind : LinearIndependent ℂ (fun j : Fin k => M.col j) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmv : M.mulVecLin g = M.mulVecLin 0 := by
        ext i
        have hi := congrFun hg i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      exact fun j => congrFun (hinj hmv) j
    have hrank_cols : Module.finrank ℂ (Submodule.span ℂ (Set.range M.col)) = k := by
      rw [finrank_span_eq_card hlinind, Fintype.card_fin]
    have hrank_rows : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : Fin m => M i))) = k := by
      have h1 : M.rank = k := by
        change Module.finrank ℂ (LinearMap.range M.mulVecLin) = k
        rw [Matrix.range_mulVecLin]
        exact hrank_cols
      have h2 : Mᵀ.rank = k := by rw [Matrix.rank_transpose, h1]
      change Module.finrank ℂ (LinearMap.range Mᵀ.mulVecLin) = k at h2
      rw [Matrix.range_mulVecLin] at h2
      exact h2
    have hspan_top : Submodule.span ℂ (Set.range (fun i : Fin m => M i)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hrank_rows, Module.finrank_fin_fun]
    -- Extract a subset of rows forming a basis of (Fin k → ℂ)
    rcases exists_linearIndependent ℂ (Set.range (fun i : Fin m => M i)) with ⟨s, hs_sub, hs_span, hs_ind⟩
    have hspan_s : Submodule.span ℂ s = ⊤ := by rw [hs_span, hspan_top]
    let b : Module.Basis s ℂ (Fin k → ℂ) :=
      Module.Basis.mk hs_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_s])
    have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range _) hs_sub
    let _ : Fintype s := hs_fin.fintype
    have hcard : Fintype.card s = k := by
      have h1 := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    -- Pick for each j : Fin k a row index rows j : Fin m with M (rows j) = (e j).val
    have hex : ∀ j : Fin k, ∃ i : Fin m, M i = (e j).val := fun j => hs_sub (e j).property
    choose rows hrows using hex
    have hrows_inj : Function.Injective rows := by
      intro j1 j2 hEq
      have h1 : (e j1).val = (e j2).val := by rw [← hrows j1, ← hrows j2, hEq]
      exact e.injective (Subtype.ext h1)
    let emb : Fin k ↪ Fin m := ⟨rows, hrows_inj⟩
    have hind_rows : LinearIndependent ℂ (fun j : Fin k => (M.submatrix emb id) j) := by
      have hfun : (fun j : Fin k => (M.submatrix emb id) j) = fun j : Fin k => (e j).val := by
        ext j t
        exact congrFun (hrows j) t
      rw [hfun]
      exact hs_ind.comp e e.injective
    have hdet_ne : (M.submatrix emb id).det ≠ 0 := by
      intro hdet0
      have hdep := (Matrix.exists_mulVec_eq_zero_iff (M := (M.submatrix emb id)ᵀ)).mpr
        (by rw [Matrix.det_transpose]; exact hdet0)
      rcases hdep with ⟨v, hv_ne, hv_zero⟩
      have hsum : ∑ j : Fin k, v j • (M.submatrix emb id) j = 0 := by
        ext t
        have ht := congrFun hv_zero t
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using ht
      have h0 := Fintype.linearIndependent_iff.mp hind_rows v hsum
      exact hv_ne (funext h0)
    exact hdet_ne (hminors emb)

theorem solution : type_of% @OMA.S_arxiv_1910_03305.main := by
  intro m n k a
  have hfit : fittingConfigurations (m := m) a = zeroLocus ℂ (minorIdeal (m := m) a) := by
    ext x
    simp only [fittingConfigurations, Set.mem_ofPred_eq, zeroLocus, minorIdeal]
    rw [exists_ne_zero_mulVec_iff_all_minors_zero]
    constructor
    · intro hmin p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨rows, rfl⟩
        have hdet : aeval x ((monomialMatrix a).submatrix rows id).det =
            (((monomialMatrix a).map (aeval x)).submatrix rows id).det := by
          change (aeval x).toRingHom ((monomialMatrix a).submatrix rows id).det = _
          rw [RingHom.map_det]
          rfl
        rw [hdet]
        exact hmin rows
      · simp
      · intro p q _ _ hp hq; rw [map_add, hp, hq, add_zero]
      · intro r p _ hp; rw [smul_eq_mul, map_mul, hp, mul_zero]
    · intro hzero rows
      have hmem : ((monomialMatrix a).submatrix rows id).det ∈ minorIdeal (m := m) a :=
        Ideal.subset_span ⟨rows, rfl⟩
      have hval := hzero _ hmem
      have hdet : aeval x ((monomialMatrix a).submatrix rows id).det =
          (((monomialMatrix a).map (aeval x)).submatrix rows id).det := by
        change (aeval x).toRingHom ((monomialMatrix a).submatrix rows id).det = _
        rw [RingHom.map_det]
        rfl
      rwa [hdet] at hval
  rw [hfit]
  apply Set.Subset.antisymm
  · intro x hx p hp
    exact hx p (fun y hy => hy p hp)
  · intro x hx p hp
    exact hp x hx

end OMA.P_arxiv_1910_03305

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305.main :=
  OMA.P_arxiv_1910_03305.solution
