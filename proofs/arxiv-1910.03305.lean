import OMAStatements.S_arxiv_1910_03305

open scoped BigOperators
open MvPolynomial

namespace OMA.S_arxiv_1910_03305

private lemma exists_mulVec_eq_zero_iff_minors_zero {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    (∃ β : Fin k → ℂ, β ≠ 0 ∧ A.mulVec β = 0) ↔
      ∀ rows : Fin k ↪ Fin m, (A.submatrix rows id).det = 0 := by
  constructor
  · rintro ⟨β, hβ, hAβ⟩ rows
    set B : Matrix (Fin k) (Fin k) ℂ := A.submatrix rows id
    have hBβ : B.mulVec β = 0 := by
      ext i
      simpa [B, Matrix.mulVec, dotProduct] using congrFun hAβ (rows i)
    have hdetβ : B.det • β = 0 := by
      have h1 : (B.adjugate * B).mulVec β = 0 := by
        rw [← Matrix.mulVec_mulVec, hBβ, Matrix.mulVec_zero]
      rwa [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    rcases smul_eq_zero.mp hdetβ with hdet | hβ0
    · exact hdet
    · exact (hβ hβ0).elim
  · intro hminors
    by_contra hno
    push Not at hno
    set S : Submodule ℂ (Fin k → ℂ) := Submodule.span ℂ (Set.range fun i : Fin m => A i)
    have hS_top : S = ⊤ := by
      by_contra hne
      have hex : ∃ w : Fin k → ℂ, w ∉ S := by
        by_contra hall
        push Not at hall
        apply hne
        ext w
        simp [hall w]
      rcases hex with ⟨w, hw⟩
      have hq : S.mkQ w ≠ 0 := by
        intro h0
        exact hw ((Submodule.Quotient.mk_eq_zero S).mp h0)
      let b := Module.Basis.ofVectorSpace ℂ ((Fin k → ℂ) ⧸ S)
      have hrepr : b.repr (S.mkQ w) ≠ 0 := by
        intro h0
        exact hq (b.repr.injective (by simpa using h0))
      have hex_idx : ∃ idx, b.repr (S.mkQ w) idx ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hrepr (Finsupp.ext hall)
      rcases hex_idx with ⟨idx, hidx⟩
      let φ : (Fin k → ℂ) →ₗ[ℂ] ℂ := (b.coord idx).comp S.mkQ
      let β : Fin k → ℂ := fun j => φ (Pi.single j 1)
      have hφ_eval : ∀ v : Fin k → ℂ, φ v = ∑ j : Fin k, v j * β j := by
        intro v
        have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : ℂ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        have hφw : φ w = 0 := by
          rw [hφ_eval w]
          simp [hβ0]
        exact hidx hφw
      have hAβ : A.mulVec β = 0 := by
        ext i
        have hiS : A i ∈ S := Submodule.subset_span ⟨i, rfl⟩
        have hφi : φ (A i) = 0 := by
          dsimp only [φ]
          rw [LinearMap.comp_apply, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero S).mpr hiS, map_zero]
        simpa [Matrix.mulVec, dotProduct, hφ_eval (A i)] using hφi
      exact hno β hβ_ne hAβ
    rcases exists_linearIndependent ℂ (Set.range fun i : Fin m => A i) with
      ⟨s, hs_sub, hs_span, hs_li⟩
    have hsp : Submodule.span ℂ s = ⊤ := hs_span.trans hS_top
    have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
    let _ : Fintype s := hs_fin.fintype
    have hsp_range : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → Fin k → ℂ)) := by
      rw [Subtype.range_coe]
      exact hsp.ge
    let bs : Module.Basis s ℂ (Fin k → ℂ) := Module.Basis.mk hs_li hsp_range
    have hcard : Fintype.card s = k := by
      have h1 := Module.finrank_eq_card_basis bs
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    have hchoose : ∀ j : Fin k, ∃ i : Fin m, A i = (e j).val := fun j => hs_sub (e j).property
    choose rowFun hrowFun using hchoose
    have hrow_inj : Function.Injective rowFun := by
      intro j₁ j₂ h12
      have hv : (e j₁).val = (e j₂).val := by rw [← hrowFun j₁, ← hrowFun j₂, h12]
      exact e.injective (Subtype.ext hv)
    let rows : Fin k ↪ Fin m := ⟨rowFun, hrow_inj⟩
    set B : Matrix (Fin k) (Fin k) ℂ := A.submatrix rows id
    have hB_det : B.det = 0 := hminors rows
    have hBt_det : B.transpose.det = 0 := by rwa [Matrix.det_transpose]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hBt_det with ⟨v, hv_ne, hv_eq⟩
    have hli_rows : LinearIndependent ℂ (fun j : Fin k => B j) := by
      have hfun : (fun j : Fin k => B j) = (fun x : s => x.val) ∘ e := by
        funext j
        change A (rowFun j) = (e j).val
        exact hrowFun j
      rw [hfun]
      exact hs_li.comp e e.injective
    have hcomb : ∑ j : Fin k, v j • B j = 0 := by
      ext t
      have ht := congrFun hv_eq t
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at ht
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using ht
    have hv0 : ∀ j : Fin k, v j = 0 := fun j =>
      Fintype.linearIndependent_iff.mp hli_rows v hcomb j
    exact hv_ne (funext hv0)

end OMA.S_arxiv_1910_03305

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305.main := by
  intro m n k a
  have hfit : OMA.S_arxiv_1910_03305.fittingConfigurations (m := m) a =
      zeroLocus ℂ (OMA.S_arxiv_1910_03305.minorIdeal (m := m) a) := by
    ext x
    change (∃ β : Fin k → ℂ, β ≠ 0 ∧
        ((OMA.S_arxiv_1910_03305.monomialMatrix a).map (aeval x)).mulVec β = 0) ↔
      x ∈ zeroLocus ℂ (OMA.S_arxiv_1910_03305.minorIdeal (m := m) a)
    rw [OMA.S_arxiv_1910_03305.exists_mulVec_eq_zero_iff_minors_zero]
    simp only [zeroLocus, Set.mem_ofPred_eq]
    constructor
    · intro hmin p hp
      induction hp using Submodule.span_induction with
      | mem q hq =>
        rcases hq with ⟨rows, rfl⟩
        have hdet : aeval x (((OMA.S_arxiv_1910_03305.monomialMatrix a).submatrix rows id).det) =
            ((((OMA.S_arxiv_1910_03305.monomialMatrix a).map (aeval x)).submatrix rows id).det) := by
          rw [AlgHom.map_det]
          rfl
        exact hdet.trans (hmin rows)
      | zero => exact map_zero (aeval x)
      | add q₁ q₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | smul r q _ hq => rw [smul_eq_mul, map_mul, hq, mul_zero]
    · intro hzero rows
      have hmem : ((OMA.S_arxiv_1910_03305.monomialMatrix a).submatrix rows id).det ∈
          OMA.S_arxiv_1910_03305.minorIdeal (m := m) a :=
        Ideal.subset_span ⟨rows, rfl⟩
      have hev := hzero _ hmem
      have hdet : aeval x (((OMA.S_arxiv_1910_03305.monomialMatrix a).submatrix rows id).det) =
          ((((OMA.S_arxiv_1910_03305.monomialMatrix a).map (aeval x)).submatrix rows id).det) := by
        rw [AlgHom.map_det]
        rfl
      rw [← hdet]
      exact hev
  rw [hfit]
  ext x
  simp only [zeroLocus, vanishingIdeal, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hx p hp
    exact hx p fun y hy => hy p hp
  · intro hx p hp
    exact hp x hx
