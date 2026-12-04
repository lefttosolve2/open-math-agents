import OMAStatements.S_arxiv_1910_03305
import Mathlib

namespace OMA.X_arxiv_1910_03305
open MvPolynomial Matrix

theorem lin {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) :
    (∃ β : Fin k → ℂ, β ≠ 0 ∧ A *ᵥ β = 0) ↔
      ∀ rows : Fin k ↪ Fin m, (A.submatrix rows id).det = 0 := by
  constructor
  · rintro ⟨β, hβ, hAβ⟩ rows
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨β, hβ, ?_⟩
    funext i
    have := congrFun hAβ (rows i)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this
  · intro h
    by_contra hne
    push Not at hne
    have hinj : Function.Injective A.mulVec := by
      intro x y hxy
      by_contra hxy'
      apply hne (x - y) (sub_ne_zero.mpr hxy')
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hcol : LinearIndependent ℂ A.col := Matrix.mulVec_injective_iff.mp hinj
    have hrank : A.rank = k := by
      rw [← rank_transpose]
      have := (show LinearIndependent ℂ Aᵀ.row from by rwa [row_transpose]).rank_matrix
      simpa using this
    obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℂ A.row
    have : Fintype κ := Fintype.ofInjective a ha
    have hcard : Fintype.card κ = k := by
      rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan, ← rank_eq_finrank_span_row, hrank]
    let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    let rows : Fin k ↪ Fin m := ⟨a ∘ e, ha.comp e.injective⟩
    apply (Matrix.isUnit_iff_isUnit_det _).mp _ |>.ne_zero (h rows)
    · have hli2 : LinearIndependent ℂ (A.submatrix rows id).row := by
        have := hli.comp e e.injective
        exact this
      exact Matrix.linearIndependent_rows_iff_isUnit.mp hli2


open OMA.S_arxiv_1910_03305 in
theorem fit_eq {m n k : ℕ} (a : Fin k → Fin n → ℕ) :
    fittingConfigurations (m := m) a = zeroLocus ℂ (minorIdeal (m := m) a) := by
  ext x
  rw [minorIdeal, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range]
  unfold fittingConfigurations
  simp only [Set.mem_ofPred_eq]
  rw [lin]
  apply forall_congr'
  intro rows
  rw [AlgHom.map_det]
  rfl

end OMA.X_arxiv_1910_03305

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305.main := by
  intro m n k a
  rw [OMA.X_arxiv_1910_03305.fit_eq]
  apply le_antisymm
  · exact zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _)
  · exact zeroLocus_vanishingIdeal_le _
