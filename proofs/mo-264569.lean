import OMAStatements.S_mo_264569
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

open Function Matrix Set
open OMA.S_mo_264569

namespace BipartiteMatchingRank

variable {K L R : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype R]

private theorem fullRank_iff_minor (A : Matrix L R K) :
    A.rank = Fintype.card L ↔ ∃ j : L ↪ R, (A.submatrix id j).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨T, f, hf, hspan, hli⟩ := exists_linearIndependent' K A.col
    let _ : Fintype T := Fintype.ofInjective f hf
    have hcard : Fintype.card T = Fintype.card L := by
      calc Fintype.card T = Module.finrank K (Submodule.span K (Set.range (A.col ∘ f))) :=
             (Module.finrank_eq_card_basis (Module.Basis.span hli)).symm
         _ = A.rank := by rw [hspan, Matrix.rank_eq_finrank_span_cols]
         _ = Fintype.card L := h
    let e : L ≃ T := Fintype.equivOfCardEq hcard.symm
    let j : L ↪ R := ⟨f ∘ e, hf.comp e.injective⟩
    refine ⟨j, Matrix.nonsingular_iff_det_ne_zero.mp ?_⟩
    apply Matrix.Nonsingular.of_linearIndependent_col
    change LinearIndependent K ((A.col ∘ f) ∘ e)
    exact hli.comp e e.injective
  · rintro ⟨j, hj⟩
    apply le_antisymm A.rank_le_card_height
    calc Fintype.card L = (A.submatrix id j).rank := (Matrix.rank_of_det_ne_zero hj).symm
         _ ≤ A.rank := Matrix.rank_submatrix_le A id j

private theorem signed_sum_eq_det (E : L → R → Prop) (j : L ↪ R) :
    (signedMatchingSum E j : K) = ((biadjacency K L R E).submatrix id j).det := by
  classical
  rw [Matrix.det_apply', signedMatchingSum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : IsMatching E j σ
  · simp only [if_pos h]
    have hprod : (∏ i, ((biadjacency K L R E).submatrix id j) (σ i) i) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp [biadjacency, Matrix.submatrix, h i]
    rw [hprod, mul_one]
  · simp only [if_neg h, Int.cast_zero]
    obtain ⟨i,hi⟩ : ∃ i, ¬ E (σ i) (j i) := not_forall.mp h
    have hprod : (∏ k, ((biadjacency K L R E).submatrix id j) (σ k) k) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [biadjacency, Matrix.submatrix, hi]
    rw [hprod, mul_zero]

private theorem unique_sum (E : L → R → Prop) (j : L ↪ R) (σ : Equiv.Perm L)
    (hσ : IsMatching E j σ) (huniq : ∀ τ, IsMatching E j τ → τ = σ) :
    signedMatchingSum E j = (Equiv.Perm.sign σ : ℤ) := by
  classical
  unfold signedMatchingSum
  rw [Finset.sum_eq_single σ]
  · simp only [if_pos hσ]
  · intro τ _ hτσ
    exact if_neg (fun hτ => hτσ (huniq τ hτ))
  · simp

end BipartiteMatchingRank

theorem OMA.solution : type_of% @OMA.S_mo_264569.main := by
  intro K L R _ _ _ _ E
  have h := BipartiteMatchingRank.fullRank_iff_minor (biadjacency K L R E)
  simp only [← BipartiteMatchingRank.signed_sum_eq_det] at h
  refine ⟨h, ?_⟩
  intro j σ hσ huniq
  apply h.mpr
  refine ⟨j, ?_⟩
  rw [BipartiteMatchingRank.unique_sum E j σ hσ huniq]
  exact Units.ne_zero (Units.map (Int.castRingHom K).toMonoidHom (Equiv.Perm.sign σ))

