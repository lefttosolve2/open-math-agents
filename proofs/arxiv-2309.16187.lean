import OMAStatements.S_arxiv_2309_16187
import Mathlib

open OMA.S_arxiv_2309_16187
open scoped BigOperators

private def tailEquiv (m : ℕ) : (augmentation (m+1)).ker ≃ₗ[ℤ] (Fin m → ℤ) where
  toFun x i := x.val i.succ
  invFun y := ⟨Fin.cons (-∑ i, y i) y, by
    change (∑ i, Fin.cons (-∑ j, y j) y i) = 0
    simp [Fin.sum_univ_succ]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := x.property
      change (∑ j, x.val j) = 0 at h
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.cons_zero]
      omega
    · simp
  right_inv y := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  classical
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    let b := (Pi.basisFun ℤ (Fin m)).map (tailEquiv m).symm
    let e := b.dualBasis.equivFun
    exact ⟨⟨e⟩, by simpa using e.finrank_eq⟩
