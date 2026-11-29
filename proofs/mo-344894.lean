import OMAStatements.S_mo_344894
import Mathlib

/-!
Divide `T` by `det P` and apply the adjugate: `P (adj P S') = det P • S' = T`.
-/

open OMA.S_mo_344894 in
theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hdet hdiv T
  choose S' hS' using fun j => hdiv (Matrix.det P) hdet (T j)
  refine ⟨fun j => ∑ k, P.adjugate j k • S' k, ?_⟩
  funext i
  show T i = ∑ j, P i j • ∑ k, P.adjugate j k • S' k
  have h1 : ∑ j, P i j • ∑ k, P.adjugate j k • S' k =
      ∑ k, (∑ j, P i j * P.adjugate j k) • S' k := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
  have h2 : ∀ k, ∑ j, P i j * P.adjugate j k = if i = k then P.det else 0 := by
    intro k
    have := congrFun (congrFun (Matrix.mul_adjugate P) i) k
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [h1]
  simp_rw [h2]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
    exact hS' i
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h
