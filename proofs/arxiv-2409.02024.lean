import OMAStatements.S_arxiv_2409_02024

namespace OMA.X_arxiv_2409_02024

open Finset Polynomial

theorem result : type_of% @OMA.S_arxiv_2409_02024.main := by
  intro R _ n x
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  let _ : Nontrivial R := h
  let P : R[X] := ∏ j, (X - C (x j))
  have hPmonic : P.Monic := monic_prod_X_sub_C _ _
  have hPdeg : P.natDegree = n+1 := by
    unfold P
    rw [natDegree_prod_of_monic]
    · simp
    · exact fun j _ => monic_X_sub_C (x j)
  have hPcoeff : P.coeff n = -∑ j, x j := by
    simpa [P] using prod_X_sub_C_coeff_card_pred (univ : Finset (Fin (n+1))) x (by simp)
  let Q : R[X] := X^(n+1) - P
  have hQdeg : Q.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.2
    intro m hm
    by_cases he : m = n+1
    · subst m
      have h := hPmonic.coeff_natDegree
      rw [hPdeg] at h
      simp [Q, coeff_X_pow, h]
    · have hh : P.natDegree < m := by omega
      simp [Q, coeff_X_pow, he, coeff_eq_zero_of_natDegree_lt hh]
  have hQcoeff : Q.coeff n = ∑ j, x j := by
    simp [Q, coeff_X_pow, hPcoeff]
  have hQeval (j : Fin (n+1)) : Q.eval (x j) = x j ^ (n+1) := by
    have hz : P.eval (x j) = 0 := by
      unfold P
      rw [eval_prod]
      exact prod_eq_zero (mem_univ j) (by simp)
    simp [Q, hz]
  let V : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => x j ^ (i : ℕ)
  have hrow : (∑ i : Fin (n+1), Q.coeff i.val • V i) = fun j => x j ^ (n+1) := by
    ext j
    rw [Finset.sum_apply]
    change (∑ i : Fin (n+1), Q.coeff i.val * x j ^ i.val) = x j ^ (n+1)
    rw [← hQeval j, eval_eq_sum_range' (by omega : Q.natDegree < n+1)]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => Q.coeff i * x j ^ i) (n+1)
  have hnew : (Matrix.of fun i j : Fin (n+1) => x j ^ (if i = Fin.last n then n+1 else i.val)) =
      V.updateRow (Fin.last n) (fun j => x j ^ (n+1)) := by
    ext i j
    by_cases h : i = Fin.last n <;> simp [Matrix.updateRow_apply, V, h]
  rw [hnew, ← hrow, Matrix.det_updateRow_sum]
  change Q.coeff n * V.det = _
  rw [hQcoeff]

end OMA.X_arxiv_2409_02024

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02024.main := OMA.X_arxiv_2409_02024.result
