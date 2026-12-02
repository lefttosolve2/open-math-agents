import OMAStatements.S_mo_39514

namespace OMA.X_mo_39514

open Matrix OMA.S_mo_39514

private theorem det_formula {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ω : ℂ)
    (hA : ∀ i, A i i ≠ 0) : (Lrel ω A).det = (1 - ω) ^ n := by
  let B := Dm A - ω • Em A
  let C := (1 - ω) • Dm A + ω • Fm A
  have hlow : B.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hij' : i ≠ j := ne_of_lt hij
    simp [B, Dm, Em, diagonal_apply_ne _ hij', not_lt_of_ge hij.le]
  have hupp : C.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hij' : i ≠ j := ne_of_gt hij
    simp [C, Dm, Fm, diagonal_apply_ne _ hij', not_lt_of_ge hij.le]
  have hB : B.det = ∏ i, A i i := by
    rw [det_of_isLowerTriangular _ hlow]
    simp [B, Dm, Em]
  have hC : C.det = (1 - ω) ^ n * B.det := by
    rw [det_of_isUpperTriangular hupp, hB]
    simp [C, Dm, Fm, Finset.prod_mul_distrib]
  have hinv := det_nonsing_inv_mul_det B (isUnit_iff_ne_zero.mpr (by
    rw [hB]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hA i))
  change (B⁻¹ * C).det = _
  rw [det_mul, hC, mul_left_comm, hinv, mul_one]

private theorem norm_prod (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ < 1) :
    ‖s.prod‖ ≤ 1 ∧ (s ≠ 0 → ‖s.prod‖ < 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := h x (by simp)
    have hs : ‖s.prod‖ ≤ 1 := (ih fun y hy => h y (by simp [hy])).1
    have hxs : ‖(x ::ₘ s).prod‖ < 1 := by
      rw [Multiset.prod_cons, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt hx
    exact ⟨hxs.le, fun _ => hxs⟩

theorem result : type_of% @OMA.S_mo_39514.main := by
  intro n A ω hA
  have hDet := det_formula A ω hA
  refine ⟨hDet, fun hn hRoots => ?_⟩
  have hCard : (Lrel ω A).charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : (Lrel ω A).charpoly.roots ≠ 0 := by
    intro hzero
    rw [hzero, Multiset.card_zero] at hCard
    omega
  have hNorm := (norm_prod (Lrel ω A).charpoly.roots hRoots).2 hne
  rw [← Matrix.det_eq_prod_roots_charpoly, hDet, norm_pow] at hNorm
  rw [← norm_sub_rev]
  exact lt_of_not_ge fun h => (not_lt_of_ge (one_le_pow₀ h)) hNorm

end OMA.X_mo_39514

theorem OMA.solution : type_of% @OMA.S_mo_39514.main := by
  exact OMA.X_mo_39514.result
