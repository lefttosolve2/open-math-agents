import OMAStatements.S_mo_139567

/-!
In dimension two, disjoint supports force two invertible matrices to have
complementary permutation supports. Their sum therefore has determinant
equal to the sum of their determinants. This equality is invariant under
simultaneous left and right multiplication by invertible matrices.
-/

namespace OMA.DisjointSupports

open Matrix

private lemma det_add_of_disjoint {K : Type*} [Field K]
    (X Y : Matrix (Fin 2) (Fin 2) K) (hX : X.det ≠ 0) (hY : Y.det ≠ 0)
    (h : ∀ i j, X i j = 0 ∨ Y i j = 0) :
    (X + Y).det = X.det + Y.det := by
  simp only [det_fin_two, Matrix.add_apply] at *
  rcases h 0 0 with h₁ | h₁ <;> rcases h 0 1 with h₂ | h₂ <;>
    rcases h 1 0 with h₃ | h₃ <;> rcases h 1 1 with h₄ | h₄ <;>
    simp_all <;> ring

end OMA.DisjointSupports

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139567.main) := by
  intro hall
  let L : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2, -1]
  have orthogonal : (L.conjTranspose * M).trace = 0 := by
    norm_num [L, M, trace, Fin.sum_univ_two, mul_apply, conjTranspose_apply, diagonal]
    rw [show (starRingEnd ℂ) 2 = (2 : ℂ) from map_ofNat _ 2]
    ring
  obtain ⟨U, V, h⟩ := hall 2 2 L M orthogonal
  let u : Matrix (Fin 2) (Fin 2) ℂ := U
  let v : Matrix (Fin 2) (Fin 2) ℂ := V
  have du : u.det ≠ 0 := (Matrix.UnitaryGroup.det_isUnit U).ne_zero
  have dv : v.det ≠ 0 := (Matrix.UnitaryGroup.det_isUnit V).ne_zero
  have dl : L.det = 2 := by norm_num [L, det_diagonal, Fin.prod_univ_two]
  have dm : M.det = -2 := by norm_num [M, det_diagonal, Fin.prod_univ_two]
  have ds : (L + M).det = 3 := by
    norm_num [L, M, det_fin_two, diagonal]
  have eq := OMA.DisjointSupports.det_add_of_disjoint (u * L * v) (u * M * v)
    (by simp [det_mul, du, dv, dl]) (by simp [det_mul, du, dv, dm]) h
  rw [← add_mul, ← mul_add] at eq
  simp only [det_mul, ds, dl, dm] at eq
  exact (mul_ne_zero du dv) (by linear_combination (norm := ring_nf) eq / 3)
