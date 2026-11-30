import OMAStatements.S_mo_489438
import Mathlib

namespace OMA.B489438

theorem amgm {ι : Type*} (s : Finset ι) (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / (s.card : ℝ)) ^ s.card := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simp
  have h := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hpos) hz
  simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  have hp : 0 ≤ ∏ i ∈ s, z i := Finset.prod_nonneg hz
  have hk : (s.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  calc ∏ i ∈ s, z i = ((∏ i ∈ s, z i) ^ ((s.card : ℝ))⁻¹) ^ s.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp, inv_mul_cancel₀ hk, Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h _

end OMA.B489438

theorem OMA.solution : type_of% @OMA.S_mo_489438.main := by
  intro n T hT i
  have hA := Matrix.isHermitian_conjTranspose_mul_self T
  have hev : ∀ j, 0 ≤ hA.eigenvalues j := fun j =>
    Matrix.eigenvalues_conjTranspose_mul_self_nonneg T j
  have hdet : ∏ j, hA.eigenvalues j = ∏ j, Complex.normSq (T j j) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_prod]
    have hd : (∏ j, (hA.eigenvalues j : ℂ)) = Matrix.det (T.conjTranspose * T) :=
      hA.det_eq_prod_eigenvalues.symm
    rw [hd, Matrix.det_mul, Matrix.det_conjTranspose,
      Matrix.det_of_isUpperTriangular hT, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self]
  have htr : ∑ j, hA.eigenvalues j = ∑ j, ∑ k, Complex.normSq (T k j) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum]
    have ht : (∑ j, (hA.eigenvalues j : ℂ)) = Matrix.trace (T.conjTranspose * T) :=
      hA.trace_eq_sum_eigenvalues.symm
    rw [ht]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
  rw [← hdet, ← htr]
  apply Real.sqrt_le_sqrt
  set ev := hA.eigenvalues
  set s := Finset.univ.erase i
  have hcard : s.card = n - 1 := by
    simp [s, Finset.card_erase_of_mem]
  have hprod : ∏ j, ev j = ev i * ∏ j ∈ s, ev j := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hsum : ∑ j, ev j = ev i + ∑ j ∈ s, ev j := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have ham := OMA.B489438.amgm s ev (fun j _ => hev j)
  rw [hcard] at ham
  have hle : ∏ j ∈ s, ev j ≤ ((∑ j, ev j) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
    refine ham.trans (pow_le_pow_left₀ ?_ ?_ _)
    · exact div_nonneg (Finset.sum_nonneg (fun j _ => hev j)) (Nat.cast_nonneg _)
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [hsum]; linarith [hev i]
  rcases (pow_nonneg (div_nonneg (Finset.sum_nonneg (fun j _ => hev j))
      (Nat.cast_nonneg ((n - 1 : ℕ) : ℕ))) (n - 1) :
      (0 : ℝ) ≤ ((∑ j, ev j) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact hev i
  · rw [div_le_iff₀ hpos, hprod]
    exact mul_le_mul_of_nonneg_left hle (hev i)
