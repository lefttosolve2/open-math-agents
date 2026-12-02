import OMAStatements.S_mo_20814
import Mathlib

namespace MO20814

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

theorem cen_iff (A : SL2) : A ∈ Subgroup.center SL2 ↔
    (A.1 0 1 = 0 ∧ A.1 1 0 = 0 ∧ A.1 0 0 = A.1 1 1) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide)] at h01 h10
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00 h11
    exact ⟨h01.symm, h10.symm, by rw [← h00, ← h11]⟩
  · rintro ⟨h01, h10, h00⟩
    refine ⟨A.1 0 0, ?_, ?_⟩
    · have hdet := A.2
      rw [Matrix.det_fin_two] at hdet
      rw [Fintype.card_fin]
      rw [h01, h10, ← h00] at hdet
      linear_combination hdet
    · ext i j
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]

theorem sq_cen (A : SL2) (h : A * A ∈ Subgroup.center SL2) :
    A ∈ Subgroup.center SL2 ∨ A.1 0 0 + A.1 1 1 = 0 := by
  rw [cen_iff] at h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hd : A.1 0 0 + A.1 1 1 = 0
  · exact Or.inr hd
  · left
    rw [cen_iff]
    have e1 : A.1 0 1 * (A.1 0 0 + A.1 1 1) = 0 := by linear_combination h1
    have e2 : A.1 1 0 * (A.1 0 0 + A.1 1 1) = 0 := by linear_combination h2
    have e3 : (A.1 0 0 - A.1 1 1) * (A.1 0 0 + A.1 1 1) = 0 := by linear_combination h3
    refine ⟨(mul_eq_zero.mp e1).resolve_right hd, (mul_eq_zero.mp e2).resolve_right hd, ?_⟩
    exact sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right hd)

theorem cube_cen (A : SL2) (h : A * A * A ∈ Subgroup.center SL2) (h' : A ∉ Subgroup.center SL2) :
    (A.1 0 0 + A.1 1 1) ^ 2 = 1 := by
  rw [cen_iff] at h h'
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hdet := A.2
  rw [Matrix.det_fin_two] at hdet
  by_contra hu
  have hu' : (A.1 0 0 + A.1 1 1) ^ 2 - 1 ≠ 0 := fun h0 => hu (sub_eq_zero.mp h0)
  have e1 : A.1 0 1 * ((A.1 0 0 + A.1 1 1) ^ 2 - 1) = 0 := by
    linear_combination h1 + A.1 0 1 * hdet
  have e2 : A.1 1 0 * ((A.1 0 0 + A.1 1 1) ^ 2 - 1) = 0 := by
    linear_combination h2 + A.1 1 0 * hdet
  have e3 : (A.1 0 0 - A.1 1 1) * ((A.1 0 0 + A.1 1 1) ^ 2 - 1) = 0 := by
    linear_combination h3 + (A.1 0 0 - A.1 1 1) * hdet
  exact h' ⟨(mul_eq_zero.mp e1).resolve_right hu', (mul_eq_zero.mp e2).resolve_right hu',
    sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right hu')⟩

theorem final (S T : SL2)
    (hS2 : S * S ∈ Subgroup.center SL2) (hS : S ∉ Subgroup.center SL2)
    (hT3 : T * T * T ∈ Subgroup.center SL2) (hT : T ∉ Subgroup.center SL2)
    (hST : (S * T) * (S * T) ∈ Subgroup.center SL2) : False := by
  have hdetS := S.2
  have hdetT := T.2
  rw [Matrix.det_fin_two] at hdetS hdetT
  have h3 := cube_cen T hT3 hT
  have hd : S.1 0 0 + S.1 1 1 = 0 := (sq_cen S hS2).resolve_left hS
  have h1 : S.1 0 0 ^ 2 + S.1 0 1 * S.1 1 0 + 1 = 0 := by
    have hd' : S.1 1 1 = -S.1 0 0 := by linarith
    rw [hd'] at hdetS
    linear_combination -hdetS
  have hd' : S.1 1 1 = -S.1 0 0 := by linarith
  rcases sq_cen (S * T) hST with hM | hM
  · rw [cen_iff] at hM
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hM
    obtain ⟨hi, hii, hiii⟩ := hM
    rw [hd'] at hii hiii
    have hA : (T.1 0 0 + T.1 1 1) * (S.1 0 1 * S.1 1 0 + S.1 0 0 ^ 2) = 0 := by
      linear_combination S.1 0 1 * hii + S.1 1 0 * hi + S.1 0 0 * hiii
    have ht : T.1 0 0 + T.1 1 1 = 0 := by
      linear_combination (-1 : ℤ) * hA + (T.1 0 0 + T.1 1 1) * h1
    rw [ht] at h3
    norm_num at h3
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hM
    rw [hd'] at hM
    have hE : (S.1 0 1 * T.1 1 0 - S.1 1 0 * T.1 0 1) ^ 2 + 3 + 3 * S.1 0 0 ^ 2
        + (T.1 0 0 - T.1 1 1) ^ 2 = 0 := by
      linear_combination (S.1 0 1 * T.1 1 0 + S.1 1 0 * T.1 0 1 - S.1 0 0 * (T.1 0 0 - T.1 1 1)) * hM
        - 4 * T.1 0 1 * T.1 1 0 * h1 - 4 * (S.1 0 0 ^ 2 + 1) * hdetT + (S.1 0 0 ^ 2 + 1) * h3
    nlinarith [sq_nonneg (S.1 0 1 * T.1 1 0 - S.1 1 0 * T.1 0 1), sq_nonneg (S.1 0 0),
      sq_nonneg (T.1 0 0 - T.1 1 1)]

end MO20814

theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  obtain ⟨S, hS⟩ := QuotientGroup.mk_surjective (f (Equiv.swap 0 1))
  obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (f (finRotate 3))
  have hs2 : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 0 1 = 1 := by decide
  have hr3 : (finRotate 3) * finRotate 3 * finRotate 3 = 1 := by decide
  have hsr : (Equiv.swap (0 : Fin 3) 1 * finRotate 3) * (Equiv.swap 0 1 * finRotate 3) = 1 := by
    decide
  have hs1 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have hr1 : finRotate 3 ≠ 1 := by decide
  have incl : ∀ (A : MO20814.SL2) (g : Equiv.Perm (Fin 3)),
      (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) = f g → g = 1 →
      A ∈ Subgroup.center MO20814.SL2 := by
    intro A g hA hg
    rw [hg, map_one] at hA
    exact (QuotientGroup.eq_one_iff A).mp hA
  have excl : ∀ (A : MO20814.SL2) (g : Equiv.Perm (Fin 3)),
      (QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) = f g → g ≠ 1 →
      A ∉ Subgroup.center MO20814.SL2 := by
    intro A g hA hg hc
    have h1 : f g = 1 := by rw [← hA]; exact (QuotientGroup.eq_one_iff A).mpr hc
    exact hg (hf (h1.trans (map_one f).symm))
  refine MO20814.final S T (incl _ _ ?_ hs2) (excl _ _ hS hs1) (incl _ _ ?_ hr3) (excl _ _ hT hr1)
    (incl _ _ ?_ hsr)
  · rw [QuotientGroup.mk_mul, hS, ← map_mul]
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hT, ← map_mul, ← map_mul]
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hS, hT, ← map_mul, ← map_mul]
