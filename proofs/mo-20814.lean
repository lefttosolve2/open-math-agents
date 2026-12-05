import OMAStatements.S_mo_20814
import Mathlib

namespace OMA20814

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

lemma memZ (X : SL2) :
    X ∈ Subgroup.center SL2 ↔ (X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 = X 1 1) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    have e : ∀ i j, X i j = Matrix.diagonal (fun _ : Fin 2 => r) i j := fun i j => by
      rw [← Matrix.scalar_apply, h]
    refine ⟨?_, ?_, ?_⟩
    · rw [e, Matrix.diagonal_apply_ne _ (by decide)]
    · rw [e, Matrix.diagonal_apply_ne _ (by decide)]
    · rw [e 0 0, e 1 1, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rintro ⟨h1, h2, h3⟩
    have hd := X.det_coe
    rw [Matrix.det_fin_two] at hd
    refine ⟨X 0 0, ?_, ?_⟩
    · simp only [Fintype.card_fin]
      rw [h1, ← h3] at hd
      linarith
    · ext i j
      rw [Matrix.scalar_apply]
      fin_cases i <;> fin_cases j
      · exact Matrix.diagonal_apply_eq _ _
      · exact (Matrix.diagonal_apply_ne _ (by decide)).trans h1.symm
      · exact (Matrix.diagonal_apply_ne _ (by decide)).trans h2.symm
      · exact (Matrix.diagonal_apply_eq _ _).trans h3

lemma tr0 (A : SL2) (h1 : A ∉ Subgroup.center SL2) (h2 : A * A ∈ Subgroup.center SL2) :
    A 0 0 + A 1 1 = 0 := by
  rw [memZ] at h1 h2
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h2
  obtain ⟨h01, h10, h00⟩ := h2
  by_contra ht
  apply h1
  refine ⟨?_, ?_, ?_⟩
  · have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination h01
    exact (mul_eq_zero.1 this).resolve_right ht
  · have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination h10
    exact (mul_eq_zero.1 this).resolve_right ht
  · have : (A 0 0 - A 1 1) * (A 0 0 + A 1 1) = 0 := by linear_combination h00
    have := (mul_eq_zero.1 this).resolve_right ht
    linarith

lemma tr1 (B : SL2) (h1 : B ∉ Subgroup.center SL2) (h2 : B * B * B ∈ Subgroup.center SL2) :
    (B 0 0 + B 1 1) ^ 2 = 1 := by
  rw [memZ] at h1 h2
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h2
  obtain ⟨h01, h10, h00⟩ := h2
  have hd := B.det_coe
  rw [Matrix.det_fin_two] at hd
  by_contra ht
  have ht' : (B 0 0 + B 1 1) ^ 2 - 1 ≠ 0 := fun h => ht (by linarith)
  apply h1
  refine ⟨?_, ?_, ?_⟩
  · have : B 0 1 * ((B 0 0 + B 1 1) ^ 2 - 1) = 0 := by linear_combination h01 + B 0 1 * hd
    exact (mul_eq_zero.1 this).resolve_right ht'
  · have : B 1 0 * ((B 0 0 + B 1 1) ^ 2 - 1) = 0 := by linear_combination h10 + B 1 0 * hd
    exact (mul_eq_zero.1 this).resolve_right ht'
  · have : (B 0 0 - B 1 1) * ((B 0 0 + B 1 1) ^ 2 - 1) = 0 := by
      linear_combination h00 + (B 0 0 - B 1 1) * hd
    have := (mul_eq_zero.1 this).resolve_right ht'
    linarith

lemma noS3 (A B : SL2) (hA : A 0 0 + A 1 1 = 0) (hAB : (A * B) 0 0 + (A * B) 1 1 = 0)
    (hB : (B 0 0 + B 1 1) ^ 2 = 1) : False := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hAB
  have hdA := A.det_coe
  have hdB := B.det_coe
  rw [Matrix.det_fin_two] at hdA hdB
  have e1 : A 0 1 * B 1 0 + A 1 0 * B 0 1 = -(A 0 0 * (B 0 0 - B 1 1)) := by
    linear_combination hAB - B 1 1 * hA
  have e2 : A 0 1 * A 1 0 = -1 - A 0 0 ^ 2 := by
    linear_combination (-1 : ℤ) * hdA + A 0 0 * hA
  have e3 : 4 * (B 0 1 * B 1 0) = -3 - (B 0 0 - B 1 1) ^ 2 := by
    linear_combination (-4 : ℤ) * hdB + hB
  have key : (A 0 1 * B 1 0 - A 1 0 * B 0 1) ^ 2 =
      (A 0 1 * B 1 0 + A 1 0 * B 0 1) ^ 2 - (A 0 1 * A 1 0) * (4 * (B 0 1 * B 1 0)) := by ring
  rw [e1, e2, e3] at key
  nlinarith [sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1), sq_nonneg (A 0 0),
    sq_nonneg (B 0 0 - B 1 1)]

end OMA20814

open OMA20814
theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f (Equiv.swap 0 1))
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (f (Equiv.swap 0 1 * Equiv.swap 1 2))
  have hs : ∀ (g : Equiv.Perm (Fin 3)) (X : SL2),
      (QuotientGroup.mk X : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) = f g →
      (X ∈ Subgroup.center SL2 ↔ g = 1) := by
    intro g X hX
    rw [← QuotientGroup.eq_one_iff, hX]
    constructor
    · intro h
      exact hf (by rw [h, map_one])
    · intro h
      rw [h, map_one]
  have h1 : A ∉ Subgroup.center SL2 := fun h => by
    have := (hs _ A hA).1 h
    revert this
    decide
  have h2 : A * A ∈ Subgroup.center SL2 :=
    (hs (Equiv.swap 0 1 * Equiv.swap 0 1) (A * A)
      (by simp only [QuotientGroup.mk_mul, hA, hB, map_mul])).2 (by decide)
  have h3 : B ∉ Subgroup.center SL2 := fun h => by
    have := (hs _ B hB).1 h
    revert this
    decide
  have h4 : B * B * B ∈ Subgroup.center SL2 :=
    (hs ((Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2) *
        (Equiv.swap 0 1 * Equiv.swap 1 2)) (B * B * B)
      (by simp only [QuotientGroup.mk_mul, hA, hB, map_mul])).2 (by decide)
  have hAB : (QuotientGroup.mk (A * B) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) =
      f (Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2)) := by
    simp only [QuotientGroup.mk_mul, hA, hB, map_mul]
  have h5 : A * B ∉ Subgroup.center SL2 := fun h => by
    have := (hs _ (A * B) hAB).1 h
    revert this
    decide
  have h6 : (A * B) * (A * B) ∈ Subgroup.center SL2 :=
    (hs ((Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2)) *
        (Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2))) ((A * B) * (A * B))
      (by simp only [QuotientGroup.mk_mul, hA, hB, map_mul])).2 (by decide)
  exact noS3 A B (tr0 A h1 h2) (tr0 (A * B) h5 h6) (tr1 B h3 h4)
