import OMAStatements.S_mo_390125
import Mathlib

namespace W244A
open Matrix

lemma fwd {n : ℕ} (B L U : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) (hLd : L.det ≠ 0)
    (hU : ∀ i j : Fin n, j < i → U i j = 0) (hUd : ∀ i : Fin n, U i i = 1)
    (hB : B = L * U) (k : ℕ) (hk : k < n) :
    (B.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
  set ι := Fin.castLE hk.le with hι
  have hinj : Function.Injective ι := Fin.castLE_injective _
  have hsub : B.submatrix ι ι = L.submatrix ι ι * U.submatrix ι ι := by
    ext a b
    simp only [hB, submatrix_apply, mul_apply]
    symm
    apply Fintype.sum_of_injective ι hinj
    · intro l hl
      have : ι a < l := by
        by_contra h
        have h := not_lt.mp h
        apply hl
        refine ⟨⟨l.val, lt_of_le_of_lt h (by simp [ι])⟩, ?_⟩
        ext; simp [ι]
      rw [hL _ _ this, zero_mul]
    · intro c; rfl
  rw [hsub, det_mul]
  have hLl : L.IsLowerTriangular := fun i j h => hL i j h
  have hUu : U.IsUpperTriangular := fun i j h => hU i j h
  have h1 : (L.submatrix ι ι).IsLowerTriangular := fun i j h => hL _ _ ((Fin.castLE_lt_castLE_iff _).2 h)
  have h2 : (U.submatrix ι ι).IsUpperTriangular := fun i j h => hU _ _ ((Fin.castLE_lt_castLE_iff _).2 h)
  rw [det_of_isLowerTriangular _ h1, det_of_isUpperTriangular h2]
  simp only [submatrix_apply, hUd, Finset.prod_const_one, mul_one]
  rw [det_of_isLowerTriangular _ hLl] at hLd
  rw [Finset.prod_ne_zero_iff] at hLd ⊢
  intro a _
  exact hLd _ (Finset.mem_univ _)


noncomputable def colw {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : Fin j.val → ℝ :=
  -((B.submatrix (Fin.castLE j.isLt.le) (Fin.castLE j.isLt.le))⁻¹ *ᵥ
    fun a => B (Fin.castLE j.isLt.le a) j)

noncomputable def Vm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun l j => if h : l.val < j.val then colw B j ⟨l.val, h⟩ else if l = j then 1 else 0

lemma Vm_upper {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : (Vm B).IsUpperTriangular := by
  intro i j h
  have h' : j < i := h
  simp only [Vm]
  rw [dif_neg (by omega), if_neg (by omega)]

lemma Vm_diag {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Vm B i i = 1 := by
  simp [Vm]

lemma Vm_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : (Vm B).det = 1 := by
  rw [det_of_isUpperTriangular (Vm_upper B)]
  simp [Vm_diag]

lemma BV_lower {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ (k : ℕ) (hk : k < n), (B.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0)
    (i j : Fin n) (hij : i < j) : (B * Vm B) i j = 0 := by
  set ι := Fin.castLE j.isLt.le with hι
  set M := B.submatrix ι ι with hM
  have hinj : Function.Injective (fun o : Option (Fin j.val) => o.elim j ι) := by
    intro a b hab
    cases a <;> cases b <;> simp only [Option.elim] at hab
    · rfl
    · exfalso; have := (Fin.ext_iff.mp hab); simp [ι] at this; omega
    · exfalso; have := (Fin.ext_iff.mp hab); simp [ι] at this; omega
    · rw [Fin.castLE_injective _ hab]
  rw [mul_apply]
  rw [← Fintype.sum_of_injective (fun o : Option (Fin j.val) => o.elim j ι) hinj
    (fun o => B i (o.elim j ι) * Vm B (o.elim j ι) j)]
  · rw [Fintype.sum_option]
    simp only [Option.elim, Vm_diag, mul_one]
    have hcol : ∀ a : Fin j.val, Vm B (ι a) j = colw B j a := by
      intro a
      simp only [Vm, ι, Fin.val_castLE]
      rw [dif_pos a.isLt]
    simp only [hcol]
    have hi : i = ι ⟨i.val, hij⟩ := by ext; simp [ι]
    have key : ∑ a : Fin j.val, B i (ι a) * colw B j a = (M *ᵥ colw B j) ⟨i.val, hij⟩ := by
      simp only [mulVec, dotProduct, M, submatrix_apply]
      rw [← hi]
    rw [key]
    have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (hm j.val j.isLt)
    simp only [colw, mulVec_neg, mulVec_mulVec]
    rw [← hM, mul_nonsing_inv _ hdet, one_mulVec]
    simp only [Pi.neg_apply]
    have hc : Fin.castLE j.isLt.le (⟨i.val, hij⟩ : Fin j.val) = i := by ext; simp
    rw [hc]
    ring
  · intro l hl
    have : j < l := by
      by_contra h
      have h := not_lt.mp h
      rcases h.lt_or_eq with h | h
      · exact hl ⟨some ⟨l.val, h⟩, by ext; simp [ι]⟩
      · exact hl ⟨none, by simp [h]⟩
    rw [Vm_upper B this, mul_zero]
  · intro o; rfl

lemma bwd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (hm : ∀ (k : ℕ) (hk : k < n), (B.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0) :
    ∃ L U : Matrix (Fin n) (Fin n) ℝ,
          (∀ i j : Fin n, i < j → L i j = 0) ∧
          L.det ≠ 0 ∧
          (∀ i j : Fin n, j < i → U i j = 0) ∧
          (∀ i : Fin n, U i i = 1) ∧
          B = L * U := by
  have hVu : IsUnit (Vm B).det := by rw [Vm_det]; exact isUnit_one
  have hUu : (Vm B)⁻¹.IsUpperTriangular := by
    have : Invertible (Vm B) := invertibleOfIsUnitDet _ hVu
    exact blockTriangular_inv_of_blockTriangular (Vm_upper B)
  refine ⟨B * Vm B, (Vm B)⁻¹, BV_lower B hm, ?_, fun i j h => hUu h, ?_, ?_⟩
  · rw [det_mul, Vm_det, mul_one]; exact hB
  · intro i
    have h1 : ((Vm B)⁻¹ * Vm B) i i = 1 := by
      rw [nonsing_inv_mul _ hVu]; simp
    rw [mul_apply, Finset.sum_eq_single i] at h1
    · rw [Vm_diag, mul_one] at h1; exact h1
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hUu h, zero_mul]
      · rw [Vm_upper B h, mul_zero]
    · simp
  · rw [Matrix.mul_assoc, mul_nonsing_inv _ hVu, Matrix.mul_one]

end W244A

theorem OMA.solution : type_of% @OMA.S_mo_390125.main := by
  intro n A σ hA
  have hB : (A.submatrix σ id).det ≠ 0 := by
    rw [Matrix.det_permute]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) hA
  constructor
  · rintro ⟨L, U, hL, hLd, hU, hUd, he⟩ k hk
    exact W244A.fwd _ L U hL hLd hU hUd he k hk
  · intro hm
    exact W244A.bwd _ hB hm
