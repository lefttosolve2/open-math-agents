import OMAStatements.S_mo_331142
import Mathlib

open Matrix
open scoped MatrixGroups
open OMA.S_mo_331142

theorem OMA.aux_block_apply {k : Type} [Field k] (A : SL(2, k)) :
    ((block A : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      !![A 0 0, 0, A 0 1; 0, 1, 0; A 1 0, 0, A 1 1] := rfl

theorem OMA.aux_upper_apply {k : Type} [Field k] :
    ((upper k : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      !![1, 1, 0; 0, 1, 1; 0, 0, 1] := rfl

theorem OMA.aux_root_apply {k : Type} [Field k] (x : k) :
    ((root x : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      !![1, 0, x; 0, 1, 0; 0, 0, 1] := rfl

theorem OMA.aux_block_one {k : Type} [Field k] : block (1 : SL(2, k)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.aux_block_apply]

theorem OMA.aux_block_mul {k : Type} [Field k] (A B : SL(2, k)) :
    block (A * B) = block A * block B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.aux_block_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_mul]

theorem OMA.aux_root_zero {k : Type} [Field k] : root (0 : k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.aux_root_apply]

theorem OMA.aux_root_add {k : Type} [Field k] (x y : k) :
    root (x + y) = root x * root y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.aux_root_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.SpecialLinearGroup.coe_mul, add_comm]

theorem OMA.aux_block_inj {k : Type} [Field k] (A B : SL(2, k)) (h : block A = block B) :
    A = B := by
  have h00 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 0 0) h
  have h02 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 0 2) h
  have h20 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 2 0) h
  have h22 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 2 2) h
  simp [OMA.aux_block_apply] at h00 h02 h20 h22
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h02
  · exact h20
  · exact h22

theorem OMA.aux_root_inj {k : Type} [Field k] (x y : k) (h : root x = root y) :
    x = y := by
  have h02 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 0 2) h
  simpa [OMA.aux_root_apply] using h02

theorem OMA.aux_forward {k : Type} [Field k] (A B : SL(2, k))
    (h : upper k * block B = block A * upper k) : block A = root (A 0 1) := by
  have h01 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 0 1) h
  have h10 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 1 0) h
  have h20 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 2 0) h
  have h12 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 1 2) h
  have h22 := congrArg (fun N : SL(3, k) => (N : Matrix (Fin 3) (Fin 3) k) 2 2) h
  simp [OMA.aux_block_apply, OMA.aux_upper_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.SpecialLinearGroup.coe_mul] at h01 h10 h20 h12 h22
  -- h01 : 1 = A 0 0, h10 : B 1 0 = 0, h20 : B 1 0 = A 1 0, h12 : B 1 1 = 1, h22 : B 1 1 = A 1 1
  have hp : A 0 0 = 1 := h01.symm
  have hr : A 1 0 = 0 := by rw [← h20]; exact h10
  have hs : A 1 1 = 1 := by rw [← h22]; exact h12
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.aux_block_apply, OMA.aux_root_apply, hp, hr, hs]

theorem OMA.aux_elem {k : Type} [Field k] (x : k) :
    ∃ A : SL(2, k), A 0 0 = 1 ∧ A 0 1 = x ∧ A 1 0 = 0 ∧ A 1 1 = 1 :=
  ⟨⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩, rfl, rfl, rfl, rfl⟩

theorem OMA.aux_backward {k : Type} [Field k] (x : k) :
    ∃ A : SL(2, k), block A = root x ∧ upper k * block A = root x * upper k := by
  obtain ⟨A, h00, h01, h10, h11⟩ := OMA.aux_elem x
  refine ⟨A, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.aux_block_apply, OMA.aux_root_apply, h00, h01, h10, h11]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.aux_block_apply, OMA.aux_root_apply, OMA.aux_upper_apply, Matrix.mul_apply,
        Fin.sum_univ_three, Matrix.SpecialLinearGroup.coe_mul, h00, h01, h10, h11]

theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  refine ⟨{ toFun := block, map_one' := OMA.aux_block_one, map_mul' := OMA.aux_block_mul },
    { toFun := fun x => root (Multiplicative.toAdd x), map_one' := OMA.aux_root_zero,
      map_mul' := fun x y => OMA.aux_root_add _ _ }, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    rfl
  · intro x
    rfl
  · intro A B h
    exact OMA.aux_block_inj A B h
  · intro x y h
    have := OMA.aux_root_inj _ _ h
    exact Multiplicative.toAdd.injective this
  · intro M
    constructor
    · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
      have hA' : block A = M := hA
      have hB' : upper k * block B * (upper k)⁻¹ = M := hB
      rw [mul_inv_eq_iff_eq_mul] at hB'
      rw [← hA'] at hB'
      refine ⟨Multiplicative.ofAdd (A 0 1), ?_⟩
      show root (A 0 1) = M
      rw [← hA']
      exact (OMA.aux_forward A B hB').symm
    · rintro ⟨x, hx⟩
      have hx' : root (Multiplicative.toAdd x) = M := hx
      obtain ⟨A, h1, h2⟩ := OMA.aux_backward (Multiplicative.toAdd x)
      refine ⟨⟨A, ?_⟩, ⟨A, ?_⟩⟩
      · show block A = M
        rw [h1, hx']
      · show upper k * block A * (upper k)⁻¹ = M
        rw [mul_inv_eq_iff_eq_mul, h2, hx']
