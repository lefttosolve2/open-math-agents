import OMAStatements.S_mo_331142
import Mathlib

/-!
# Proof of OMA.S_mo_331142.main

Constructs the group homomorphisms `i : SL(2, k) →* SL(3, k)` (via `block`) and
`u : Multiplicative k →* SL(3, k)` (via `root`), proves both are injective, and
shows by direct matrix coordinate equations on `upper k * block B = block A * upper k`
that the intersection of `i(SL(2, k))` and its conjugate by `upper k` equals `u(Multiplicative k)`.
-/

open Matrix OMA.S_mo_331142
open scoped MatrixGroups

private def iHom (k : Type*) [Field k] : SL(2, k) →* SL(3, k) where
  toFun := block
  map_one' := by
    apply Subtype.ext
    ext r c
    fin_cases r <;> fin_cases c <;> simp [block]
  map_mul' A B := by
    have hm : (block (A * B) : Matrix (Fin 3) (Fin 3) k) =
        (block A : Matrix (Fin 3) (Fin 3) k) * (block B : Matrix (Fin 3) (Fin 3) k) := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [block, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    exact Subtype.ext (hm.trans (Matrix.SpecialLinearGroup.coe_mul (block A) (block B)).symm)

private def uHom (k : Type*) [Field k] : Multiplicative k →* SL(3, k) where
  toFun x := root (Multiplicative.toAdd x)
  map_one' := by
    apply Subtype.ext
    ext r c
    fin_cases r <;> fin_cases c <;> simp [root]
  map_mul' x y := by
    have hm : (root (Multiplicative.toAdd (x * y)) : Matrix (Fin 3) (Fin 3) k) =
        (root (Multiplicative.toAdd x) : Matrix (Fin 3) (Fin 3) k) *
          (root (Multiplicative.toAdd y) : Matrix (Fin 3) (Fin 3) k) := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [root, Matrix.mul_apply, Fin.sum_univ_three, add_comm]
    exact Subtype.ext
      (hm.trans (Matrix.SpecialLinearGroup.coe_mul (root (Multiplicative.toAdd x))
        (root (Multiplicative.toAdd y))).symm)

theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  refine ⟨iHom k, uHom k, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro A B h
    apply Subtype.ext
    ext r c
    have hm : (block A : Matrix (Fin 3) (Fin 3) k) = block B :=
      congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k)) h
    fin_cases r <;> fin_cases c
    · simpa [block] using congrFun (congrFun hm 0) 0
    · simpa [block] using congrFun (congrFun hm 0) 2
    · simpa [block] using congrFun (congrFun hm 2) 0
    · simpa [block] using congrFun (congrFun hm 2) 2
  · intro x y h
    have h02 : (root (Multiplicative.toAdd x) : Matrix (Fin 3) (Fin 3) k) 0 2 =
        (root (Multiplicative.toAdd y) : Matrix (Fin 3) (Fin 3) k) 0 2 :=
      congrArg (fun M : SL(3, k) => (M : Matrix (Fin 3) (Fin 3) k) 0 2) h
    simp only [root, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two] at h02
    exact Multiplicative.toAdd.injective h02
  · intro M
    constructor
    · rintro ⟨⟨A, rfl⟩, ⟨B, hB⟩⟩
      change upper k * block B * (upper k)⁻¹ = block A at hB
      rw [mul_inv_eq_iff_eq_mul] at hB
      have hm : (upper k : Matrix (Fin 3) (Fin 3) k) * block B =
          (block A : Matrix (Fin 3) (Fin 3) k) * upper k := by
        simpa [Matrix.SpecialLinearGroup.coe_mul] using
          congrArg (fun X : SL(3, k) => (X : Matrix (Fin 3) (Fin 3) k)) hB
      have h01 : (1 : k) = A 0 0 := by
        simpa [upper, block, Matrix.mul_apply, Fin.sum_univ_three] using
          congrFun (congrFun hm 0) 1
      have h10 : B 1 0 = 0 := by
        simpa [upper, block, Matrix.mul_apply, Fin.sum_univ_three] using
          congrFun (congrFun hm 1) 0
      have h20 : B 1 0 = A 1 0 := by
        simpa [upper, block, Matrix.mul_apply, Fin.sum_univ_three] using
          congrFun (congrFun hm 2) 0
      have h12 : B 1 1 = 1 := by
        simpa [upper, block, Matrix.mul_apply, Fin.sum_univ_three] using
          congrFun (congrFun hm 1) 2
      have h22 : B 1 1 = A 1 1 := by
        simpa [upper, block, Matrix.mul_apply, Fin.sum_univ_three] using
          congrFun (congrFun hm 2) 2
      have hA00 : A 0 0 = 1 := h01.symm
      have hA10 : A 1 0 = 0 := h20.symm.trans h10
      have hA11 : A 1 1 = 1 := h22.symm.trans h12
      refine ⟨Multiplicative.ofAdd (A 0 1), ?_⟩
      change root (A 0 1) = block A
      apply Subtype.ext
      ext r c
      fin_cases r <;> fin_cases c <;> simp [root, block, hA00, hA10, hA11]
    · rintro ⟨x, rfl⟩
      let A : SL(2, k) := ⟨!![1, Multiplicative.toAdd x; 0, 1], by simp [Matrix.det_fin_two]⟩
      refine ⟨⟨A, ?_⟩, ⟨A, ?_⟩⟩
      · change block A = root (Multiplicative.toAdd x)
        apply Subtype.ext
        ext r c
        fin_cases r <;> fin_cases c <;> simp [block, A, root]
      · change upper k * block A * (upper k)⁻¹ = root (Multiplicative.toAdd x)
        rw [mul_inv_eq_iff_eq_mul]
        have hm : (upper k : Matrix (Fin 3) (Fin 3) k) * (block A : Matrix (Fin 3) (Fin 3) k) =
            (root (Multiplicative.toAdd x) : Matrix (Fin 3) (Fin 3) k) *
              (upper k : Matrix (Fin 3) (Fin 3) k) := by
          ext r c
          fin_cases r <;> fin_cases c <;>
            simp [upper, block, A, root, Matrix.mul_apply, Fin.sum_univ_three]
        exact Subtype.ext
          ((Matrix.SpecialLinearGroup.coe_mul (upper k) (block A)).trans
            (hm.trans
              (Matrix.SpecialLinearGroup.coe_mul (root (Multiplicative.toAdd x)) (upper k)).symm))
