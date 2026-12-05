import OMAStatements.S_mo_331142

open OMA.S_mo_331142

namespace OMA.P_mo_331142

open Matrix
open scoped MatrixGroups

variable {k : Type} [Field k]

lemma block_val (A : SL(2, k)) :
    (block A).val = !![A.val 0 0, 0, A.val 0 1; 0, 1, 0; A.val 1 0, 0, A.val 1 1] := rfl

lemma upper_val : (upper k).val = !![1, 1, 0; 0, 1, 1; 0, 0, 1] := rfl

lemma root_val (x : k) : (root x).val = !![1, 0, x; 0, 1, 0; 0, 0, 1] := rfl

lemma block_mul (A B : SL(2, k)) : block (A * B) = block A * block B := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp [block_val, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]; try ring)

lemma block_one : block (1 : SL(2, k)) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block_val]

lemma root_add (x y : k) : root (x + y) = root x * root y := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp [root_val, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

lemma root_zero : root (0 : k) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [root_val]

def iHom : SL(2, k) →* SL(3, k) where
  toFun := block
  map_one' := block_one
  map_mul' := block_mul

def uHom : Multiplicative k →* SL(3, k) where
  toFun x := root (Multiplicative.toAdd x)
  map_one' := root_zero
  map_mul' _ _ := root_add _ _

lemma block_inj : Function.Injective (block : SL(2, k) → SL(3, k)) := by
  intro A B h
  have h2 : (block A).val = (block B).val := congrArg Subtype.val h
  simp only [block_val] at h2
  have e00 : A.val 0 0 = B.val 0 0 := by simpa using Matrix.ext_iff.mpr h2 0 0
  have e01 : A.val 0 1 = B.val 0 1 := by simpa using Matrix.ext_iff.mpr h2 0 2
  have e10 : A.val 1 0 = B.val 1 0 := by simpa using Matrix.ext_iff.mpr h2 2 0
  have e11 : A.val 1 1 = B.val 1 1 := by simpa using Matrix.ext_iff.mpr h2 2 2
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact e00 | exact e01 | exact e10 | exact e11

lemma root_inj : Function.Injective (root : k → SL(3, k)) := by
  intro x y h
  have h2 : (root x).val = (root y).val := congrArg Subtype.val h
  simp only [root_val] at h2
  simpa using Matrix.ext_iff.mpr h2 0 2

lemma key (A B : SL(2, k)) (h : upper k * block B * (upper k)⁻¹ = block A) :
    block A = root (A.val 0 1) := by
  have h1 : upper k * block B = block A * upper k := mul_inv_eq_iff_eq_mul.mp h
  have h2 : ((upper k * block B : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      ((block A * upper k : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) := by rw [h1]
  simp only [Matrix.SpecialLinearGroup.coe_mul, block_val, upper_val] at h2
  have e01 : (1 : k) = A.val 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using Matrix.ext_iff.mpr h2 0 1
  have e10 : B.val 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using Matrix.ext_iff.mpr h2 1 0
  have e12 : B.val 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using Matrix.ext_iff.mpr h2 1 2
  have e20 : B.val 1 0 = A.val 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using Matrix.ext_iff.mpr h2 2 0
  have e22 : B.val 1 1 = A.val 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using Matrix.ext_iff.mpr h2 2 2
  have a00 : A.val 0 0 = 1 := e01.symm
  have a10 : A.val 1 0 = 0 := by rw [← e20, e10]
  have a11 : A.val 1 1 = 1 := by rw [← e22, e12]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block_val, root_val, a00, a10, a11]

def T (y : k) : SL(2, k) := ⟨!![1, y; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma T_val (y : k) : (T y).val = !![1, y; 0, 1] := rfl

lemma block_T (y : k) : block (T y) = root y := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block_val, root_val, T_val]

lemma conj_T (y : k) : upper k * block (T y) * (upper k)⁻¹ = root y := by
  rw [block_T, mul_inv_eq_iff_eq_mul]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp [root_val, upper_val, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

end OMA.P_mo_331142

open OMA.P_mo_331142

theorem OMA.solution : type_of% @OMA.S_mo_331142.main := by
  intro k _ _
  refine ⟨iHom, uHom, fun A => rfl, fun x => rfl, ?_, ?_, ?_⟩
  · intro A B h
    exact block_inj h
  · intro x y h
    have h' : root (Multiplicative.toAdd x) = root (Multiplicative.toAdd y) := h
    exact Multiplicative.toAdd.injective (root_inj h')
  · intro M
    constructor
    · rintro ⟨⟨A, rfl⟩, ⟨B, hB⟩⟩
      exact ⟨Multiplicative.ofAdd (A.val 0 1), (key A B hB).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨T (Multiplicative.toAdd x), block_T _⟩,
        ⟨T (Multiplicative.toAdd x), conj_T _⟩⟩
