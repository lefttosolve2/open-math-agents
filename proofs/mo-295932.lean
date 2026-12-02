import OMAStatements.S_mo_295932
import Mathlib
open scoped TensorProduct
namespace OMA.S_mo_295932
abbrev M := Matrix (Fin 2) (Fin 2) ℚ
def e00 : M := !![1,0;0,0]
def e01 : M := !![0,1;0,0]
def e10 : M := !![0,0;1,0]
def uu : Fin 2 → M := ![e00, e10]
def vv : Fin 2 → M := ![e00, e01]

lemma sumx (x : M) : ∑ i, uu i * x * vv i = algebraMap ℚ M (x 0 0) := by
  obtain ⟨p,q,r,s,rfl⟩ : ∃ p q r s, x = !![p,q;r,s] := ⟨_,_,_,_,Matrix.eta_fin_two x⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [uu, vv, e00, e01, e10, Fin.sum_univ_two, Matrix.mul_fin_two, Matrix.algebraMap_eq_diagonal, Matrix.diagonal]

lemma tx (x : M) : t ℚ M 2 uu vv x = x 0 0 * (Module.finrank ℚ (Subalgebra.center ℚ M) : ℚ) := by
  have hc : ∑ i, uu i * x * vv i ∈ Subalgebra.center ℚ M := by
    rw [sumx]; exact Subalgebra.algebraMap_mem _ _
  have e : (⟨∑ i, uu i * x * vv i, hc⟩ : Subalgebra.center ℚ M) = algebraMap ℚ (Subalgebra.center ℚ M) (x 0 0) :=
    Subtype.ext (by simpa using sumx x)
  simp only [t, dif_pos hc]
  rw [e, Algebra.trace_algebraMap, nsmul_eq_mul, mul_comm]

lemma sep (a : M) : ∑ i, (a * uu i) ⊗ₜ[ℚ] vv i = ∑ i, uu i ⊗ₜ[ℚ] (vv i * a) := by
  obtain ⟨p,q,r,s,rfl⟩ : ∃ p q r s, a = !![p,q;r,s] := ⟨_,_,_,_,Matrix.eta_fin_two a⟩
  have h1 : !![p,q;r,s] * e00 = p • e00 + r • e10 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e10, Matrix.mul_fin_two]
  have h2 : !![p,q;r,s] * e10 = q • e00 + s • e10 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e10, Matrix.mul_fin_two]
  have h3 : e00 * !![p,q;r,s] = p • e00 + q • e01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, Matrix.mul_fin_two]
  have h4 : e01 * !![p,q;r,s] = r • e00 + s • e01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, Matrix.mul_fin_two]
  simp only [uu, vv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, h3, h4,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

lemma one_eq : ∑ i, uu i * vv i = (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [uu, vv, e00, e01, e10, Fin.sum_univ_two, Matrix.mul_fin_two]

end OMA.S_mo_295932
open OMA.S_mo_295932 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295932.main) := by
  intro h
  have := (h ℚ M 2 uu vv sep one_eq).1 e01 e10
  rw [tx, tx] at this
  have hp : (0:ℚ) < Module.finrank ℚ (Subalgebra.center ℚ M) := by
    exact_mod_cast Module.finrank_pos
  have e1 : (e01 * e10) 0 0 = 1 := by
    simp [e01, e10, Matrix.mul_fin_two]
  have e2 : (e10 * e01) 0 0 = 0 := by
    simp [e01, e10, Matrix.mul_fin_two]
  rw [e1, e2] at this
  linarith
