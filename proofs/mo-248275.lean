import OMAStatements.S_mo_248275
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix OMA.S_mo_248275

namespace OMA.X_mo_248275

private def lower (K : Type) [Field K] :=
  Matrix.blockTriangularSubalgebra K K (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ)

private abbrev A (K : Type) [Field K] := ↥(lower K)

private theorem zero_upper {K : Type} [Field K] (x : A K) : x.val 0 1 = 0 :=
  x.property (by decide)

private def diag_zero {K : Type} [Field K] (i : Fin 2) : Submodule K (A K) where
  carrier := {x | x.val i i = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.val i i+y.val i i = 0
    rw [hx,hy,add_zero]
  smul_mem' := by
    intro c x hx
    change c*x.val i i = 0
    rw [hx,mul_zero]

private theorem mul00 {K : Type} [Field K] (x y : A K) :
    (x*y).val 0 0 = x.val 0 0*y.val 0 0 := by
  change (x.val*y.val) 0 0 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two,zero_upper x]

private theorem mul11 {K : Type} [Field K] (x y : A K) :
    (x*y).val 1 1 = x.val 1 1*y.val 1 1 := by
  change (x.val*y.val) 1 1 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two,zero_upper y]

private theorem mul10 {K : Type} [Field K] (x y : A K) :
    (x*y).val 1 0 = x.val 1 0*y.val 0 0+x.val 1 1*y.val 1 0 := by
  change (x.val*y.val) 1 0 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two]

end OMA.X_mo_248275

open OMA.X_mo_248275

theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  let I : Submodule K (A K) := diag_zero 1
  let J : Submodule K (A K) := diag_zero 0
  let e : A K := ⟨Matrix.single 0 0 1,Matrix.blockTriangular_single (by decide) _⟩
  let f : A K := ⟨Matrix.single 1 1 1,Matrix.blockTriangular_single (by decide) _⟩
  let z : A K := ⟨Matrix.single 1 0 1,Matrix.blockTriangular_single (by decide) _⟩
  have he : e ∈ I := by change e.val 1 1 = 0; simp [e,Matrix.single_apply]
  have hf : f ∈ J := by change f.val 0 0 = 0; simp [f,Matrix.single_apply]
  have hze : z ∈ I ⊓ J := by
    change z.val 1 1 = 0 ∧ z.val 0 0 = 0
    simp [z,Matrix.single_apply]
  have hzn : z ≠ 0 := by
    intro h
    have hh := congrArg (fun a : A K => a.val 1 0) h
    simpa [z,Matrix.single_apply] using hh
  have hI : IsTwoSided I := by
    intro a x hx
    change x.val 1 1 = 0 at hx
    change (a*x).val 1 1 = 0 ∧ (x*a).val 1 1 = 0
    simp [mul11,hx]
  have hJ : IsTwoSided J := by
    intro a x hx
    change x.val 0 0 = 0 at hx
    change (a*x).val 0 0 = 0 ∧ (x*a).val 0 0 = 0
    simp [mul00,hx]
  have hxe (x : A K) (hx : x ∈ I) : x*e = x := by
    change x.val 1 1 = 0 at hx
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul00,mul10,mul11,zero_upper,e,Matrix.single_apply,hx]
  have hfx (x : A K) (hx : x ∈ J) : f*x = x := by
    change x.val 0 0 = 0 at hx
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul00,mul10,mul11,zero_upper,f,Matrix.single_apply,hx]
  have hIJ : I*J = ⊥ := by
    refine le_antisymm (Submodule.mul_le.mpr ?_) bot_le
    intro x hx y hy
    change x.val 1 1 = 0 at hx
    change y.val 0 0 = 0 at hy
    rw [Submodule.mem_bot]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul00,mul10,mul11,zero_upper,hx,hy]
  refine ⟨A K,inferInstance,inferInstance,I,J,hI,hJ,?_,?_,hIJ,?_,?_,?_⟩
  · apply le_antisymm (Submodule.mul_le.mpr fun x hx y _ => (hI y x hx).2)
    intro x hx
    rw [← hxe x hx]
    exact Submodule.mul_mem_mul hx he
  · apply le_antisymm (Submodule.mul_le.mpr fun x hx y _ => (hJ y x hx).2)
    intro x hx
    rw [← hfx x hx]
    exact Submodule.mul_mem_mul hf hx
  · refine le_antisymm (Submodule.mul_le.mpr ?_) ?_
    · intro x hx y hy
      exact (Submodule.mem_inf (p := I) (q := J)).mpr ⟨(hI x y hy).1,(hJ y x hx).2⟩
    · intro x hx
      rcases (show x ∈ I ∧ x ∈ J from hx) with ⟨hi,hj⟩
      rw [← hfx x hj]
      exact Submodule.mul_mem_mul hf hi
  · intro he
    rw [he] at hze
    rw [Submodule.mem_bot] at hze
    exact hzn hze
  · refine le_antisymm (Submodule.mul_le.mpr ?_) bot_le
    intro x hx y hy
    rw [← hIJ]
    exact Submodule.mul_mem_mul (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hy).2
