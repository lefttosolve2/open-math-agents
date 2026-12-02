import OMAStatements.S_mo_327128
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace D8Flag
abbrev V := ℂ × ℂ

def ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ where
  toFun x := {
    toFun := fun y => x.1*y.2-x.2*y.1
    map_add' := by intros; dsimp; ring
    map_smul' := by intros; dsimp; ring }
  map_add' := by intros; apply LinearMap.ext; intro z; dsimp; ring
  map_smul' := by intros; apply LinearMap.ext; intro z; dsimp; ring

lemma ω_apply (x y : V) : ω x y=x.1*y.2-x.2*y.1 := rfl
lemma ω_skew (x y : V) : ω x y= -(ω y x) := by simp only [ω_apply]; ring
lemma ω_nondeg (x : V) (h : ∀ y, ω x y=0) : x=0 := by
  have h1 := h (0,1)
  have h2 := h (1,0)
  apply Prod.ext
  · simpa [ω_apply] using h1
  · simpa [ω_apply] using h2

lemma ω_right (v : V) : v=0 ↔ ∀ w, ω w v=0 := by
  constructor
  · rintro rfl; simp
  · intro h
    apply ω_nondeg
    intro w
    rw [ω_skew,h,neg_zero]

def L : Submodule ℂ V := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
@[simp] lemma mem_L (v : V) : v ∈ L ↔ v.2=0 := Iff.rfl
lemma dualL (v : V) : v ∈ L ↔ ∀ w ∈ L, ω w v=0 := by
  constructor
  · intro hv w hw
    simp only [mem_L] at hv hw
    simp [ω_apply,hv,hw]
  · intro h
    have he := h (1,0) (by simp)
    simpa [ω_apply] using he

def flag (i : ℤ) : Submodule ℂ V := if i<0 then ⊤ else if i=0 then L else ⊥
lemma flag_anti (i : ℤ) (hl : -1 ≤ i) (hr : i < 1) : flag (i+1) ≤ flag i := by
  interval_cases i <;> norm_num [flag]
lemma flag_dual (i : ℤ) (hl : -1 ≤ i) (hr : i ≤ 1) (v : V) :
    v ∈ flag (-i) ↔ ∀ w ∈ flag i, ω w v=0 := by
  interval_cases i
  · simpa [flag] using ω_right v
  · simpa [flag] using dualL v
  · simp [flag]
end D8Flag



namespace D8Flag
open OMA.S_mo_327128
lemma full : type_of% @OMA.S_mo_327128.main := by
  intro h
  let ρ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (V ≃ₗ[ℂ] V) := 1
  have hi := h V ω ρ 0 0 1 flag ω_skew ω_nondeg
    (by intro g x y; rfl)
    (by
      intro v l
      refine ⟨MvPolynomial.C (l v),?_⟩
      intro g
      simp [ρ])
    (by
      intro v l
      constructor <;> simpa [ρ] using (hasDerivAt_const (0 : ℂ) (l v)))
    (by norm_num [flag]) (by norm_num [flag])
    (by simpa using flag_anti)
    (by simpa using flag_dual)
    (by intros; simp)
    (by intros; simp)
    (-1) (by norm_num) (by norm_num)
  let D : Submodule ℂ V := flag (-1) ⊓ (flag 0).map (LinearEquiv.refl ℂ V).toLinearMap
  let Q : Submodule ℂ (flag (-1)) := (flag 0).comap (flag (-1)).subtype
  let z : D := ⟨(1,0),by simp [D,flag]⟩
  have hinj : Function.Injective (fun z : D => Q.mkQ (⟨z.1,z.property.1⟩ : flag (-1))) := by
    exact hi.1
  have hz : Q.mkQ (⟨z.1,z.property.1⟩ : flag (-1))=0 := by
    apply (Submodule.Quotient.mk_eq_zero Q).mpr
    change (0 : ℂ)=0
    rfl
  have he : z=0 := by
    apply hinj
    change Q.mkQ (⟨z.1,z.property.1⟩ : flag (-1))=Q.mkQ 0
    rw [hz,map_zero]
  have bad := congrArg (fun v : D => v.1.1) he
  norm_num [z] at bad
end D8Flag

theorem OMA.solution : type_of% @OMA.S_mo_327128.main := by
  exact D8Flag.full
