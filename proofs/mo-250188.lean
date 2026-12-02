import OMAStatements.S_mo_250188
import Mathlib

namespace OMA.W216A

open OMA.S_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]

theorem coc_one (φ : G →* MulAut A) (f : Cocycles φ) : f.val 1 = 1 := by
  have h := f.2.2 1 1
  simp at h
  exact h

def toSec (φ : G →* MulAut A) (f : Cocycles φ) : Sections φ :=
  ⟨{ toFun := fun g => ⟨f.val g, g⟩
     map_one' := by
       ext
       · simp [coc_one φ f]
       · rfl
     map_mul' := by
       intro x y
       ext
       · simp [SemidirectProduct.mul_left, f.2.2 x y]
       · rfl }, fun _ => rfl, f.2.1⟩

def toCoc (φ : G →* MulAut A) (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.val g).left, s.2.2, by
    intro g h
    show (s.val (g * h)).left = (s.val g).left * φ g (s.val h).left
    rw [map_mul, SemidirectProduct.mul_left, s.2.1 g]⟩

def eqv (φ : G →* MulAut A) : Cocycles φ ≃ Sections φ where
  toFun := toSec φ
  invFun := toCoc φ
  left_inv := by
    intro f
    rfl
  right_inv := by
    intro s
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    ext
    · rfl
    · exact (s.2.1 g).symm

@[simp] theorem eqv_left (φ : G →* MulAut A) (f : Cocycles φ) (g : G) :
    ((eqv φ f).val g).left = f.val g := rfl

@[simp] theorem eqv_right (φ : G →* MulAut A) (f : Cocycles φ) (g : G) :
    ((eqv φ f).val g).right = g := rfl

theorem rel_iff (φ : G →* MulAut A) (f h : Cocycles φ) :
    CocycleRelated φ f h ↔ SectionRelated φ (eqv φ f) (eqv φ h) := by
  unfold CocycleRelated SectionRelated
  apply exists_congr
  intro a
  apply forall_congr'
  intro g
  constructor
  · intro hh
    ext
    · simp [SemidirectProduct.mul_left, hh]
    · simp
  · intro hh
    have := congrArg SemidirectProduct.left hh
    simpa [SemidirectProduct.mul_left] using this

end OMA.W216A

open OMA.S_mo_250188 OMA.W216A in
theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  refine ⟨Quot.congr (eqv φ) (rel_iff φ), ?_, ?_⟩
  · rw [Quot.congr_mk]
    congr 1
  · intro f s hs
    rw [Quot.congr_mk]
    congr 1
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    ext
    · exact (hs g).symm
    · exact (s.2.1 g).symm
