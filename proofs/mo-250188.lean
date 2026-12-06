import OMAStatements.S_mo_250188
import Mathlib

namespace OMA.S_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]

theorem cocycle_one (φ : G →* MulAut A) (f : Cocycles φ) : f.val 1 = 1 := by
  have h := f.property.2 1 1
  simp only [one_mul, map_one, MulAut.one_apply] at h
  have h' : f.val 1 * 1 = f.val 1 * f.val 1 := by simpa using h
  exact (mul_left_cancel h').symm

def toSec (φ : G →* MulAut A) (f : Cocycles φ) : Sections φ :=
  ⟨{ toFun := fun g => ⟨f.val g, g⟩
     map_one' := by
       apply SemidirectProduct.ext <;> simp [cocycle_one]
     map_mul' := by
       intro x y
       apply SemidirectProduct.ext <;> simp [SemidirectProduct.mul_left, f.property.2] },
    (by intro g; rfl), f.property.1⟩

def toCoc (φ : G →* MulAut A) (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.val g).left, s.property.2, by
    intro g h
    have hh := congrArg SemidirectProduct.left (map_mul s.val g h)
    simpa [SemidirectProduct.mul_left, s.property.1] using hh⟩

def cocSec (φ : G →* MulAut A) : Cocycles φ ≃ Sections φ where
  toFun := toSec φ
  invFun := toCoc φ
  left_inv := by intro f; apply Subtype.ext; rfl
  right_inv := by
    intro s
    apply Subtype.ext
    ext g
    · rfl
    · exact (s.property.1 g).symm

theorem rel_iff (φ : G →* MulAut A) (f h : Cocycles φ) :
    CocycleRelated φ f h ↔ SectionRelated φ (cocSec φ f) (cocSec φ h) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun g => ?_⟩
    change (⟨h.val g, g⟩ : A ⋊[φ] G) =
      SemidirectProduct.inl a * (⟨f.val g, g⟩ : A ⋊[φ] G) * (SemidirectProduct.inl a)⁻¹
    apply SemidirectProduct.ext
    · simpa [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc] using ha g
    · simp [SemidirectProduct.mul_right]
  · rintro ⟨a, ha⟩
    refine ⟨a, fun g => ?_⟩
    have hh := ha g
    change (⟨h.val g, g⟩ : A ⋊[φ] G) =
      SemidirectProduct.inl a * (⟨f.val g, g⟩ : A ⋊[φ] G) * (SemidirectProduct.inl a)⁻¹ at hh
    have hl := congrArg SemidirectProduct.left hh
    simpa [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc] using hl


end OMA.S_mo_250188

open OMA.S_mo_250188

theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  let e := Quot.congr (cocSec φ) (rel_iff φ)
  refine ⟨e, ?_, ?_⟩
  · change Quot.mk _ (cocSec φ (trivialCocycle φ)) = Quot.mk _ (standardSection φ)
    congr 1
  · intro f s hs
    change Quot.mk _ (cocSec φ f) = Quot.mk _ s
    congr 1
    apply Subtype.ext
    ext g
    · exact (hs g).symm
    · exact (s.property.1 g).symm
