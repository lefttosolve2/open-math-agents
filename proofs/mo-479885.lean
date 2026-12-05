import OMAStatements.S_mo_479885
import Mathlib

open OMA.S_mo_479885

namespace OMA.Aux479885

/-- Left multiplication on the true sheet of G x Bool, identity on the false sheet. -/
def sheetPerm (G : Type*) [Group G] : G →* Equiv.Perm (G × Bool) where
  toFun g :=
    { toFun := fun p => if p.2 then (g * p.1, true) else p
      invFun := fun p => if p.2 then (g⁻¹ * p.1, true) else p
      left_inv := by
        rintro ⟨h, b⟩; cases b <;> simp
      right_inv := by
        rintro ⟨h, b⟩; cases b <;> simp }
  map_one' := by
    ext ⟨h, b⟩ <;> cases b <;> simp
  map_mul' g g' := by
    ext ⟨h, b⟩ <;> cases b <;> simp [mul_assoc]

/-- Swap of the two sheets. -/
def swapPerm (G : Type*) : Equiv.Perm (G × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := by rintro ⟨h, b⟩; simp
  right_inv := by rintro ⟨h, b⟩; simp

theorem forward {X : Type*} (R : Finset (FreeGroup X))
    (hcomm : ∀ a b : PresentedGroup (extendedRelators R), a * b = b * a) :
    Subsingleton (PresentedGroup (R : Set (FreeGroup X))) := by
  let f : X ⊕ Unit → Equiv.Perm (PresentedGroup (R : Set (FreeGroup X)) × Bool) :=
    Sum.elim (fun x => sheetPerm _ (PresentedGroup.of x)) (fun _ => swapPerm _)
  have hcomp : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) =
      (sheetPerm _).comp (PresentedGroup.mk (R : Set (FreeGroup X))) :=
    FreeGroup.ext_hom _ _ fun _ => rfl
  have hrel : ∀ r ∈ extendedRelators R, FreeGroup.lift f r = 1 := by
    intro r hr
    simp only [extendedRelators, Set.image_empty, Set.union_empty] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    have h1 := DFunLike.congr_fun hcomp s
    simp only [MonoidHom.comp_apply] at h1
    rw [h1, PresentedGroup.one_of_mem hs, map_one]
  have key : ∀ x : X, (PresentedGroup.of x : PresentedGroup (R : Set (FreeGroup X))) = 1 := by
    intro x
    have h := hcomm (PresentedGroup.of (Sum.inl x)) (PresentedGroup.of (Sum.inr ()))
    have h2 := congrArg (PresentedGroup.toGroup hrel) h
    simp only [map_mul, PresentedGroup.toGroup.of, f, Sum.elim_inl, Sum.elim_inr] at h2
    have h3 := DFunLike.congr_fun h2 (1, false)
    simpa [sheetPerm, swapPerm] using h3
  have triv : ∀ g : PresentedGroup (R : Set (FreeGroup X)), g = 1 := fun g => by
    have h4 := PresentedGroup.generated_by (R : Set (FreeGroup X)) ⊥
      (fun j => by simpa using key j) g
    simpa using h4
  exact ⟨fun a b => by rw [triv a, triv b]⟩

theorem backward {X : Type*} (R : Finset (FreeGroup X))
    (hsub : Subsingleton (PresentedGroup (R : Set (FreeGroup X)))) :
    ∀ a b : PresentedGroup (extendedRelators R), a * b = b * a := by
  let j : PresentedGroup (R : Set (FreeGroup X)) →* PresentedGroup (extendedRelators R) :=
    PresentedGroup.map (FreeGroup.map Sum.inl) (fun r hr => Or.inl ⟨r, hr, rfl⟩)
  have hj : ∀ x : X,
      (PresentedGroup.of (Sum.inl x) : PresentedGroup (extendedRelators R)) = 1 := by
    intro x
    have h1 : j (PresentedGroup.of x) = PresentedGroup.of (Sum.inl x) := rfl
    rw [← h1, Subsingleton.elim (PresentedGroup.of x) 1, map_one]
  have hz : ∀ a : PresentedGroup (extendedRelators R),
      a ∈ Subgroup.zpowers (PresentedGroup.of (Sum.inr ()) : PresentedGroup (extendedRelators R)) := by
    intro a
    apply PresentedGroup.generated_by
    rintro (x | u)
    · rw [hj x]; exact one_mem _
    · exact Subgroup.mem_zpowers _
  intro a b
  obtain ⟨m, rfl⟩ := hz a
  obtain ⟨n, rfl⟩ := hz b
  exact zpow_mul_comm _ m n

end OMA.Aux479885

theorem OMA.solution : type_of% @OMA.S_mo_479885.main := by
  intro X _ R
  exact ⟨OMA.Aux479885.forward R, OMA.Aux479885.backward R⟩
