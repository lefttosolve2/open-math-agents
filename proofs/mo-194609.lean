import OMAStatements.S_mo_194609
import Mathlib

open CategoryTheory

namespace OMA.Aux_mo_194609

universe u

def Two : Type (u + 1) := ULift.{u + 1} (Fin 2)

instance catTwo : Category.{u} Two.{u} where
  Hom a b := ULift.{u} (PLift (a.down ≤ b.down))
  id a := ⟨⟨le_refl _⟩⟩
  comp f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩

abbrev Mon : Type u := ULift.{u} (Fin 2)

def Base : Type (u + 1) := ULift.{u + 1, 0} PUnit.{1}

instance catBase : Category.{u} Base.{u} where
  Hom _ _ := Mon.{u}
  id _ := (1 : Mon.{u})
  comp f g := f * g
  id_comp _ := one_mul _
  comp_id _ := mul_one _
  assoc _ _ _ := mul_assoc _ _ _

def Vf : Two.{u} ⥤ Base.{u} where
  obj _ := ⟨PUnit.unit⟩
  map _ := (1 : Mon.{u})
  map_id _ := rfl
  map_comp _ _ := by
    show (1 : Mon.{u}) = 1 * 1
    simp

instance : (Vf.{u}).Faithful where
  map_injective := fun {a b} f g _ => by
    rcases f with ⟨⟨hf⟩⟩
    rcases g with ⟨⟨hg⟩⟩
    rfl

end OMA.Aux_mo_194609

open OMA.Aux_mo_194609 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194609.main) := by
  intro h
  have hfd := h Two.{_} Base.{_} Vf (fun b : Two.{_} => b.down = 1) (by
    intro b
    refine ⟨⟨1⟩, ⟨⟨?_⟩⟩, ⟨rfl, fun a' ha' f => ?_⟩, ?_⟩
    · show b.down ≤ 1
      omega
    · refine ⟨⟨⟨?_⟩⟩, ?_, ?_⟩
      · show 1 ≤ a'.down
        have : a'.down = 1 := ha'
        omega
      · rfl
      · intro y _
        rfl
    · exact ⟨rfl, rfl⟩)
  obtain ⟨ι, a, f, hP, hfin⟩ := hfd ⟨0⟩
  have hempty : IsEmpty ι := by
    refine ⟨fun i => ?_⟩
    have h1 : (a i).down = 1 := hP i
    have h2 := (f i).down.down
    have h3 : (a i).down ≤ (0 : Fin 2) := h2
    rw [h1] at h3
    have : (1 : Fin 2) ≤ 0 := h3
    omega
  obtain ⟨hh, hhe⟩ := hfin ⟨0⟩ (ULift.up 0) (fun i => (hempty.false i).elim)
  have : (1 : Mon.{_}) = ULift.up 0 := hhe
  have := congrArg ULift.down this
  simp at this
