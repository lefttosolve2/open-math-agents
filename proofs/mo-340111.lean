import OMAStatements.S_mo_340111
import Mathlib

namespace OMA.MO340111

open CategoryTheory OMA.S_mo_340111

def S0 : Sieve (true : Bool) where
  arrows Y _ := Y = false
  downward_closed {Y Z} f hf g := by
    have := leOfHom g
    rw [hf] at this
    exact le_bot_iff.mp this

lemma S0_dense : S0 ∈ GrothendieckTopology.dense (true : Bool) := by
  intro Y f
  exact ⟨false, homOfLE (Bool.false_le Y), rfl⟩

lemma notSheaf : ¬ Presieve.IsSheaf (GrothendieckTopology.dense) (yoneda.obj (false : Bool)) := by
  intro h
  have hS := h S0 S0_dense
  obtain ⟨t, -, -⟩ := hS (fun Y _ hf => homOfLE (le_of_eq hf))
    (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  exact absurd (leOfHom t) (by decide)

lemma notStack : ¬ (fibresOfOver (false : Bool)).IsStack (GrothendieckTopology.dense) := by
  intro h
  haveI := Pseudofunctor.IsStack.essSurj_of_sieve (fibresOfOver (false : Bool))
    (J := GrothendieckTopology.dense) S0 S0_dense
  let d : (fibresOfOver (false : Bool)).DescentData
      (fun (f : S0.arrows.category) => f.obj.hom) :=
    { obj := fun i => (⟨homOfLE (le_of_eq i.property)⟩ : Discrete (i.obj.left ⟶ false))
      hom := fun _ _ _ _ _ _ _ _ => ⟨⟨rfl⟩⟩
      pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      hom_self := fun _ _ _ _ _ => rfl
      hom_comp := fun _ _ _ _ _ _ _ _ _ _ _ => rfl }
  let o := ((fibresOfOver (false : Bool)).toDescentData
    (fun (f : S0.arrows.category) => f.obj.hom)).objPreimage d
  exact absurd (leOfHom o.as) (by decide)

end OMA.MO340111

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340111.main) := by
  rintro (h | h)
  · exact OMA.MO340111.notSheaf (h Bool _ false)
  · exact OMA.MO340111.notStack (h Bool _ false)
