import OMAStatements.S_mo_250325
import Mathlib

/-!
In the codiscrete category on `Bool` every hom-set is a singleton, so every object is a product of any
two objects, and we may choose the product of any two objects to be `true`. A monoidal structure on the
discrete category has a left unitor `I ⊗ X ≅ X`, and isomorphisms in a discrete category are equalities;
with `X = false` this gives `true = false`. (The homs are lifted with `ULiftHom` to the right universe.)
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250325.main) := by
  intro h
  let D : Type := ULiftHom (Codiscrete Bool)
  let cat : Category D := ULiftHom.category
  have h' := @h D cat
  have hs : ∀ (X Y : D) (f g : X ⟶ Y), f = g := fun _ _ f g => ULift.ext f g (Subsingleton.elim _ _)
  have hd : ∀ X Y : D, X ⟶ Y := fun _ _ => ULift.up default
  let T : D := ULiftHom.objUp (⟨true⟩ : Codiscrete Bool)
  let F : D := ULiftHom.objUp (⟨false⟩ : Codiscrete Bool)
  have hfp : HasFiniteProducts D := ⟨fun _ => ⟨fun _ => HasLimit.mk
    { cone := { pt := T, π := { app := fun _ => hd _ _, naturality := fun _ _ _ => hs _ _ _ _ } }
      isLimit := { lift := fun _ => hd _ _, fac := fun _ _ => hs _ _ _ _,
                   uniq := fun _ _ _ => hs _ _ _ _ } }⟩⟩
  have hlim : ∀ X Y : D, Nonempty (IsLimit (BinaryFan.mk (hd T X) (hd T Y))) :=
    fun _ _ => ⟨BinaryFan.isLimitMk (fun _ => hd _ _) (fun _ => hs _ _ _ _)
      (fun _ => hs _ _ _ _) (fun _ _ _ _ => hs _ _ _ _)⟩
  obtain ⟨M, -, hM⟩ := @h' hfp (fun _ _ => T) (fun _ _ => hd _ _) (fun _ _ => hd _ _) hlim
  have e := Discrete.eq_of_hom (@MonoidalCategoryStruct.leftUnitor _ _ M.toMonoidalCategoryStruct
    (Discrete.mk F)).hom
  have h2 := hM (@MonoidalCategoryStruct.tensorUnit _ _ M.toMonoidalCategoryStruct).as F
  have e2 : T = F := (congrArg Discrete.as h2).symm.trans e
  have e3 : true = false := congrArg (fun x : D => (ULiftHom.objDown x).as) e2
  exact Bool.noConfusion e3
