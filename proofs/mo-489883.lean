import OMAStatements.S_mo_489883
import Mathlib

/-!
A map into the power `P` is determined by its components, so `a ↦ (a ≫ π i)ᵢ` is an additive
bijection with inverse `Pi.lift`; dually `a ↦ (ι i ≫ a)ᵢ` with inverse `Sigma.desc` for the
copower `S`. Since `Pi.lift (a ≫ π ·) = a` and `Sigma.desc (ι · ≫ b) = b`, the two composition
formulas are associativity of composition.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_489883.main := by
  intro C _ _ ι M _ _ P S
  refine ⟨
    { toFun := fun a i => a ≫ Pi.π (fun _ : ι => M) i
      invFun := fun f => Pi.lift f
      left_inv := fun a => Pi.hom_ext _ _ (fun i => Pi.lift_π _ i)
      right_inv := fun f => funext fun i => Pi.lift_π f i
      map_add' := fun a b => funext fun i => Preadditive.add_comp _ _ _ a b _ },
    { toFun := fun a i => Sigma.ι (fun _ : ι => M) i ≫ a
      invFun := fun f => Sigma.desc f
      left_inv := fun a => Sigma.hom_ext _ _ (fun i => Sigma.ι_desc _ i)
      right_inv := fun f => funext fun i => Sigma.ι_desc f i
      map_add' := fun a b => funext fun i => Preadditive.comp_add _ _ _ _ a b },
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro a b i
    have h : Pi.lift (fun j => a ≫ Pi.π (fun _ : ι => M) j) = a :=
      Pi.hom_ext _ _ (fun j => Pi.lift_π _ j)
    show (a ≫ b) ≫ Pi.π (fun _ : ι => M) i =
      Pi.lift (fun j => a ≫ Pi.π (fun _ : ι => M) j) ≫ b ≫ Pi.π (fun _ : ι => M) i
    rw [h, Category.assoc]
  · intro a b i
    have h : Sigma.desc (fun j => Sigma.ι (fun _ : ι => M) j ≫ b) = b :=
      Sigma.hom_ext _ _ (fun j => Sigma.ι_desc _ j)
    show Sigma.ι (fun _ : ι => M) i ≫ a ≫ b =
      (Sigma.ι (fun _ : ι => M) i ≫ a) ≫ Sigma.desc (fun j => Sigma.ι (fun _ : ι => M) j ≫ b)
    rw [h, Category.assoc]
