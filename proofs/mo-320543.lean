import OMAStatements.S_mo_320543

open CategoryTheory Limits

universe u

lemma OMA.hconn : OMA.S_mo_320543.IsConnectedRing PUnit.{u+1} := by
  intro B C _ _ ⟨e⟩
  left
  refine ⟨fun x y => ?_⟩
  have : e.symm (x, 0) = e.symm (y, 0) := Subsingleton.elim _ _
  exact congrArg Prod.fst (e.symm.injective this)

lemma OMA.zeroMod {R : Type u} [Ring R] [Subsingleton R] (M : ModuleCat.{u} R) : IsZero M := by
  have := Module.subsingleton R M
  exact ModuleCat.isZero_of_subsingleton M

lemma OMA.hbasic : OMA.S_mo_320543.IsBasicModule (ModuleCat.of PUnit.{u+1} PUnit.{u+1}) := by
  refine ⟨0, fun _ => ModuleCat.of PUnit.{u+1} PUnit.{u+1}, fun i => absurd i.isLt (Nat.not_lt_zero _),
    fun i => absurd i.isLt (Nat.not_lt_zero _), ?_⟩
  exact ⟨(OMA.zeroMod _).iso (OMA.zeroMod _)⟩

lemma OMA.hsub : Subsingleton (TensorProduct (ULift.{u} ℚ) PUnit.{u+1} (MulOpposite PUnit.{u+1})) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : TensorProduct (ULift.{u} ℚ) PUnit.{u+1} (MulOpposite PUnit.{u+1}), z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      rw [show a = 0 from Subsingleton.elim _ _, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [key x, key y]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320543.main) := by
  intro h
  obtain ⟨W, hW, -⟩ := h (ULift ℚ) PUnit OMA.hconn OMA.hbasic
  have := OMA.hsub
  exact hW.1 (OMA.zeroMod W)
