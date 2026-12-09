import OMAStatements.S_mo_333955

open OMA.S_mo_333955
open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_333955.main := by
  intro n hn C _ J
  refine ⟨fun e => ?_⟩
  have : Fact (1 < n) := ⟨hn⟩
  have : e.functor.PreservesZeroMorphisms := inferInstance
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let P : Cᵒᵖ ⥤ AddCommGrpCat.{0} := (Functor.const _).obj (AddCommGrpCat.of ℤ)
  let N0 : Sheaf J AddCommGrpCat.{0} := (presheafToSheaf J AddCommGrpCat.{0}).obj P
  have hN : n • 𝟙 N0 = 0 := by
    apply e.functor.map_injective
    rw [Functor.map_nsmul, Functor.map_zero, CategoryTheory.Functor.map_id]
    ext x
    simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply]
    rw [← Nat.cast_smul_eq_nsmul (ZMod n)]
    simp
  have hnsm : ∀ (k : ℕ) (U : Cᵒᵖ) (x : N0.1.obj U),
      (k • 𝟙 N0 : N0 ⟶ N0).1.app U x = k • x := by
    intro k U x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [succ_nsmul, Sheaf.Hom.add_app]
      simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply, succ_nsmul]
      rw [ih]
      rfl
  have hbot : ∀ c : C, (⊥ : Sieve c) ∈ J c := by
    intro c
    let one : ToType (P.obj (op c)) := (1 : ℤ)
    have h1 : ((toSheafify J P).app (op c)) (n • one) = ((toSheafify J P).app (op c)) 0 := by
      rw [map_nsmul, map_zero]
      have := hnsm n (op c) (((toSheafify J P).app (op c)) one)
      rw [hN] at this
      exact this.symm
    have h2 := Presheaf.equalizerSieve_mem J (toSheafify J P) _ _ h1
    have h3 : Presheaf.equalizerSieve (F := P) (X := op c) (n • one) 0 = ⊥ := by
      ext Y f
      simp only [Presheaf.equalizerSieve_apply, Sieve.bot_apply, iff_false]
      intro h
      have : n • (1 : ℤ) = 0 := h
      simp at this
      omega
    rwa [h3] at h2
  let M : ModuleCat.{0} (ZMod n) := ModuleCat.of (ZMod n) (ZMod n)
  let N' := e.inverse.obj M
  have hT : IsTerminal N' :=
    IsTerminal.isTerminalOfObj (sheafToPresheaf J AddCommGrpCat.{0}) N'
      (Functor.isTerminal fun X => Sheaf.isTerminalOfBotCover N' X.unop (hbot _))
  have hT2 : IsTerminal (e.functor.obj N') := hT.isTerminalObj e.functor N'
  have hTM : IsTerminal M := IsTerminal.ofIso hT2 (e.counitIso.app M)
  have h4 : (𝟙 M : M ⟶ M) = 0 := hTM.hom_ext _ _
  have h5 := congrArg (fun f : M ⟶ M => f.hom (1 : ZMod n)) h4
  simp at h5
