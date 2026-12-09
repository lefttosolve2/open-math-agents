import OMAStatements.S_mo_243039

namespace OMA.S_mo_243039

private lemma pShHom_ext {C : SmallCat} {F G : Presheaf C} {α β : PShHom F G}
    (h : ∀ (A : C.Obj) (x : F.obj A), α.app A x = β.app A x) : α = β := by
  cases α with
  | mk appA natA =>
    cases β with
    | mk appB natB =>
      have happ : appA = appB := funext fun A => funext fun x => h A x
      cases happ
      rfl

private lemma sieve_ext {C : SmallCat} {A : C.Obj} {S₁ S₂ : Sieve C A}
    (h : ∀ {B : C.Obj} (f : C.Hom B A), S₁.mem f ↔ S₂.mem f) : S₁ = S₂ := by
  cases S₁ with
  | mk m₁ d₁ =>
    cases S₂ with
    | mk m₂ d₂ =>
      have hm : @m₁ = @m₂ := funext fun B => funext fun f => propext (h f)
      cases hm
      rfl

/-! ### Part 1 & 2: Grothendieck topology as a self-sheaf iff trivial (and then terminal) -/

private lemma grothendieck_sheaf_iff_trivial (C : SmallCat) (J : GrothendieckTopology C) :
    IsSheaf J.toCoverage J.toCoverage.psh ↔ IsTrivialTopology J := by
  constructor
  · intro hsh A S hS
    let t : J.toCoverage.psh.obj A := ⟨S, hS⟩
    let topA : J.toCoverage.psh.obj A := ⟨Sieve.top C A, J.top_mem A⟩
    let x : (i : (J.toCoverage.fam A t).Idx) →
        J.toCoverage.psh.obj ((J.toCoverage.fam A t).dom i) :=
      fun i => ⟨Sieve.top C i.1, J.top_mem i.1⟩
    have hmatch : IsMatchingFamily J.toCoverage.psh (J.toCoverage.fam A t) x := by
      intro i j D u v _
      apply Subtype.ext
      exact sieve_ext fun {_} _ => Iff.rfl
    have huniq := (hsh A t x hmatch).2
    have ht_eq : ∀ i : (J.toCoverage.fam A t).Idx,
        J.toCoverage.psh.map ((J.toCoverage.fam A t).mor i) t = x i := by
      intro i
      apply Subtype.ext
      exact sieve_ext fun {D} k => ⟨fun _ => trivial, fun _ => S.downward_closed k i.2.2⟩
    have htop_eq : ∀ i : (J.toCoverage.fam A t).Idx,
        J.toCoverage.psh.map ((J.toCoverage.fam A t).mor i) topA = x i := by
      intro i
      apply Subtype.ext
      exact sieve_ext fun {_} _ => Iff.rfl
    exact congrArg Subtype.val (huniq t topA ht_eq htop_eq)
  · intro htriv A t x _
    refine ⟨⟨⟨Sieve.top C A, J.top_mem A⟩, fun i => ?_⟩, fun s₁ s₂ _ _ => ?_⟩
    · apply Subtype.ext
      have h1 : (J.toCoverage.psh.map ((J.toCoverage.fam A t).mor i)
          ⟨Sieve.top C A, J.top_mem A⟩).1 = Sieve.top C i.1 :=
        sieve_ext fun {_} _ => Iff.rfl
      exact h1.trans (htriv i.1 (x i).1 (x i).2).symm
    · apply Subtype.ext
      exact (htriv A s₁.1 s₁.2).trans (htriv A s₂.1 s₂.2).symm

private lemma grothendieck_sheaf_terminal (C : SmallCat) (J : GrothendieckTopology C)
    (hsh : IsSheaf J.toCoverage J.toCoverage.psh) :
    IsTerminalInSheaves J.toCoverage J.toCoverage.psh := by
  have htriv : IsTrivialTopology J := (grothendieck_sheaf_iff_trivial C J).mp hsh
  refine ⟨hsh, fun F _ => ⟨⟨{
    app := fun A _ => ⟨Sieve.top C A, J.top_mem A⟩
    naturality := fun g _ => by
      apply Subtype.ext
      exact sieve_ext fun {_} _ => Iff.rfl
  }⟩, fun α β => pShHom_ext fun A x => by
    apply Subtype.ext
    exact (htriv A (α.app A x).1 (α.app A x).2).trans
      (htriv A (β.app A x).1 (β.app A x).2).symm⟩⟩

/-! ### Part 3: Non-terminal general functorial coverage sheaves with identical sheaf topos -/

private def unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc _ _ _ := rfl

private def covUnit : FunctorialCoverage unitCat where
  psh :=
    { obj := fun _ => Unit
      map := fun _ x => x
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }
  fam := fun _ _ =>
    { Idx := Unit
      dom := fun _ => ()
      mor := fun _ => () }
  pullback_factors := fun _ _ _ => ⟨(), (), rfl⟩

private def covBool : FunctorialCoverage unitCat where
  psh :=
    { obj := fun _ => Bool
      map := fun _ x => x
      map_id := fun _ => rfl
      map_comp := fun _ _ _ => rfl }
  fam := fun _ b =>
    if b then
      { Idx := Bool, dom := fun _ => (), mor := fun _ => () }
    else
      { Idx := Unit, dom := fun _ => (), mor := fun _ => () }
  pullback_factors := fun _ b _ => by
    cases b
    · exact ⟨(), (), rfl⟩
    · exact ⟨false, (), rfl⟩

private lemma unitCat_isSheaf_covUnit (F : Presheaf unitCat) : IsSheaf covUnit F := by
  intro A _ x _
  cases A
  refine ⟨⟨x (), fun i => by
    cases i
    exact F.map_id (x ())⟩, fun s₁ s₂ h₁ h₂ => ?_⟩
  have e₁ : s₁ = x () := (F.map_id s₁).symm.trans (h₁ ())
  have e₂ : s₂ = x () := (F.map_id s₂).symm.trans (h₂ ())
  exact e₁.trans e₂.symm

private lemma unitCat_isSheaf_covBool (F : Presheaf unitCat) : IsSheaf covBool F := by
  intro A b x hmatch
  cases A
  cases b
  · refine ⟨⟨x (), fun i => by
      cases i
      exact F.map_id (x ())⟩, fun s₁ s₂ h₁ h₂ => ?_⟩
    have e₁ : s₁ = x () := (F.map_id s₁).symm.trans (h₁ ())
    have e₂ : s₂ = x () := (F.map_id s₂).symm.trans (h₂ ())
    exact e₁.trans e₂.symm
  · refine ⟨⟨x false, fun i => ?_⟩, fun s₁ s₂ h₁ h₂ => ?_⟩
    · exact (hmatch false i () () () rfl).trans (F.map_id (x i))
    · have e₁ : s₁ = x false := (F.map_id s₁).symm.trans (h₁ false)
      have e₂ : s₂ = x false := (F.map_id s₂).symm.trans (h₂ false)
      exact e₁.trans e₂.symm

private lemma covUnit_terminal : IsTerminalInSheaves covUnit covUnit.psh := by
  refine ⟨unitCat_isSheaf_covUnit covUnit.psh, fun F _ =>
    ⟨⟨{ app := fun _ _ => (), naturality := fun _ _ => rfl }⟩,
     fun α β => pShHom_ext fun A x => by
       cases α.app A x
       cases β.app A x
       rfl⟩⟩

private lemma covBool_not_terminal : ¬ IsTerminalInSheaves covBool covBool.psh := by
  intro hterm
  let α₀ : PShHom covUnit.psh covBool.psh :=
    { app := fun _ _ => false, naturality := fun _ _ => rfl }
  let α₁ : PShHom covUnit.psh covBool.psh :=
    { app := fun _ _ => true, naturality := fun _ _ => rfl }
  have heq : α₀ = α₁ :=
    (hterm.2 covUnit.psh (unitCat_isSheaf_covBool covUnit.psh)).2 α₀ α₁
  exact Bool.noConfusion (congrArg (fun f : PShHom covUnit.psh covBool.psh => f.app () ()) heq)

private lemma covUnit_not_iso_covBool : ¬ Nonempty (PShIso covUnit.psh covBool.psh) := by
  rintro ⟨iso⟩
  have hfalse : iso.toHom.app () (iso.invHom.app () false) = false := iso.right_inv () false
  have htrue : iso.toHom.app () (iso.invHom.app () true) = true := iso.right_inv () true
  have hu : iso.invHom.app () false = iso.invHom.app () true := by
    cases iso.invHom.app () false
    cases iso.invHom.app () true
    rfl
  exact Bool.noConfusion (hfalse.symm.trans ((congrArg (iso.toHom.app ()) hu).trans htrue))

private lemma general_coverage_witness :
    ∃ (C : SmallCat) (T₁ T₂ : FunctorialCoverage C),
      IsSheaf T₁ T₁.psh ∧
      IsSheaf T₂ T₂.psh ∧
      (∀ F : Presheaf C, IsSheaf T₁ F ↔ IsSheaf T₂ F) ∧
      IsTerminalInSheaves T₁ T₁.psh ∧
      ¬ IsTerminalInSheaves T₂ T₂.psh ∧
      ¬ Nonempty (PShIso T₁.psh T₂.psh) :=
  ⟨unitCat, covUnit, covBool,
    unitCat_isSheaf_covUnit covUnit.psh,
    unitCat_isSheaf_covBool covBool.psh,
    fun F => ⟨fun _ => unitCat_isSheaf_covBool F, fun _ => unitCat_isSheaf_covUnit F⟩,
    covUnit_terminal,
    covBool_not_terminal,
    covUnit_not_iso_covBool⟩

end OMA.S_mo_243039

theorem OMA.solution : type_of% @OMA.S_mo_243039.main :=
  ⟨OMA.S_mo_243039.grothendieck_sheaf_iff_trivial,
   OMA.S_mo_243039.grothendieck_sheaf_terminal,
   OMA.S_mo_243039.general_coverage_witness⟩
