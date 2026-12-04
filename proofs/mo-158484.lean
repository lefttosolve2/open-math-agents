import OMAStatements.S_mo_158484

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_158484

private lemma solution_proof :
    ∃ F : Sheaf pointTopology (Type),
      F.IsConstant pointTopology ∧ ¬ Finite (pointFiber.obj F) := by
  let F : Sheaf pointTopology Type := ⟨(Functor.const PointSiteᵒᵖ).obj ℕ, Presheaf.isSheaf_bot _⟩
  let adj := sheafificationAdjunction pointTopology Type
  let hom : (presheafToSheaf pointTopology Type).obj F.obj ⟶ F := adj.counit.app F
  let inv : F ⟶ (presheafToSheaf pointTopology Type).obj F.obj := ⟨adj.unit.app F.obj⟩
  have hinv_hom : inv ≫ hom = 𝟙 F := by
    ext : 1
    exact adj.right_triangle_components F
  have hhom_inv : hom ≫ inv = 𝟙 ((presheafToSheaf pointTopology Type).obj F.obj) := by
    apply (adj.homEquiv F.obj ((presheafToSheaf pointTopology Type).obj F.obj)).injective
    rw [adj.homEquiv_unit F.obj _ (hom ≫ inv), adj.homEquiv_unit F.obj _ (𝟙 _),
      CategoryTheory.Functor.map_id]
    change adj.unit.app F.obj ≫ (hom.hom ≫ inv.hom) = adj.unit.app F.obj ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, show adj.unit.app F.obj ≫ hom.hom = 𝟙 F.obj from
      adj.right_triangle_components F]
    exact Category.id_comp _
  let e : (constantSheaf pointTopology Type).obj ℕ ≅ F := ⟨hom, inv, hhom_inv, hinv_hom⟩
  have hconst : F.IsConstant pointTopology := ⟨ℕ, ⟨e⟩⟩
  refine ⟨F, hconst, ?_⟩
  intro hfin
  have : Finite (pointFiber.obj F) := hfin
  let T : Sheaf pointTopology Type := ⟨(Functor.const PointSiteᵒᵖ).obj PUnit, Presheaf.isSheaf_bot _⟩
  let B : Sheaf pointTopology Type := ⟨(Functor.const PointSiteᵒᵖ).obj PEmpty, Presheaf.isSheaf_bot _⟩
  have hT : IsTerminal T :=
    IsTerminal.ofUniqueHom
      (fun X => ⟨{ app := fun _ => TypeCat.ofHom (fun _ => PUnit.unit), naturality := fun _ _ _ => rfl }⟩)
      (fun X f => by ext U x; rfl)
  have hB : IsInitial B :=
    IsInitial.ofUniqueHom
      (fun X => ⟨{ app := fun _ => TypeCat.ofHom (fun x => x.elim), naturality := fun _ _ _ => by ext x; exact x.elim }⟩)
      (fun X f => by ext U x; exact x.elim)
  have hT_fib : IsLimit (pointFiber.mapCone (asEmptyCone T)) :=
    isLimitOfPreserves pointFiber hT
  have hB_fib : IsColimit (pointFiber.mapCocone (asEmptyCocone B)) :=
    isColimitOfPreserves pointFiber hB
  let cT : Cone (Functor.empty.{0} (Sheaf pointTopology Type) ⋙ pointFiber) :=
    { pt := (PUnit : Type)
      π := { app := fun j => j.as.elim, naturality := fun j => j.as.elim } }
  let cB : Cocone (Functor.empty.{0} (Sheaf pointTopology Type) ⋙ pointFiber) :=
    { pt := (PEmpty : Type)
      ι := { app := fun j => j.as.elim, naturality := fun j => j.as.elim } }
  let t₀ : pointFiber.obj T := (hT_fib.lift cT) PUnit.unit
  let bToEmpty : pointFiber.obj B ⟶ (PEmpty : Type) := hB_fib.desc cB
  let ι : ℕ → (T ⟶ F) := fun n =>
    ⟨{ app := fun _ => TypeCat.ofHom (fun _ => n), naturality := fun _ _ _ => rfl }⟩
  have hinj : Function.Injective (fun n : ℕ => pointFiber.map (ι n) t₀) := by
    intro n m hnm
    by_contra hne
    let eHom : B ⟶ T :=
      ⟨{ app := fun _ => TypeCat.ofHom (fun x => x.elim), naturality := fun _ _ _ => by ext x; exact x.elim }⟩
    let fork : Fork (ι n) (ι m) :=
      Fork.ofι eHom (by ext U x; exact x.elim)
    have hfork : IsLimit fork :=
      Fork.IsLimit.mk _
        (fun s => ⟨{
          app := fun U => TypeCat.ofHom (fun x =>
            False.elim (hne (by
              have h := congrArg (fun g : s.pt ⟶ F => (g.hom.app U) x) s.condition
              exact h)))
          naturality := fun U V f => by
            ext x
            exact False.elim (hne (congrArg (fun g : s.pt ⟶ F => (g.hom.app U) x) s.condition)) }⟩)
        (fun s => by
          ext U x
          exact False.elim (hne (congrArg (fun g : s.pt ⟶ F => (g.hom.app U) x) s.condition)))
        (fun s _ _ => by
          ext U x
          exact False.elim (hne (congrArg (fun g : s.pt ⟶ F => (g.hom.app U) x) s.condition)))
    have hfork_fib : IsLimit (pointFiber.mapCone fork) :=
      isLimitOfPreserves pointFiber hfork
    let c : Cone (parallelPair (ι n) (ι m) ⋙ pointFiber) :=
      { pt := (PUnit : Type)
        π :=
          { app := fun j => match j with
              | WalkingParallelPair.zero => TypeCat.ofHom (fun _ => t₀)
              | WalkingParallelPair.one => TypeCat.ofHom (fun _ => pointFiber.map (ι n) t₀)
            naturality := fun j k f => by
              change WalkingParallelPairHom j k at f
              cases f with
              | id =>
                cases j <;> (ext _; simp)
              | left =>
                ext _; simp
              | right =>
                ext _; simpa using hnm } }
    let lift : (PUnit : Type) ⟶ pointFiber.obj B := hfork_fib.lift c
    exact (bToEmpty (lift PUnit.unit)).elim
  have hinf : Infinite (pointFiber.obj F) := Infinite.of_injective _ hinj
  exact not_finite_iff_infinite.mpr hinf ‹_›

end OMA.S_mo_158484

theorem OMA.solution : type_of% @OMA.S_mo_158484.main :=
  OMA.S_mo_158484.solution_proof
