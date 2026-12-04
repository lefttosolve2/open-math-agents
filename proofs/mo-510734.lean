import OMAStatements.S_mo_510734

namespace OMA.X_mo_510734

open CategoryTheory OMA.S_mo_510734

universe u

theorem full_faithful_unit {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (h : F.Full ∧ F.Faithful) : HasMonicUnit F := by
  let _ : F.Full := h.1
  let _ : F.Faithful := h.2
  intro X c
  infer_instance

theorem faithful_of_unit {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (h : HasMonicUnit F) : F.Faithful := by
  constructor
  intro c d f g he
  let X := coyoneda.obj (Opposite.op c)
  let η := F.lanUnit.app X
  have hf : X.map f ≫ η.app d = η.app c ≫ (F.lan.obj X).map (F.map f) := η.naturality f
  have hg : X.map g ≫ η.app d = η.app c ≫ (F.lan.obj X).map (F.map g) := η.naturality g
  have hf' := hf.trans ((congrArg (fun t => η.app c ≫ (F.lan.obj X).map t) he).trans hg.symm)
  have hval := congrArg (fun t : X.obj c ⟶ (F ⋙ F.lan.obj X).obj d => t (𝟙 c)) hf'
  change η.app d (𝟙 c ≫ f) = η.app d (𝟙 c ≫ g) at hval
  rw [Category.id_comp, Category.id_comp] at hval
  exact (mono_iff_injective (η.app d)).mp (h X d) hval

theorem discrete_unit {J D : Type u} [SmallCategory D] (F : Discrete J ⥤ D) : HasMonicUnit F := by
  intro X c
  let Y : D ⥤ Type u := (Functor.const D).obj ((j : Discrete J) × X.obj j)
  let β : X ⟶ F ⋙ Y := Discrete.natTrans (fun j => TypeCat.ofHom (fun x => Sigma.mk j x))
  let η := F.lanUnit.app X
  let θ := (F.lan.obj X).descOfIsLeftKanExtension η Y β
  have hfac : η.app c ≫ θ.app (F.obj c) = β.app c :=
    (F.lan.obj X).descOfIsLeftKanExtension_fac_app η Y β c
  apply (mono_iff_injective _).mpr
  intro x y hx
  have he : β.app c x = β.app c y := by
    have hval (z : X.obj c) : θ.app (F.obj c) (η.app c z) = β.app c z :=
      congrArg (fun t : X.obj c ⟶ Y.obj (F.obj c) => t z) hfac
    rw [← hval x, ← hval y, hx]
  change (Sigma.mk c x : (j : Discrete J) × X.obj j) = Sigma.mk c y at he
  injection he

def discreteInclusion : Discrete (Fin 2) ⥤ Fin 2 := Discrete.functor id

theorem discreteInclusion_not_full : ¬ discreteInclusion.Full := by
  intro h
  let _ : discreteInclusion.Full := h
  have p : discreteInclusion.obj (Discrete.mk 0) ⟶ discreteInclusion.obj (Discrete.mk 1) :=
    homOfLE (by decide : (0 : Fin 2) ≤ 1)
  have h01 : (0 : Fin 2) = 1 := Discrete.eq_of_hom (discreteInclusion.preimage p)
  exact (by decide : (0 : Fin 2) ≠ 1) h01

def collapse : Fin 2 ⥤ Discrete Unit := (Functor.const (Fin 2)).obj (Discrete.mk ())

theorem collapse_faithful : collapse.Faithful := by
  constructor
  intro a b f g _
  exact Subsingleton.elim f g

def diagram : Fin 2 ⥤ Type where
  obj _ := Bool
  map {a b} _ := TypeCat.ofHom (if a = b then id else fun _ => false)
  map_id a := by ext x; simp
  map_comp {a b c} f g := by
    by_cases h : a = c
    · subst c
      have h' : a = b := le_antisymm (leOfHom f) (leOfHom g)
      subst b
      ext x
      simp
    · by_cases h₁ : a = b <;> by_cases h₂ : b = c
      · exact (h (h₁.trans h₂)).elim
      · ext x; simp [h, h₁, h₂]
      · ext x; simp [h, h₁, h₂]
      · ext x; simp [h, h₁, h₂]

theorem collapse_unit_not_monic : ¬ HasMonicUnit collapse := by
  intro h
  let α := collapse.lanUnit.app diagram
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have he := α.naturality f
  change diagram.map f ≫ α.app 1 = α.app 0 ≫ (collapse.lan.obj diagram).map (collapse.map f) at he
  have hv (b : Bool) : α.app 1 false = α.app 0 b := by
    have hh := congrArg (fun t : diagram.obj 0 ⟶ (collapse ⋙ collapse.lan.obj diagram).obj 1 => t b) he
    let T := collapse.lan.obj diagram
    change α.app 1 (diagram.map f b) = T.map (collapse.map f) (α.app 0 b) at hh
    have hfalse : diagram.map f b = false := by
      change (if (0 : Fin 2) = 1 then id else fun _ => false) b = false
      simp
    have hconst : T.map (collapse.map f) (α.app 0 b) = α.app 0 b := by
      change T.map (𝟙 (collapse.obj 0)) (α.app 0 b) = α.app 0 b
      exact congrArg (fun t : T.obj (collapse.obj 0) ⟶ T.obj (collapse.obj 0) =>
        t (α.app 0 b)) (T.map_id (collapse.obj 0))
    rwa [hfalse, hconst] at hh
  have hinj := (mono_iff_injective (α.app 0)).mp (h diagram 0)
  exact Bool.false_ne_true (hinj ((hv false).symm.trans (hv true)))

end OMA.X_mo_510734

theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  open OMA.X_mo_510734 in
  exact ⟨fun F => ⟨full_faithful_unit F, faithful_of_unit F⟩,
    ⟨_, _, _, _, discreteInclusion, discrete_unit discreteInclusion, discreteInclusion_not_full⟩,
    ⟨_, _, _, _, collapse, collapse_faithful, collapse_unit_not_monic⟩⟩
