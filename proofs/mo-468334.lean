import OMAStatements.S_mo_468334

universe v

open CategoryTheory

namespace OMA.S_mo_468334

private abbrev C0 : Type v := PUnit.{v + 1}

private abbrev D0 : Type v := ULift.{v} Bool

private def HomD0 : D0.{v} → D0.{v} → Type v
  | ULift.up false, ULift.up false => ULift.{v} Bool
  | ULift.up false, ULift.up true => PUnit.{v + 1}
  | ULift.up true, ULift.up false => PUnit.{v + 1}
  | ULift.up true, ULift.up true => PUnit.{v + 1}

private def idD0 : (X : D0.{v}) → HomD0 X X
  | ULift.up false => ULift.up true
  | ULift.up true => PUnit.unit

private def compD0 : {X Y Z : D0.{v}} → HomD0 X Y → HomD0 Y Z → HomD0 X Z
  | ULift.up false, ULift.up false, ULift.up false, ULift.up a, ULift.up b => ULift.up (a && b)
  | ULift.up false, ULift.up false, ULift.up true, _, _ => PUnit.unit
  | ULift.up false, ULift.up true, ULift.up false, _, _ => ULift.up false
  | ULift.up false, ULift.up true, ULift.up true, _, _ => PUnit.unit
  | ULift.up true, ULift.up false, ULift.up false, _, _ => PUnit.unit
  | ULift.up true, ULift.up false, ULift.up true, _, _ => PUnit.unit
  | ULift.up true, ULift.up true, ULift.up false, _, _ => PUnit.unit
  | ULift.up true, ULift.up true, ULift.up true, _, _ => PUnit.unit

private instance instCatC0 : Category.{v} C0.{v} where
  Hom _ _ := ULift.{v} Bool
  id _ := ULift.up true
  comp f g := ULift.up (f.down && g.down)
  id_comp := by rintro ⟨⟩ ⟨⟩ ⟨a⟩; cases a <;> rfl
  comp_id := by rintro ⟨⟩ ⟨⟩ ⟨a⟩; cases a <;> rfl
  assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl

private instance instCatD0 : Category.{v} D0.{v} where
  Hom := HomD0
  id := idD0
  comp := compD0
  id_comp := by
    rintro ⟨x⟩ ⟨y⟩ f
    cases x <;> cases y
    · rcases f with ⟨a⟩; cases a <;> rfl
    · cases f; rfl
    · cases f; rfl
    · cases f; rfl
  comp_id := by
    rintro ⟨x⟩ ⟨y⟩ f
    cases x <;> cases y
    · rcases f with ⟨a⟩; cases a <;> rfl
    · cases f; rfl
    · cases f; rfl
    · cases f; rfl
  assoc := by
    rintro ⟨w⟩ ⟨x⟩ ⟨y⟩ ⟨z⟩ f g h
    cases w <;> cases x <;> cases y <;> cases z
    · rcases f with ⟨a⟩; rcases g with ⟨b⟩; rcases h with ⟨c⟩
      cases a <;> cases b <;> cases c <;> rfl
    · rfl
    · rcases f with ⟨a⟩; cases a <;> rfl
    · rfl
    · rcases h with ⟨c⟩; cases c <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

private def F0 : C0.{v} ⥤ D0.{v} where
  obj _ := ULift.up false
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def d0 : D0.{v} := ULift.up false
private def d1 : D0.{v} := ULift.up true
private def r0 : d0.{v} ⟶ d1.{v} := PUnit.unit
private def s0 : d1.{v} ⟶ d0.{v} := PUnit.unit
private def e0 : d0.{v} ⟶ d0.{v} := ULift.up false

private lemma sr_eq : s0.{v} ≫ r0.{v} = 𝟙 d1.{v} := rfl
private lemma rs_eq : r0.{v} ≫ s0.{v} = e0.{v} := rfl
private lemma se_eq : s0.{v} ≫ e0.{v} = s0.{v} := rfl
private lemma er_eq : e0.{v} ≫ r0.{v} = r0.{v} := rfl

private lemma eq_r0 (f : d0.{v} ⟶ d1.{v}) : f = r0.{v} := rfl
private lemma eq_s0 (f : d1.{v} ⟶ d0.{v}) : f = s0.{v} := rfl
private lemma eq_id1 (f : d1.{v} ⟶ d1.{v}) : f = 𝟙 d1.{v} := rfl

private lemma F0_pseudomonic : Pseudomonic F0.{v} := by
  intro X _ φ ψ
  constructor
  · intro α β h
    ext x
    exact congrArg (fun η => η.app x) h
  · intro β
    refine ⟨{
      hom := {
        app := fun x => β.hom.app x
        naturality := fun x y f => β.hom.naturality f
      }
      inv := {
        app := fun x => β.inv.app x
        naturality := fun x y f => β.inv.naturality f
      }
      hom_inv_id := by
        ext x
        exact congrArg (fun η => η.app x) β.hom_inv_id
      inv_hom_id := by
        ext x
        exact congrArg (fun η => η.app x) β.inv_hom_id
    }, ?_⟩
    apply Iso.ext
    ext x
    rfl

private lemma F0_pseudoepic : Pseudoepic F0.{v} := by
  intro X _ φ ψ
  constructor
  · intro α β h
    have h0 : α.app d0 = β.app d0 := congrArg (fun η => η.app PUnit.unit) h
    ext ⟨x⟩
    cases x
    · exact h0
    · calc
        α.app d1 = α.app d1 ≫ ψ.map (s0 ≫ r0) := by rw [sr_eq, ψ.map_id, Category.comp_id]
        _ = (α.app d1 ≫ ψ.map s0) ≫ ψ.map r0 := by rw [ψ.map_comp, Category.assoc]
        _ = (φ.map s0 ≫ α.app d0) ≫ ψ.map r0 := by rw [α.naturality s0]
        _ = (φ.map s0 ≫ β.app d0) ≫ ψ.map r0 := by rw [h0]
        _ = (β.app d1 ≫ ψ.map s0) ≫ ψ.map r0 := by rw [β.naturality s0]
        _ = β.app d1 ≫ ψ.map (s0 ≫ r0) := by rw [ψ.map_comp, Category.assoc]
        _ = β.app d1 := by rw [sr_eq, ψ.map_id, Category.comp_id]
  · intro β
    let b0 : φ.obj d0 ⟶ ψ.obj d0 := β.hom.app PUnit.unit
    let b0i : ψ.obj d0 ⟶ φ.obj d0 := β.inv.app PUnit.unit
    have hb_hi : b0 ≫ b0i = 𝟙 (φ.obj d0) := congrArg (fun η => η.app PUnit.unit) β.hom_inv_id
    have hb_ih : b0i ≫ b0 = 𝟙 (ψ.obj d0) := congrArg (fun η => η.app PUnit.unit) β.inv_hom_id
    have hb_nat : ∀ f : d0 ⟶ d0, φ.map f ≫ b0 = b0 ≫ ψ.map f := fun f =>
      β.hom.naturality (X := PUnit.unit) (Y := PUnit.unit) f
    have hbi_nat : ∀ f : d0 ⟶ d0, ψ.map f ≫ b0i = b0i ≫ φ.map f := fun f =>
      β.inv.naturality (X := PUnit.unit) (Y := PUnit.unit) f
    let ahom : ∀ d : D0.{v}, φ.obj d ⟶ ψ.obj d
      | ULift.up false => b0
      | ULift.up true => φ.map s0 ≫ b0 ≫ ψ.map r0
    let ainv : ∀ d : D0.{v}, ψ.obj d ⟶ φ.obj d
      | ULift.up false => b0i
      | ULift.up true => ψ.map s0 ≫ b0i ≫ φ.map r0
    have hnat_hom : ∀ (x y : D0.{v}) (f : x ⟶ y), φ.map f ≫ ahom y = ahom x ≫ ψ.map f := by
      rintro ⟨x⟩ ⟨y⟩ f
      cases x <;> cases y
      · exact hb_nat f
      · change φ.map r0 ≫ (φ.map s0 ≫ b0 ≫ ψ.map r0) = b0 ≫ ψ.map r0
        calc
          φ.map r0 ≫ (φ.map s0 ≫ b0 ≫ ψ.map r0)
              = (φ.map (r0 ≫ s0) ≫ b0) ≫ ψ.map r0 := by simp [φ.map_comp, Category.assoc]
          _ = (φ.map e0 ≫ b0) ≫ ψ.map r0 := by rw [rs_eq]
          _ = (b0 ≫ ψ.map e0) ≫ ψ.map r0 := by rw [hb_nat e0]
          _ = b0 ≫ ψ.map (e0 ≫ r0) := by simp [ψ.map_comp, Category.assoc]
          _ = b0 ≫ ψ.map r0 := by rw [er_eq]
      · change φ.map s0 ≫ b0 = (φ.map s0 ≫ b0 ≫ ψ.map r0) ≫ ψ.map s0
        symm
        calc
          (φ.map s0 ≫ b0 ≫ ψ.map r0) ≫ ψ.map s0
              = φ.map s0 ≫ (b0 ≫ ψ.map (r0 ≫ s0)) := by simp [ψ.map_comp, Category.assoc]
          _ = φ.map s0 ≫ (b0 ≫ ψ.map e0) := by rw [rs_eq]
          _ = φ.map s0 ≫ (φ.map e0 ≫ b0) := by rw [← hb_nat e0]
          _ = φ.map (s0 ≫ e0) ≫ b0 := by simp [φ.map_comp, Category.assoc]
          _ = φ.map s0 ≫ b0 := by rw [se_eq]
      · change φ.map (𝟙 d1) ≫ (φ.map s0 ≫ b0 ≫ ψ.map r0) =
          (φ.map s0 ≫ b0 ≫ ψ.map r0) ≫ ψ.map (𝟙 d1)
        simp
    have hnat_inv : ∀ (x y : D0.{v}) (f : x ⟶ y), ψ.map f ≫ ainv y = ainv x ≫ φ.map f := by
      rintro ⟨x⟩ ⟨y⟩ f
      cases x <;> cases y
      · exact hbi_nat f
      · change ψ.map r0 ≫ (ψ.map s0 ≫ b0i ≫ φ.map r0) = b0i ≫ φ.map r0
        calc
          ψ.map r0 ≫ (ψ.map s0 ≫ b0i ≫ φ.map r0)
              = (ψ.map (r0 ≫ s0) ≫ b0i) ≫ φ.map r0 := by simp [ψ.map_comp, Category.assoc]
          _ = (ψ.map e0 ≫ b0i) ≫ φ.map r0 := by rw [rs_eq]
          _ = (b0i ≫ φ.map e0) ≫ φ.map r0 := by rw [hbi_nat e0]
          _ = b0i ≫ φ.map (e0 ≫ r0) := by simp [φ.map_comp, Category.assoc]
          _ = b0i ≫ φ.map r0 := by rw [er_eq]
      · change ψ.map s0 ≫ b0i = (ψ.map s0 ≫ b0i ≫ φ.map r0) ≫ φ.map s0
        symm
        calc
          (ψ.map s0 ≫ b0i ≫ φ.map r0) ≫ φ.map s0
              = ψ.map s0 ≫ (b0i ≫ φ.map (r0 ≫ s0)) := by simp [φ.map_comp, Category.assoc]
          _ = ψ.map s0 ≫ (b0i ≫ φ.map e0) := by rw [rs_eq]
          _ = ψ.map s0 ≫ (ψ.map e0 ≫ b0i) := by rw [← hbi_nat e0]
          _ = ψ.map (s0 ≫ e0) ≫ b0i := by simp [ψ.map_comp, Category.assoc]
          _ = ψ.map s0 ≫ b0i := by rw [se_eq]
      · change ψ.map (𝟙 d1) ≫ (ψ.map s0 ≫ b0i ≫ φ.map r0) =
          (ψ.map s0 ≫ b0i ≫ φ.map r0) ≫ φ.map (𝟙 d1)
        simp
    refine ⟨{
      hom := { app := ahom, naturality := hnat_hom }
      inv := { app := ainv, naturality := hnat_inv }
      hom_inv_id := by
        ext ⟨x⟩
        cases x
        · exact hb_hi
        · change (φ.map s0 ≫ b0 ≫ ψ.map r0) ≫ (ψ.map s0 ≫ b0i ≫ φ.map r0) = 𝟙 (φ.obj d1)
          calc
            (φ.map s0 ≫ b0 ≫ ψ.map r0) ≫ (ψ.map s0 ≫ b0i ≫ φ.map r0)
                = φ.map s0 ≫ (b0 ≫ ψ.map (r0 ≫ s0)) ≫ b0i ≫ φ.map r0 := by
                  simp [ψ.map_comp, Category.assoc]
            _ = φ.map s0 ≫ (φ.map e0 ≫ b0) ≫ b0i ≫ φ.map r0 := by rw [rs_eq, ← hb_nat e0]
            _ = φ.map (s0 ≫ e0) ≫ (b0 ≫ b0i) ≫ φ.map r0 := by
                  simp [φ.map_comp, Category.assoc]
            _ = φ.map (s0 ≫ r0) := by rw [se_eq, hb_hi, Category.id_comp, φ.map_comp]
            _ = 𝟙 (φ.obj d1) := by rw [sr_eq, φ.map_id]
      inv_hom_id := by
        ext ⟨x⟩
        cases x
        · exact hb_ih
        · change (ψ.map s0 ≫ b0i ≫ φ.map r0) ≫ (φ.map s0 ≫ b0 ≫ ψ.map r0) = 𝟙 (ψ.obj d1)
          calc
            (ψ.map s0 ≫ b0i ≫ φ.map r0) ≫ (φ.map s0 ≫ b0 ≫ ψ.map r0)
                = ψ.map s0 ≫ (b0i ≫ φ.map (r0 ≫ s0)) ≫ b0 ≫ ψ.map r0 := by
                  simp [φ.map_comp, Category.assoc]
            _ = ψ.map s0 ≫ (ψ.map e0 ≫ b0i) ≫ b0 ≫ ψ.map r0 := by rw [rs_eq, ← hbi_nat e0]
            _ = ψ.map (s0 ≫ e0) ≫ (b0i ≫ b0) ≫ ψ.map r0 := by
                  simp [ψ.map_comp, Category.assoc]
            _ = ψ.map (s0 ≫ r0) := by rw [se_eq, hb_ih, Category.id_comp, ψ.map_comp]
            _ = 𝟙 (ψ.obj d1) := by rw [sr_eq, ψ.map_id]
    }, ?_⟩
    apply Iso.ext
    ext ⟨⟩
    rfl

private lemma not_isEquivalence_F0 : ¬ F0.{v}.IsEquivalence := by
  intro hEq
  have hEss : F0.{v}.EssSurj := inferInstance
  obtain ⟨⟨⟩, ⟨iso⟩⟩ := hEss.mem_essImage d1.{v}
  have h : r0.{v} ≫ s0.{v} = 𝟙 d0.{v} := iso.hom_inv_id
  rw [rs_eq] at h
  have hbool : false = true := congrArg ULift.down h
  exact Bool.false_ne_true hbool

private theorem disproof_v :
    ¬ (∀ (C : Type v) [Category.{v} C] (D : Type v) [Category.{v} D] (F : C ⥤ D),
        Pseudomonic F → Pseudoepic F → F.IsEquivalence) := by
  intro h
  exact not_isEquivalence_F0 (h C0.{v} D0.{v} F0.{v} F0_pseudomonic F0_pseudoepic)

end OMA.S_mo_468334

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468334.main) :=
  OMA.S_mo_468334.disproof_v
