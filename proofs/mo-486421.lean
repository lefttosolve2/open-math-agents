import OMAStatements.S_mo_486421

open CategoryTheory Opposite

namespace OMA.S_mo_486421

universe u v w

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type w)

private def forgetElements : P.Elementsᵒᵖ ⥤ C :=
  (CategoryOfElements.π P).leftOp

private theorem map_injective {a b : P.Elementsᵒᵖ} {f g : a ⟶ b}
    (h : (forgetElements P).map f = (forgetElements P).map g) : f = g :=
  Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.op h))

private theorem arrow_cartesian {a b : P.Elementsᵒᵖ} (f : a ⟶ b) :
    (forgetElements P).IsStronglyCartesian ((forgetElements P).map f) f where
  universal_property' {c} g h := by
    intro hlift
    letI := hlift
    have heq : (forgetElements P).map h = g ≫ (forgetElements P).map f :=
      (IsHomLift.eq_of_isHomLift (forgetElements P) _ h).symm
    have heq' : h.unop.val = f.unop.val ≫ g.op :=
      congrArg Quiver.Hom.op heq
    have hg : P.map g.op a.unop.snd = c.unop.snd := calc
      _ = P.map g.op (P.map f.unop.val b.unop.snd) :=
        congrArg (P.map g.op) f.unop.property.symm
      _ = P.map (f.unop.val ≫ g.op) b.unop.snd :=
        (P.map_comp_apply f.unop.val g.op b.unop.snd).symm
      _ = _ := by rw [← heq']; exact h.unop.property
    let k : c ⟶ a := (CategoryOfElements.homMk a.unop c.unop g.op hg).op
    have hk : (forgetElements P).map k = g := rfl
    have hkl : (forgetElements P).IsHomLift g k := by rw [← hk]; infer_instance
    refine ⟨k, ⟨hkl, map_injective P ?_⟩, ?_⟩
    · rw [Functor.map_comp, hk, heq]
    · intro j hj
      letI := hj.1
      exact map_injective P ((IsHomLift.eq_of_isHomLift (forgetElements P) g j).symm.trans hk.symm)

private theorem elements_fibred : fibredInGroupoids (forgetElements P) := by
  refine ⟨Functor.IsFibered.of_exists_isStronglyCartesian ?_, fun f => arrow_cartesian P f⟩
  intro a b f
  let x : P.Elements := P.elementsMk (op b) (P.map f.op a.unop.snd)
  let h : op x ⟶ a := (CategoryOfElements.homMk a.unop x f.op rfl).op
  exact ⟨op x, h, arrow_cartesian P h⟩

end OMA.S_mo_486421

theorem OMA.solution : type_of% @OMA.S_mo_486421.main := by
  intro S X X' f Z instanceZ F _
  exact OMA.S_mo_486421.elements_fibred (OMA.S_mo_486421.lifts F f)
