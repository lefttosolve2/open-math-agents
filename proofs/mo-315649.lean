import OMAStatements.S_mo_315649

open OMA.S_mo_315649

namespace OMA.P_mo_315649

def eqSub {C D : StrictMonCat} (E : LeftAdjEquiv C D) {X Y : C.Obj}
    (d₀ d₁ : C.Hom X Y) (Z : D.Obj) :
    Equiv {h : D.Hom (E.F.obj Y) Z // D.comp (E.F.map d₀) h = D.comp (E.F.map d₁) h}
      {h : C.Hom Y (E.G.obj Z) // C.comp d₀ h = C.comp d₁ h} where
  toFun h := ⟨(E.homEquiv Y Z).toFun h.val, by
    rw [← E.homEquiv_nat_left d₀ h.val, ← E.homEquiv_nat_left d₁ h.val, h.property]⟩
  invFun h := ⟨(E.homEquiv Y Z).invFun h.val, by
    apply (E.homEquiv X Z).injective
    change (E.homEquiv X Z).toFun _ = (E.homEquiv X Z).toFun _
    rw [E.homEquiv_nat_left, E.homEquiv_nat_left, (E.homEquiv Y Z).right_inv, h.property]⟩
  left_inv h := Subtype.ext ((E.homEquiv Y Z).left_inv h.val)
  right_inv h := Subtype.ext ((E.homEquiv Y Z).right_inv h.val)

def mapCoeq {C D : StrictMonCat} (E : LeftAdjEquiv C D) {X Y : C.Obj}
    {d₀ d₁ : C.Hom X Y} (Q : Coequalizer C d₀ d₁) :
    Coequalizer D (E.F.map d₀) (E.F.map d₁) where
  obj := E.F.obj Q.obj
  proj := E.F.map Q.proj
  coeq_cond := by rw [← E.F.map_comp, ← E.F.map_comp, Q.coeq_cond]
  univEquiv Z := ((E.homEquiv Q.obj Z).trans (Q.univEquiv (E.G.obj Z))).trans (eqSub E d₀ d₁ Z).symm
  univEquiv_toFun Z u := by
    change (E.homEquiv Y Z).invFun (((Q.univEquiv (E.G.obj Z)).toFun
      ((E.homEquiv Q.obj Z).toFun u)).val) = D.comp (E.F.map Q.proj) u
    rw [Q.univEquiv_toFun, ← E.homEquiv_nat_left Q.proj u]
    exact (E.homEquiv Y Z).left_inv _

theorem uniqueCoeq {D : StrictMonCat} {X Y : D.Obj} {d₀ d₁ : D.Hom X Y}
    (Q₁ Q₂ : Coequalizer D d₀ d₁) : IsoUnder D Q₁.proj Q₂.proj := by
  let f := (Q₁.univEquiv Q₂.obj).invFun ⟨Q₂.proj, Q₂.coeq_cond⟩
  let g := (Q₂.univEquiv Q₁.obj).invFun ⟨Q₁.proj, Q₁.coeq_cond⟩
  have hf : D.comp Q₁.proj f = Q₂.proj := by
    rw [← Q₁.univEquiv_toFun]
    exact congrArg Subtype.val ((Q₁.univEquiv Q₂.obj).right_inv ⟨Q₂.proj, Q₂.coeq_cond⟩)
  have hg : D.comp Q₂.proj g = Q₁.proj := by
    rw [← Q₂.univEquiv_toFun]
    exact congrArg Subtype.val ((Q₂.univEquiv Q₁.obj).right_inv ⟨Q₁.proj, Q₁.coeq_cond⟩)
  refine ⟨f, g, ?_, ?_, hf, hg⟩
  · apply (Q₁.univEquiv Q₁.obj).injective
    apply Subtype.ext
    change ((Q₁.univEquiv Q₁.obj).toFun (D.comp f g)).val =
      ((Q₁.univEquiv Q₁.obj).toFun (D.id Q₁.obj)).val
    rw [Q₁.univEquiv_toFun, Q₁.univEquiv_toFun, ← D.comp_assoc, hf, hg, D.comp_id]
  · apply (Q₂.univEquiv Q₂.obj).injective
    apply Subtype.ext
    change ((Q₂.univEquiv Q₂.obj).toFun (D.comp g f)).val =
      ((Q₂.univEquiv Q₂.obj).toFun (D.id Q₂.obj)).val
    rw [Q₂.univEquiv_toFun, Q₂.univEquiv_toFun, ← D.comp_assoc, hg, hf, D.comp_id]

def tag : DiagPairCoeq → Nat :=
  Quot.lift (fun p => if p.1 = p.2 then 0 else if p.1 then 2 else 1)
    (by intro a b h; cases h; rfl)

theorem diff01 : Quot.mk DiagPairRel (false, false) ≠ Quot.mk DiagPairRel (false, true) := by
  intro h
  have hh := congrArg tag h
  change (0 : Nat) = 1 at hh
  contradiction

theorem diff12 : Quot.mk DiagPairRel (false, true) ≠ Quot.mk DiagPairRel (true, false) := by
  intro h
  have hh := congrArg tag h
  change (1 : Nat) = 2 at hh
  contradiction

theorem diff02 : Quot.mk DiagPairRel (false, false) ≠ Quot.mk DiagPairRel (true, false) := by
  intro h
  have hh := congrArg tag h
  change (0 : Nat) = 2 at hh
  contradiction

end OMA.P_mo_315649

open OMA.P_mo_315649

theorem OMA.solution : type_of% @OMA.S_mo_315649.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C D E X Y d₀ d₁ Q
    exact ⟨mapCoeq E Q⟩
  · intro D X Y d₀ d₁ Q₁ Q₂
    exact uniqueCoeq Q₁ Q₂
  · intro C D E diag Q Q'
    exact uniqueCoeq (mapCoeq E.toLeftAdjEquiv Q) Q'
  · refine ⟨⟨false, true, by change (false : Bool) ≠ true; decide⟩, ⟨false, true, by change (false : Bool) ≠ true; decide⟩, ?_, ⟨diff01, diff12, diff02⟩, ?_⟩
    · intro X Y
      exact ⟨{
        toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := by intro p; rfl
        right_inv := by intro p; rfl }⟩
    · rintro ⟨e⟩
      apply diff01
      have h : e.invFun (Quot.mk DiagPairRel (false, false)) =
          e.invFun (Quot.mk DiagPairRel (false, true)) := by
        cases e.invFun (Quot.mk DiagPairRel (false, false)) with
        | mk a b =>
          cases a
          cases b
          cases e.invFun (Quot.mk DiagPairRel (false, true)) with
          | mk c d => cases c; cases d; rfl
      exact e.symm.injective h
