import OMAStatements.S_mo_315649

namespace OMA.P_mo_315649

open OMA.S_mo_315649

private theorem coeq_lift_spec {C : StrictMonCat} {X Y Z : C.Obj} {d₀ d₁ : C.Hom X Y}
    (Q : Coequalizer C d₀ d₁) (h : C.Hom Y Z) (hh : C.comp d₀ h = C.comp d₁ h) :
    C.comp Q.proj ((Q.univEquiv Z).invFun ⟨h, hh⟩) = h := by
  have h1 := Q.univEquiv_toFun Z ((Q.univEquiv Z).invFun ⟨h, hh⟩)
  rw [(Q.univEquiv Z).right_inv ⟨h, hh⟩] at h1
  exact h1.symm

private theorem coeq_lift_unique {C : StrictMonCat} {X Y Z : C.Obj} {d₀ d₁ : C.Hom X Y}
    (Q : Coequalizer C d₀ d₁) {u v : C.Hom Q.obj Z}
    (h : C.comp Q.proj u = C.comp Q.proj v) : u = v := by
  have hsub : (Q.univEquiv Z).toFun u = (Q.univEquiv Z).toFun v := by
    apply Subtype.ext
    rw [Q.univEquiv_toFun, Q.univEquiv_toFun]
    exact h
  have hinv := congrArg (Q.univEquiv Z).invFun hsub
  rw [(Q.univEquiv Z).left_inv, (Q.univEquiv Z).left_inv] at hinv
  exact hinv

private def mapCoequalizer {C D : StrictMonCat} (E : LeftAdjEquiv C D)
    {X Y : C.Obj} (d₀ d₁ : C.Hom X Y) (Q : Coequalizer C d₀ d₁) :
    Coequalizer D (E.F.map d₀) (E.F.map d₁) where
  obj := E.F.obj Q.obj
  proj := E.F.map Q.proj
  coeq_cond := by
    rw [← E.F.map_comp, ← E.F.map_comp, Q.coeq_cond]
  univEquiv Z := {
    toFun := fun u =>
      ⟨D.comp (E.F.map Q.proj) u, by
        rw [← D.comp_assoc, ← E.F.map_comp, ← D.comp_assoc, ← E.F.map_comp, Q.coeq_cond]⟩
    invFun := fun k =>
      let h : C.Hom Y (E.G.obj Z) := (E.homEquiv Y Z).toFun k.val
      have hh : C.comp d₀ h = C.comp d₁ h := by
        rw [← E.homEquiv_nat_left d₀ k.val, ← E.homEquiv_nat_left d₁ k.val, k.property]
      (E.homEquiv Q.obj Z).invFun ((Q.univEquiv (E.G.obj Z)).invFun ⟨h, hh⟩)
    left_inv := fun u => by
      dsimp only
      have hcond : C.comp d₀ ((E.homEquiv Y Z).toFun (D.comp (E.F.map Q.proj) u)) =
          C.comp d₁ ((E.homEquiv Y Z).toFun (D.comp (E.F.map Q.proj) u)) := by
        rw [← E.homEquiv_nat_left d₀, ← E.homEquiv_nat_left d₁,
            ← D.comp_assoc, ← E.F.map_comp, ← D.comp_assoc, ← E.F.map_comp, Q.coeq_cond]
      have hq : (Q.univEquiv (E.G.obj Z)).invFun
          ⟨(E.homEquiv Y Z).toFun (D.comp (E.F.map Q.proj) u), hcond⟩ =
          (E.homEquiv Q.obj Z).toFun u := by
        apply coeq_lift_unique Q
        rw [coeq_lift_spec Q, E.homEquiv_nat_left Q.proj u]
      rw [hq, (E.homEquiv Q.obj Z).left_inv u]
    right_inv := fun k => by
      apply Subtype.ext
      dsimp only
      have h1 : (E.homEquiv Y Z).toFun
          (D.comp (E.F.map Q.proj)
            ((E.homEquiv Q.obj Z).invFun
              ((Q.univEquiv (E.G.obj Z)).invFun
                ⟨(E.homEquiv Y Z).toFun k.val, by
                  rw [← E.homEquiv_nat_left d₀ k.val, ← E.homEquiv_nat_left d₁ k.val,
                      k.property]⟩))) = (E.homEquiv Y Z).toFun k.val := by
        rw [E.homEquiv_nat_left Q.proj, (E.homEquiv Q.obj Z).right_inv, coeq_lift_spec Q]
      have h2 := congrArg (E.homEquiv Y Z).invFun h1
      rw [(E.homEquiv Y Z).left_inv, (E.homEquiv Y Z).left_inv] at h2
      exact h2
  }
  univEquiv_toFun _ _ := rfl

private theorem coeqIso {D : StrictMonCat} {X Y : D.Obj} {d₀ d₁ : D.Hom X Y}
    (Q₁ Q₂ : Coequalizer D d₀ d₁) : IsoUnder D Q₁.proj Q₂.proj := by
  let φ : D.Hom Q₁.obj Q₂.obj := (Q₁.univEquiv Q₂.obj).invFun ⟨Q₂.proj, Q₂.coeq_cond⟩
  let ψ : D.Hom Q₂.obj Q₁.obj := (Q₂.univEquiv Q₁.obj).invFun ⟨Q₁.proj, Q₁.coeq_cond⟩
  have hφ : D.comp Q₁.proj φ = Q₂.proj := coeq_lift_spec Q₁ Q₂.proj Q₂.coeq_cond
  have hψ : D.comp Q₂.proj ψ = Q₁.proj := coeq_lift_spec Q₂ Q₁.proj Q₁.coeq_cond
  refine ⟨φ, ψ, ?_, ?_, hφ, hψ⟩
  · apply coeq_lift_unique Q₁
    rw [← D.comp_assoc, hφ, hψ, D.comp_id]
  · apply coeq_lift_unique Q₂
    rw [← D.comp_assoc, hψ, hφ, D.comp_id]

private theorem part1 {C D : StrictMonCat} (E : LeftAdjEquiv C D)
    {X Y : C.Obj} (d₀ d₁ : C.Hom X Y) (Q : Coequalizer C d₀ d₁) :
    Nonempty (Coequalizer D (E.F.map d₀) (E.F.map d₁)) :=
  ⟨mapCoequalizer E d₀ d₁ Q⟩

private theorem part3 {C D : StrictMonCat} (E : StrongMonEquiv C D) (diag : RelTensorDiagram C)
    (Q : Coequalizer C diag.actLeft diag.actRight)
    (Q' : Coequalizer D (E.F.map diag.actLeft) (E.F.map diag.actRight)) :
    IsoUnder D (E.F.map Q.proj) Q'.proj :=
  coeqIso (mapCoequalizer E.toLeftAdjEquiv diag.actLeft diag.actRight Q) Q'

private def diagTag : Bool × Bool → Nat
  | (false, false) => 0
  | (true, true) => 0
  | (false, true) => 1
  | (true, false) => 2

private def diagCoeqTag : DiagPairCoeq → Nat :=
  Quot.lift diagTag (fun _ _ h => by cases h; rfl)

private theorem diag_three_distinct :
    Quot.mk DiagPairRel (false, false) ≠ Quot.mk DiagPairRel (false, true) ∧
    Quot.mk DiagPairRel (false, true) ≠ Quot.mk DiagPairRel (true, false) ∧
    Quot.mk DiagPairRel (false, false) ≠ Quot.mk DiagPairRel (true, false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have ht := congrArg diagCoeqTag h; cases ht
  · intro h; have ht := congrArg diagCoeqTag h; cases ht
  · intro h; have ht := congrArg diagCoeqTag h; cases ht

private theorem diag_not_equiv_unit : ¬ Nonempty (Equiv (Unit × Unit) DiagPairCoeq) := by
  rintro ⟨e⟩
  let q0 : DiagPairCoeq := Quot.mk DiagPairRel (false, false)
  let q1 : DiagPairCoeq := Quot.mk DiagPairRel (false, true)
  let a := e.invFun q0
  let b := e.invFun q1
  have hab : a = b := by
    rcases a with ⟨⟨⟩, ⟨⟩⟩
    rcases b with ⟨⟨⟩, ⟨⟩⟩
    rfl
  have heq : e.toFun (e.invFun q0) = e.toFun (e.invFun q1) := congrArg e.toFun hab
  rw [e.right_inv q0, e.right_inv q1] at heq
  exact diag_three_distinct.1 heq

private def prodSquareEquiv (X Y : Type) :
    Equiv ((X × Y) × (X × Y)) ((X × X) × (Y × Y)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

end OMA.P_mo_315649

theorem OMA.solution : type_of% @OMA.S_mo_315649.main :=
  ⟨OMA.P_mo_315649.part1,
   OMA.P_mo_315649.coeqIso,
   OMA.P_mo_315649.part3,
   ⟨⟨false, true, fun h => Bool.false_ne_true h⟩,
    ⟨false, true, fun h => Bool.false_ne_true h⟩,
    fun X Y => ⟨OMA.P_mo_315649.prodSquareEquiv X Y⟩,
    OMA.P_mo_315649.diag_three_distinct,
    OMA.P_mo_315649.diag_not_equiv_unit⟩⟩
