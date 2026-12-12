import OMAStatements.S_mo_404256

/-!
# Proof of MathOverflow 404256 (`mo-404256`)

Complete constructive formalization (zero `Classical.choice`, depending only on
`[propext, Quot.sound]`) of the resolution of MathOverflow 404256:
1. Universal collapse of any additive category admitting a ring action, with
   `finFreeCat R'` as a concrete nontrivial counterexample.
2. Exact semiring boundary (`∀ s, 1 + s ≠ 0` on nontrivial categories) and the
   canonical exact `ℕ`-action `n ↦ (-)^{\oplus n}` on every additive category.
3. Decategorification of any semiring action to a zero-sum-free semimodule on
   isomorphism classes `IsoClass C`.
-/

namespace OMA.P_mo_404256

open OMA.S_mo_404256

universe u w

/-! ## 1. Elementary Additive Category & Biproduct Algebra -/

private theorem comp_zero {C : AddCat.{u}} {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (0 : C.Hom Y Z) = 0 := by
  have h : C.comp f (0 : C.Hom Y Z) = C.comp f 0 + C.comp f 0 := by
    calc
      C.comp f (0 : C.Hom Y Z) = C.comp f (0 + 0) := by rw [add_zero]
      _ = C.comp f 0 + C.comp f 0 := C.comp_add f 0 0
  have h2 : C.comp f (0 : C.Hom Y Z) + 0 = C.comp f 0 + C.comp f 0 := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private theorem zero_comp {C : AddCat.{u}} {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (0 : C.Hom X Y) g = 0 := by
  have h : C.comp (0 : C.Hom X Y) g = C.comp 0 g + C.comp 0 g := by
    calc
      C.comp (0 : C.Hom X Y) g = C.comp (0 + 0) g := by rw [add_zero]
      _ = C.comp 0 g + C.comp 0 g := C.add_comp 0 0 g
  have h2 : C.comp (0 : C.Hom X Y) g + 0 = C.comp 0 g + C.comp 0 g := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private def catIsoRefl (C : AddCat.{u}) (X : C.Obj) : CatIso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

private def catIsoSymm {C : AddCat.{u}} {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def catIsoTrans {C : AddCat.{u}} {X Y Z : C.Obj}
    (e₁ : CatIso C X Y) (e₂ : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp e₁.hom e₂.hom
  inv := C.comp e₂.inv e₁.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.hom e₂.inv e₁.inv, e₂.hom_inv, C.id_comp, e₁.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.inv e₁.hom e₂.hom, e₁.inv_hom, C.id_comp, e₂.inv_hom]

private def addEndoMapIso {C : AddCat.{u}} (F : AddEndo C) {X Y : C.Obj}
    (e : CatIso C X Y) : CatIso C (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

private def catIsoBiprod {C : AddCat.{u}} {X₁ Y₁ X₂ Y₂ : C.Obj}
    (e₁ : CatIso C X₁ Y₁) (e₂ : CatIso C X₂ Y₂) :
    CatIso C (C.biprodObj X₁ X₂) (C.biprodObj Y₁ Y₂) where
  hom :=
    C.comp (C.fst X₁ X₂) (C.comp e₁.hom (C.inl Y₁ Y₂)) +
    C.comp (C.snd X₁ X₂) (C.comp e₂.hom (C.inr Y₁ Y₂))
  inv :=
    C.comp (C.fst Y₁ Y₂) (C.comp e₁.inv (C.inl X₁ X₂)) +
    C.comp (C.snd Y₁ Y₂) (C.comp e₂.inv (C.inr X₁ X₂))
  hom_inv := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.inl Y₁ Y₂) (C.fst Y₁ Y₂),
        C.fst_inl, C.id_comp, ← C.comp_assoc e₁.hom e₁.inv, e₁.hom_inv, C.id_comp]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.inl Y₁ Y₂) (C.snd Y₁ Y₂),
        C.snd_inl, zero_comp, comp_zero, comp_zero]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.inr Y₁ Y₂) (C.fst Y₁ Y₂),
        C.fst_inr, zero_comp, comp_zero, comp_zero]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.inr Y₁ Y₂) (C.snd Y₁ Y₂),
        C.snd_inr, C.id_comp, ← C.comp_assoc e₂.hom e₂.inv, e₂.hom_inv, C.id_comp]
    rw [add_zero, zero_add, C.biprod_total]
  inv_hom := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.inl X₁ X₂) (C.fst X₁ X₂),
        C.fst_inl, C.id_comp, ← C.comp_assoc e₁.inv e₁.hom, e₁.inv_hom, C.id_comp]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.inl X₁ X₂) (C.snd X₁ X₂),
        C.snd_inl, zero_comp, comp_zero, comp_zero]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.inr X₁ X₂) (C.fst X₁ X₂),
        C.fst_inr, zero_comp, comp_zero, comp_zero]
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.inr X₁ X₂) (C.snd X₁ X₂),
        C.snd_inr, C.id_comp, ← C.comp_assoc e₂.inv e₂.hom, e₂.inv_hom, C.id_comp]
    rw [add_zero, zero_add, C.biprod_total]

private def biprodZeroRight (C : AddCat.{u}) (X : C.Obj) :
    CatIso C (C.biprodObj X C.zeroObj) X where
  hom := C.fst X C.zeroObj
  inv := C.inl X C.zeroObj
  hom_inv := by
    have h0 : C.snd X C.zeroObj = 0 := C.zero_to _ _
    have h := C.biprod_total X C.zeroObj
    rw [h0, zero_comp, add_zero] at h
    exact h
  inv_hom := C.fst_inl X C.zeroObj

private def biprodZeroLeft (C : AddCat.{u}) (X : C.Obj) :
    CatIso C (C.biprodObj C.zeroObj X) X where
  hom := C.snd C.zeroObj X
  inv := C.inr C.zeroObj X
  hom_inv := by
    have h0 : C.fst C.zeroObj X = 0 := C.zero_to _ _
    have h := C.biprod_total C.zeroObj X
    rw [h0, zero_comp, zero_add] at h
    exact h
  inv_hom := C.snd_inr C.zeroObj X

private def biprodComm (C : AddCat.{u}) (X Y : C.Obj) :
    CatIso C (C.biprodObj X Y) (C.biprodObj Y X) where
  hom := C.comp (C.fst X Y) (C.inr Y X) + C.comp (C.snd X Y) (C.inl Y X)
  inv := C.comp (C.fst Y X) (C.inr X Y) + C.comp (C.snd Y X) (C.inl X Y)
  hom_inv := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [C.comp_assoc, ← C.comp_assoc (C.inr Y X) (C.fst Y X), C.fst_inr, zero_comp, comp_zero]
    rw [C.comp_assoc, ← C.comp_assoc (C.inr Y X) (C.snd Y X), C.snd_inr, C.id_comp]
    rw [C.comp_assoc, ← C.comp_assoc (C.inl Y X) (C.fst Y X), C.fst_inl, C.id_comp]
    rw [C.comp_assoc, ← C.comp_assoc (C.inl Y X) (C.snd Y X), C.snd_inl, zero_comp, comp_zero]
    rw [zero_add, add_zero, C.biprod_total]
  inv_hom := by
    rw [C.add_comp, C.comp_add, C.comp_add]
    rw [C.comp_assoc, ← C.comp_assoc (C.inr X Y) (C.fst X Y), C.fst_inr, zero_comp, comp_zero]
    rw [C.comp_assoc, ← C.comp_assoc (C.inr X Y) (C.snd X Y), C.snd_inr, C.id_comp]
    rw [C.comp_assoc, ← C.comp_assoc (C.inl X Y) (C.fst X Y), C.fst_inl, C.id_comp]
    rw [C.comp_assoc, ← C.comp_assoc (C.inl X Y) (C.snd X Y), C.snd_inl, zero_comp, comp_zero]
    rw [zero_add, add_zero, C.biprod_total]

private theorem biprodHom_ext {C : AddCat.{u}} {A B D : C.Obj} {f g : C.Hom (C.biprodObj A B) D}
    (hl : C.comp (C.inl A B) f = C.comp (C.inl A B) g)
    (hr : C.comp (C.inr A B) f = C.comp (C.inr A B) g) : f = g := by
  calc
    f = C.comp (C.id (C.biprodObj A B)) f := (C.id_comp f).symm
    _ = C.comp (C.comp (C.fst A B) (C.inl A B) + C.comp (C.snd A B) (C.inr A B)) f := by
      rw [C.biprod_total]
    _ = C.comp (C.fst A B) (C.comp (C.inl A B) f) + C.comp (C.snd A B) (C.comp (C.inr A B) f) := by
      rw [C.add_comp, C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.fst A B) (C.comp (C.inl A B) g) + C.comp (C.snd A B) (C.comp (C.inr A B) g) := by
      rw [hl, hr]
    _ = C.comp (C.comp (C.fst A B) (C.inl A B) + C.comp (C.snd A B) (C.inr A B)) g := by
      rw [C.add_comp, C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.id (C.biprodObj A B)) g := by rw [C.biprod_total]
    _ = g := C.id_comp g

private def biprodAssoc (C : AddCat.{u}) (X Y Z : C.Obj) :
    CatIso C (C.biprodObj (C.biprodObj X Y) Z) (C.biprodObj X (C.biprodObj Y Z)) :=
  let h : C.Hom (C.biprodObj (C.biprodObj X Y) Z) (C.biprodObj X (C.biprodObj Y Z)) :=
    C.comp (C.fst (C.biprodObj X Y) Z) (C.comp (C.fst X Y) (C.inl X (C.biprodObj Y Z))) +
    C.comp (C.fst (C.biprodObj X Y) Z)
      (C.comp (C.snd X Y) (C.comp (C.inl Y Z) (C.inr X (C.biprodObj Y Z)))) +
    C.comp (C.snd (C.biprodObj X Y) Z) (C.comp (C.inr Y Z) (C.inr X (C.biprodObj Y Z)))
  let k : C.Hom (C.biprodObj X (C.biprodObj Y Z)) (C.biprodObj (C.biprodObj X Y) Z) :=
    C.comp (C.fst X (C.biprodObj Y Z)) (C.comp (C.inl X Y) (C.inl (C.biprodObj X Y) Z)) +
    C.comp (C.snd X (C.biprodObj Y Z))
      (C.comp (C.fst Y Z) (C.comp (C.inr X Y) (C.inl (C.biprodObj X Y) Z))) +
    C.comp (C.snd X (C.biprodObj Y Z)) (C.comp (C.snd Y Z) (C.inr (C.biprodObj X Y) Z))
  have h_inl_fst : C.comp (C.inl (C.biprodObj X Y) Z) h =
      C.comp (C.fst X Y) (C.inl X (C.biprodObj Y Z)) +
      C.comp (C.snd X Y) (C.comp (C.inl Y Z) (C.inr X (C.biprodObj Y Z))) := by
    change C.comp (C.inl (C.biprodObj X Y) Z) (_ + _ + _) = _
    rw [C.comp_add, C.comp_add]
    rw [← C.comp_assoc _ (C.fst (C.biprodObj X Y) Z), C.fst_inl, C.id_comp]
    rw [← C.comp_assoc _ (C.fst (C.biprodObj X Y) Z), C.fst_inl, C.id_comp]
    rw [← C.comp_assoc _ (C.snd (C.biprodObj X Y) Z), C.snd_inl, zero_comp, add_zero]
  have h1 : C.comp (C.inl X Y) (C.comp (C.inl (C.biprodObj X Y) Z) h) =
      C.inl X (C.biprodObj Y Z) := by
    rw [h_inl_fst, C.comp_add, ← C.comp_assoc _ (C.fst X Y), C.fst_inl, C.id_comp,
        ← C.comp_assoc _ (C.snd X Y), C.snd_inl, zero_comp, add_zero]
  have h2 : C.comp (C.inr X Y) (C.comp (C.inl (C.biprodObj X Y) Z) h) =
      C.comp (C.inl Y Z) (C.inr X (C.biprodObj Y Z)) := by
    rw [h_inl_fst, C.comp_add, ← C.comp_assoc _ (C.fst X Y), C.fst_inr, zero_comp, zero_add,
        ← C.comp_assoc _ (C.snd X Y), C.snd_inr, C.id_comp]
  have h3 : C.comp (C.inr (C.biprodObj X Y) Z) h =
      C.comp (C.inr Y Z) (C.inr X (C.biprodObj Y Z)) := by
    change C.comp (C.inr (C.biprodObj X Y) Z) (_ + _ + _) = _
    rw [C.comp_add, C.comp_add]
    rw [← C.comp_assoc _ (C.fst (C.biprodObj X Y) Z), C.fst_inr, zero_comp, zero_add]
    rw [← C.comp_assoc _ (C.fst (C.biprodObj X Y) Z), C.fst_inr, zero_comp, zero_add]
    rw [← C.comp_assoc _ (C.snd (C.biprodObj X Y) Z), C.snd_inr, C.id_comp]
  have k1 : C.comp (C.inl X (C.biprodObj Y Z)) k =
      C.comp (C.inl X Y) (C.inl (C.biprodObj X Y) Z) := by
    change C.comp (C.inl X (C.biprodObj Y Z)) (_ + _ + _) = _
    rw [C.comp_add, C.comp_add]
    rw [← C.comp_assoc _ (C.fst X (C.biprodObj Y Z)), C.fst_inl, C.id_comp]
    rw [← C.comp_assoc _ (C.snd X (C.biprodObj Y Z)), C.snd_inl, zero_comp, add_zero]
    rw [← C.comp_assoc _ (C.snd X (C.biprodObj Y Z)), C.snd_inl, zero_comp, add_zero]
  have k_inr : C.comp (C.inr X (C.biprodObj Y Z)) k =
      C.comp (C.fst Y Z) (C.comp (C.inr X Y) (C.inl (C.biprodObj X Y) Z)) +
      C.comp (C.snd Y Z) (C.inr (C.biprodObj X Y) Z) := by
    change C.comp (C.inr X (C.biprodObj Y Z)) (_ + _ + _) = _
    rw [C.comp_add, C.comp_add]
    rw [← C.comp_assoc _ (C.fst X (C.biprodObj Y Z)), C.fst_inr, zero_comp, zero_add]
    rw [← C.comp_assoc _ (C.snd X (C.biprodObj Y Z)), C.snd_inr, C.id_comp]
    rw [← C.comp_assoc _ (C.snd X (C.biprodObj Y Z)), C.snd_inr, C.id_comp]
  have k2 : C.comp (C.inl Y Z) (C.comp (C.inr X (C.biprodObj Y Z)) k) =
      C.comp (C.inr X Y) (C.inl (C.biprodObj X Y) Z) := by
    rw [k_inr, C.comp_add, ← C.comp_assoc _ (C.fst Y Z), C.fst_inl, C.id_comp,
        ← C.comp_assoc _ (C.snd Y Z), C.snd_inl, zero_comp, add_zero]
  have k3 : C.comp (C.inr Y Z) (C.comp (C.inr X (C.biprodObj Y Z)) k) =
      C.inr (C.biprodObj X Y) Z := by
    rw [k_inr, C.comp_add, ← C.comp_assoc _ (C.fst Y Z), C.fst_inr, zero_comp, zero_add,
        ← C.comp_assoc _ (C.snd Y Z), C.snd_inr, C.id_comp]
  { hom := h
    inv := k
    hom_inv := by
      apply biprodHom_ext
      · apply biprodHom_ext
        · calc
            C.comp (C.inl X Y) (C.comp (C.inl (C.biprodObj X Y) Z) (C.comp h k))
                = C.comp (C.comp (C.inl X Y) (C.comp (C.inl (C.biprodObj X Y) Z) h)) k := by
                  rw [← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (C.inl X Y)]
            _ = C.comp (C.inl X (C.biprodObj Y Z)) k := by rw [h1]
            _ = C.comp (C.inl X Y) (C.inl (C.biprodObj X Y) Z) := k1
            _ = C.comp (C.inl X Y) (C.comp (C.inl (C.biprodObj X Y) Z)
                  (C.id (C.biprodObj (C.biprodObj X Y) Z))) := by rw [C.comp_id]
        · calc
            C.comp (C.inr X Y) (C.comp (C.inl (C.biprodObj X Y) Z) (C.comp h k))
                = C.comp (C.comp (C.inr X Y) (C.comp (C.inl (C.biprodObj X Y) Z) h)) k := by
                  rw [← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (C.inr X Y)]
            _ = C.comp (C.comp (C.inl Y Z) (C.inr X (C.biprodObj Y Z))) k := by rw [h2]
            _ = C.comp (C.inl Y Z) (C.comp (C.inr X (C.biprodObj Y Z)) k) := C.comp_assoc _ _ _
            _ = C.comp (C.inr X Y) (C.inl (C.biprodObj X Y) Z) := k2
            _ = C.comp (C.inr X Y) (C.comp (C.inl (C.biprodObj X Y) Z)
                  (C.id (C.biprodObj (C.biprodObj X Y) Z))) := by rw [C.comp_id]
      · calc
          C.comp (C.inr (C.biprodObj X Y) Z) (C.comp h k)
              = C.comp (C.comp (C.inr (C.biprodObj X Y) Z) h) k := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp (C.inr Y Z) (C.inr X (C.biprodObj Y Z))) k := by rw [h3]
          _ = C.comp (C.inr Y Z) (C.comp (C.inr X (C.biprodObj Y Z)) k) := C.comp_assoc _ _ _
          _ = C.inr (C.biprodObj X Y) Z := k3
          _ = C.comp (C.inr (C.biprodObj X Y) Z)
                (C.id (C.biprodObj (C.biprodObj X Y) Z)) := (C.comp_id _).symm
    inv_hom := by
      apply biprodHom_ext
      · calc
          C.comp (C.inl X (C.biprodObj Y Z)) (C.comp k h)
              = C.comp (C.comp (C.inl X (C.biprodObj Y Z)) k) h := (C.comp_assoc _ _ _).symm
          _ = C.comp (C.comp (C.inl X Y) (C.inl (C.biprodObj X Y) Z)) h := by rw [k1]
          _ = C.comp (C.inl X Y) (C.comp (C.inl (C.biprodObj X Y) Z) h) := C.comp_assoc _ _ _
          _ = C.inl X (C.biprodObj Y Z) := h1
          _ = C.comp (C.inl X (C.biprodObj Y Z))
                (C.id (C.biprodObj X (C.biprodObj Y Z))) := (C.comp_id _).symm
      · apply biprodHom_ext
        · calc
            C.comp (C.inl Y Z) (C.comp (C.inr X (C.biprodObj Y Z)) (C.comp k h))
                = C.comp (C.comp (C.inl Y Z) (C.comp (C.inr X (C.biprodObj Y Z)) k)) h := by
                  rw [← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (C.inl Y Z)]
            _ = C.comp (C.comp (C.inr X Y) (C.inl (C.biprodObj X Y) Z)) h := by rw [k2]
            _ = C.comp (C.inr X Y) (C.comp (C.inl (C.biprodObj X Y) Z) h) := C.comp_assoc _ _ _
            _ = C.comp (C.inl Y Z) (C.inr X (C.biprodObj Y Z)) := h2
            _ = C.comp (C.inl Y Z) (C.comp (C.inr X (C.biprodObj Y Z))
                  (C.id (C.biprodObj X (C.biprodObj Y Z)))) := by rw [C.comp_id]
        · calc
            C.comp (C.inr Y Z) (C.comp (C.inr X (C.biprodObj Y Z)) (C.comp k h))
                = C.comp (C.comp (C.inr Y Z) (C.comp (C.inr X (C.biprodObj Y Z)) k)) h := by
                  rw [← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (C.inr Y Z)]
            _ = C.comp (C.inr (C.biprodObj X Y) Z) h := by rw [k3]
            _ = C.comp (C.inr Y Z) (C.inr X (C.biprodObj Y Z)) := h3
            _ = C.comp (C.inr Y Z) (C.comp (C.inr X (C.biprodObj Y Z))
                  (C.id (C.biprodObj X (C.biprodObj Y Z)))) := by rw [C.comp_id] }

/-! ## 2. Biproduct Zero Collapse & Semiring Boundary -/

private theorem biprodZeroCollapse {C : AddCat.{u}} {X Y : C.Obj}
    (e : CatIso C (C.biprodObj X Y) C.zeroObj) :
    C.id X = 0 ∧ Nonempty (CatIso C X C.zeroObj) := by
  have hidBiprod : C.id (C.biprodObj X Y) = 0 := by
    have h0 : e.hom = 0 := C.zero_to _ _
    calc
      C.id (C.biprodObj X Y) = C.comp e.hom e.inv := e.hom_inv.symm
      _ = C.comp 0 e.inv := by rw [h0]
      _ = 0 := zero_comp e.inv
  have hidX : C.id X = 0 := by
    calc
      C.id X = C.comp (C.inl X Y) (C.fst X Y) := (C.fst_inl X Y).symm
      _ = C.comp (C.inl X Y) (C.comp (C.id (C.biprodObj X Y)) (C.fst X Y)) := by
        rw [C.id_comp]
      _ = C.comp (C.inl X Y) (C.comp 0 (C.fst X Y)) := by rw [hidBiprod]
      _ = 0 := by rw [zero_comp, comp_zero]
  refine ⟨hidX, ⟨{
    hom := 0
    inv := 0
    hom_inv := by rw [comp_zero, hidX]
    inv_hom := by rw [comp_zero]; exact (C.zero_to _ _).symm
  }⟩⟩

private theorem collapseOfOneAddEqZero {S : Type w} [Semiring S] {C : AddCat.{u}}
    (hact : SemiringCatAction S C) (s : S) (hs : (1 : S) + s = 0) (X : C.Obj) :
    C.id X = 0 ∧ Nonempty (CatIso C X C.zeroObj) := by
  rcases hact.one_act X with ⟨e1⟩
  rcases hact.zero_act X with ⟨e0⟩
  rcases hact.add_act 1 s X with ⟨ea⟩
  have e0' : CatIso C ((hact.act ((1 : S) + s)).obj X) C.zeroObj := by
    rw [hs]; exact e0
  have eBiprod : CatIso C (C.biprodObj X ((hact.act s).obj X)) C.zeroObj :=
    catIsoTrans (catIsoBiprod (catIsoSymm e1) (catIsoRefl C _))
      (catIsoTrans (catIsoSymm ea) e0')
  exact biprodZeroCollapse eBiprod

private theorem finFreeCatNontrivial (R' : Type u) [Ring R'] [Nontrivial R'] :
    IsNontrivialCat (finFreeCat R') := by
  refine ⟨⟨1⟩, fun h => ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  change (if (0 : Fin 1) = 0 then (1 : R') else 0) = (0 : R') at h00
  rw [if_pos rfl] at h00
  rcases ‹Nontrivial R'›.exists_pair_ne with ⟨a, b, hab⟩
  exact hab (by
    have h10 : (1 : R') = 0 := h00
    calc
      a = a * 1 := (mul_one a).symm
      _ = a * 0 := by rw [h10]
      _ = 0 := mul_zero a
      _ = b * 0 := (mul_zero b).symm
      _ = b * 1 := by rw [h10]
      _ = b := mul_one b)

/-! ## 3. Canonical Exact ℕ-Action on Any Additive Category -/

private def zeroEndo (C : AddCat.{u}) : AddEndo C where
  obj _ := C.zeroObj
  map _ := 0
  map_id _ := (C.zero_to _ _).symm
  map_comp _ _ := (comp_zero (0 : C.Hom C.zeroObj C.zeroObj)).symm
  map_add _ _ := (add_zero (0 : C.Hom C.zeroObj C.zeroObj)).symm

private def idEndo (C : AddCat.{u}) : AddEndo C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

private def biprodEndo {C : AddCat.{u}} (F G : AddEndo C) : AddEndo C where
  obj X := C.biprodObj (F.obj X) (G.obj X)
  map {X Y} f :=
    C.comp (C.fst (F.obj X) (G.obj X)) (C.comp (F.map f) (C.inl (F.obj Y) (G.obj Y))) +
    C.comp (C.snd (F.obj X) (G.obj X)) (C.comp (G.map f) (C.inr (F.obj Y) (G.obj Y)))
  map_id X := by
    rw [F.map_id, G.map_id, C.id_comp, C.id_comp, C.biprod_total]
  map_comp {X Y Z} f g := by
    rw [F.map_comp, G.map_comp]
    rw [C.add_comp, C.comp_add, C.comp_add]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.inl (F.obj Y) (G.obj Y)) (C.fst (F.obj Y) (G.obj Y)),
        C.fst_inl, C.id_comp]
    rw [← C.comp_assoc (C.inl (F.obj Y) (G.obj Y)) (C.snd (F.obj Y) (G.obj Y)),
        C.snd_inl, zero_comp, comp_zero, comp_zero]
    rw [← C.comp_assoc (C.inr (F.obj Y) (G.obj Y)) (C.fst (F.obj Y) (G.obj Y)),
        C.fst_inr, zero_comp, comp_zero, comp_zero]
    rw [← C.comp_assoc (C.inr (F.obj Y) (G.obj Y)) (C.snd (F.obj Y) (G.obj Y)),
        C.snd_inr, C.id_comp]
    rw [add_zero, zero_add]
  map_add {X Y} f g := by
    rw [F.map_add, G.map_add, C.add_comp, C.add_comp, C.comp_add, C.comp_add]
    rw [add_assoc (C.comp (C.fst (F.obj X) (G.obj X)) (C.comp (F.map f) (C.inl (F.obj Y) (G.obj Y)))),
        ← add_assoc (C.comp (C.fst (F.obj X) (G.obj X)) (C.comp (F.map g) (C.inl (F.obj Y) (G.obj Y)))),
        add_comm (C.comp (C.fst (F.obj X) (G.obj X)) (C.comp (F.map g) (C.inl (F.obj Y) (G.obj Y))))
          (C.comp (C.snd (F.obj X) (G.obj X)) (C.comp (G.map f) (C.inr (F.obj Y) (G.obj Y)))),
        add_assoc, ← add_assoc]

private theorem zeroEndo_exact (C : AddCat.{u}) : (zeroEndo C).IsExact := by
  intro Y E X _
  refine ⟨{
    i := 0
    p := 0
    exact := comp_zero 0
    mono_i := fun f _ => ⟨0, (comp_zero 0).trans (C.zero_to _ _).symm, fun g' _ => C.zero_to _ _⟩
    epi_p := fun f _ => ⟨0, (comp_zero 0).trans (C.zero_from _ _).symm, fun g' _ => C.zero_from _ _⟩
  }, rfl, rfl⟩

private theorem idEndo_exact (C : AddCat.{u}) : (idEndo C).IsExact := by
  intro Y E X s
  exact ⟨s, rfl, rfl⟩

private theorem biprodEndo_exact {C : AddCat.{u}} {F G : AddEndo C}
    (hF : F.IsExact) (hG : G.IsExact) : (biprodEndo F G).IsExact := by
  intro Y E X s
  rcases hF s with ⟨sF, hsFi, hsFp⟩
  rcases hG s with ⟨sG, hsGi, hsGp⟩
  let bmap {A B : C.Obj} (h : C.Hom A B) :
      C.Hom (C.biprodObj (F.obj A) (G.obj A)) (C.biprodObj (F.obj B) (G.obj B)) :=
    (biprodEndo F G).map h
  have hfst_map : ∀ {A B : C.Obj} (h : C.Hom A B),
      C.comp (bmap h) (C.fst (F.obj B) (G.obj B)) =
        C.comp (C.fst (F.obj A) (G.obj A)) (F.map h) := by
    intro A B h
    change C.comp (_ + _) (C.fst (F.obj B) (G.obj B)) = _
    rw [C.add_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
        C.fst_inl, C.comp_id, C.fst_inr, comp_zero, comp_zero, add_zero]
  have hsnd_map : ∀ {A B : C.Obj} (h : C.Hom A B),
      C.comp (bmap h) (C.snd (F.obj B) (G.obj B)) =
        C.comp (C.snd (F.obj A) (G.obj A)) (G.map h) := by
    intro A B h
    change C.comp (_ + _) (C.snd (F.obj B) (G.obj B)) = _
    rw [C.add_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
        C.snd_inl, comp_zero, comp_zero, C.snd_inr, C.comp_id, zero_add]
  have hmap_inl : ∀ {A B : C.Obj} (h : C.Hom A B),
      C.comp (C.inl (F.obj A) (G.obj A)) (bmap h) =
        C.comp (F.map h) (C.inl (F.obj B) (G.obj B)) := by
    intro A B h
    change C.comp (C.inl (F.obj A) (G.obj A)) (_ + _) = _
    rw [C.comp_add, ← C.comp_assoc _ (C.fst (F.obj A) (G.obj A)),
        ← C.comp_assoc _ (C.snd (F.obj A) (G.obj A)), C.fst_inl, C.id_comp,
        C.snd_inl, zero_comp, add_zero]
  have hmap_inr : ∀ {A B : C.Obj} (h : C.Hom A B),
      C.comp (C.inr (F.obj A) (G.obj A)) (bmap h) =
        C.comp (G.map h) (C.inr (F.obj B) (G.obj B)) := by
    intro A B h
    change C.comp (C.inr (F.obj A) (G.obj A)) (_ + _) = _
    rw [C.comp_add, ← C.comp_assoc _ (C.fst (F.obj A) (G.obj A)),
        ← C.comp_assoc _ (C.snd (F.obj A) (G.obj A)), C.fst_inr, zero_comp,
        C.snd_inr, C.id_comp, zero_add]
  refine ⟨{
    i := (biprodEndo F G).map s.i
    p := (biprodEndo F G).map s.p
    exact := by
      rw [← (biprodEndo F G).map_comp, s.exact]
      have h0 := (biprodEndo F G).map_add (0 : C.Hom Y X) 0
      rw [add_zero] at h0
      have h0' : (biprodEndo F G).map (0 : C.Hom Y X) + 0 =
          (biprodEndo F G).map 0 + (biprodEndo F G).map 0 := by
        rw [add_zero]; exact h0
      exact (add_left_cancel h0').symm
    mono_i := fun {Z} f hfp => by
      change C.Hom Z (C.biprodObj (F.obj E) (G.obj E)) at f
      change C.comp f (bmap s.p) = 0 at hfp
      have hfF : C.comp (C.comp f (C.fst (F.obj E) (G.obj E))) sF.p = 0 := by
        rw [hsFp, C.comp_assoc, ← hfst_map s.p, ← C.comp_assoc, hfp, zero_comp]
      have hfG : C.comp (C.comp f (C.snd (F.obj E) (G.obj E))) sG.p = 0 := by
        rw [hsGp, C.comp_assoc, ← hsnd_map s.p, ← C.comp_assoc, hfp, zero_comp]
      rcases sF.mono_i _ hfF with ⟨gF, hgF_eq, hgF_uniq⟩
      rcases sG.mono_i _ hfG with ⟨gG, hgG_eq, hgG_uniq⟩
      refine ⟨C.comp gF (C.inl (F.obj Y) (G.obj Y)) +
          C.comp gG (C.inr (F.obj Y) (G.obj Y)), ?_, ?_⟩
      · change C.comp (C.comp gF (C.inl (F.obj Y) (G.obj Y)) +
            C.comp gG (C.inr (F.obj Y) (G.obj Y))) (bmap s.i) = f
        rw [C.add_comp, C.comp_assoc, C.comp_assoc, hmap_inl, hmap_inr,
            ← C.comp_assoc gF, ← hsFi, hgF_eq,
            ← C.comp_assoc gG, ← hsGi, hgG_eq,
            C.comp_assoc, C.comp_assoc, ← C.comp_add, C.biprod_total, C.comp_id]
      · intro g' hg'
        change C.Hom Z (C.biprodObj (F.obj Y) (G.obj Y)) at g'
        change C.comp g' (bmap s.i) = f at hg'
        have hF' : C.comp (C.comp g' (C.fst (F.obj Y) (G.obj Y))) sF.i =
            C.comp f (C.fst (F.obj E) (G.obj E)) := by
          rw [hsFi, C.comp_assoc, ← hfst_map s.i, ← C.comp_assoc, hg']
        have hG' : C.comp (C.comp g' (C.snd (F.obj Y) (G.obj Y))) sG.i =
            C.comp f (C.snd (F.obj E) (G.obj E)) := by
          rw [hsGi, C.comp_assoc, ← hsnd_map s.i, ← C.comp_assoc, hg']
        rw [← C.comp_id g', ← C.biprod_total (F.obj Y) (G.obj Y), C.comp_add,
            ← C.comp_assoc, ← C.comp_assoc, hgF_uniq _ hF', hgG_uniq _ hG']
    epi_p := fun {Z} f hif => by
      change C.Hom (C.biprodObj (F.obj E) (G.obj E)) Z at f
      change C.comp (bmap s.i) f = 0 at hif
      have hfF : C.comp sF.i (C.comp (C.inl (F.obj E) (G.obj E)) f) = 0 := by
        rw [hsFi, ← C.comp_assoc, ← hmap_inl s.i, C.comp_assoc, hif, comp_zero]
      have hfG : C.comp sG.i (C.comp (C.inr (F.obj E) (G.obj E)) f) = 0 := by
        rw [hsGi, ← C.comp_assoc, ← hmap_inr s.i, C.comp_assoc, hif, comp_zero]
      rcases sF.epi_p _ hfF with ⟨gF, hgF_eq, hgF_uniq⟩
      rcases sG.epi_p _ hfG with ⟨gG, hgG_eq, hgG_uniq⟩
      refine ⟨C.comp (C.fst (F.obj X) (G.obj X)) gF +
          C.comp (C.snd (F.obj X) (G.obj X)) gG, ?_, ?_⟩
      · change C.comp (bmap s.p) (C.comp (C.fst (F.obj X) (G.obj X)) gF +
            C.comp (C.snd (F.obj X) (G.obj X)) gG) = f
        rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc, hfst_map, hsnd_map,
            C.comp_assoc (C.fst _ _), ← hsFp, hgF_eq,
            C.comp_assoc (C.snd _ _), ← hsGp, hgG_eq,
            ← C.comp_assoc, ← C.comp_assoc, ← C.add_comp, C.biprod_total, C.id_comp]
      · intro g' hg'
        change C.Hom (C.biprodObj (F.obj X) (G.obj X)) Z at g'
        change C.comp (bmap s.p) g' = f at hg'
        have hF' : C.comp sF.p (C.comp (C.inl (F.obj X) (G.obj X)) g') =
            C.comp (C.inl (F.obj E) (G.obj E)) f := by
          rw [hsFp, ← C.comp_assoc, ← hmap_inl s.p, C.comp_assoc, hg']
        have hG' : C.comp sG.p (C.comp (C.inr (F.obj X) (G.obj X)) g') =
            C.comp (C.inr (F.obj E) (G.obj E)) f := by
          rw [hsGp, ← C.comp_assoc, ← hmap_inr s.p, C.comp_assoc, hg']
        rw [← C.id_comp g', ← C.biprod_total (F.obj X) (G.obj X), C.add_comp,
            C.comp_assoc, C.comp_assoc, hgF_uniq _ hF', hgG_uniq _ hG']
  }, rfl, rfl⟩

private def natEndo (C : AddCat.{u}) : Nat → AddEndo C
  | 0 => zeroEndo C
  | n + 1 => biprodEndo (natEndo C n) (idEndo C)

private theorem natEndo_exact (C : AddCat.{u}) : (n : Nat) → (natEndo C n).IsExact
  | 0 => zeroEndo_exact C
  | n + 1 => biprodEndo_exact (natEndo_exact C n) (idEndo_exact C)

private def natEndoBiprod (C : AddCat.{u}) (n : Nat) (X Y : C.Obj) :
    CatIso C ((natEndo C n).obj (C.biprodObj X Y))
      (C.biprodObj ((natEndo C n).obj X) ((natEndo C n).obj Y)) :=
  match n with
  | 0 => catIsoSymm (biprodZeroLeft C C.zeroObj)
  | n + 1 =>
    let ih := natEndoBiprod C n X Y
    let step1 : CatIso C (C.biprodObj ((natEndo C n).obj (C.biprodObj X Y)) (C.biprodObj X Y))
        (C.biprodObj (C.biprodObj ((natEndo C n).obj X) ((natEndo C n).obj Y)) (C.biprodObj X Y)) :=
      catIsoBiprod ih (catIsoRefl C _)
    let step2 : CatIso C
        (C.biprodObj (C.biprodObj ((natEndo C n).obj X) ((natEndo C n).obj Y)) (C.biprodObj X Y))
        (C.biprodObj ((natEndo C n).obj X) (C.biprodObj ((natEndo C n).obj Y) (C.biprodObj X Y))) :=
      biprodAssoc C _ _ _
    let step3 : CatIso C
        (C.biprodObj ((natEndo C n).obj X) (C.biprodObj ((natEndo C n).obj Y) (C.biprodObj X Y)))
        (C.biprodObj ((natEndo C n).obj X) (C.biprodObj (C.biprodObj ((natEndo C n).obj Y) X) Y)) :=
      catIsoBiprod (catIsoRefl C _) (catIsoSymm (biprodAssoc C _ _ _))
    let step4 : CatIso C
        (C.biprodObj ((natEndo C n).obj X) (C.biprodObj (C.biprodObj ((natEndo C n).obj Y) X) Y))
        (C.biprodObj ((natEndo C n).obj X) (C.biprodObj (C.biprodObj X ((natEndo C n).obj Y)) Y)) :=
      catIsoBiprod (catIsoRefl C _) (catIsoBiprod (biprodComm C _ _) (catIsoRefl C _))
    let step5 : CatIso C
        (C.biprodObj ((natEndo C n).obj X) (C.biprodObj (C.biprodObj X ((natEndo C n).obj Y)) Y))
        (C.biprodObj ((natEndo C n).obj X) (C.biprodObj X (C.biprodObj ((natEndo C n).obj Y) Y))) :=
      catIsoBiprod (catIsoRefl C _) (biprodAssoc C _ _ _)
    let step6 : CatIso C
        (C.biprodObj ((natEndo C n).obj X) (C.biprodObj X (C.biprodObj ((natEndo C n).obj Y) Y)))
        (C.biprodObj (C.biprodObj ((natEndo C n).obj X) X) (C.biprodObj ((natEndo C n).obj Y) Y)) :=
      catIsoSymm (biprodAssoc C _ _ _)
    catIsoTrans step1 (catIsoTrans step2 (catIsoTrans step3 (catIsoTrans step4 (catIsoTrans step5 step6))))

private def natEndoAdd (C : AddCat.{u}) (m n : Nat) (X : C.Obj) :
    CatIso C ((natEndo C (m + n)).obj X)
      (C.biprodObj ((natEndo C m).obj X) ((natEndo C n).obj X)) :=
  match n with
  | 0 => catIsoSymm (biprodZeroRight C ((natEndo C m).obj X))
  | n + 1 =>
    let ih := natEndoAdd C m n X
    catIsoTrans (catIsoBiprod ih (catIsoRefl C X)) (biprodAssoc C _ _ _)

private def natEndoMul (C : AddCat.{u}) (m n : Nat) (X : C.Obj) :
    CatIso C ((natEndo C (m * n)).obj X) ((natEndo C m).obj ((natEndo C n).obj X)) :=
  match m with
  | 0 => by rw [Nat.zero_mul]; exact catIsoRefl C C.zeroObj
  | m + 1 => by
    rw [Nat.succ_mul]
    exact catIsoTrans (natEndoAdd C (m * n) n X)
      (catIsoBiprod (natEndoMul C m n X) (catIsoRefl C ((natEndo C n).obj X)))

private def natCatAction (C : AddCat.{u}) : SemiringCatAction Nat C where
  act := natEndo C
  act_exact := natEndo_exact C
  act_biprod := fun r X Y => ⟨natEndoBiprod C r X Y⟩
  add_act := fun r s X => ⟨natEndoAdd C r s X⟩
  mul_act := fun r s X => ⟨natEndoMul C r s X⟩
  one_act := fun X => ⟨biprodZeroLeft C X⟩
  zero_act := fun _ => ⟨catIsoRefl C C.zeroObj⟩

/-! ## 4. Decategorification: `SemimoduleData S (IsoClass C)` -/

private def isoClassSemimodule {S : Type w} [Semiring S] {C : AddCat.{u}}
    (hact : SemiringCatAction S C) : SemimoduleData S (IsoClass C) :=
  let zero : IsoClass C := Quot.mk (IsoRel C) C.zeroObj
  let add : IsoClass C → IsoClass C → IsoClass C :=
    Quot.lift
      (fun X => Quot.lift (fun Y => Quot.mk (IsoRel C) (C.biprodObj X Y))
        (fun _ _ ⟨e⟩ => Quot.sound ⟨catIsoBiprod (catIsoRefl C X) e⟩))
      (fun _ _ ⟨e⟩ => funext fun y => Quot.inductionOn y fun Y =>
        Quot.sound ⟨catIsoBiprod e (catIsoRefl C Y)⟩)
  let smul (r : S) : IsoClass C → IsoClass C :=
    Quot.lift (fun X => Quot.mk (IsoRel C) ((hact.act r).obj X))
      (fun _ _ ⟨e⟩ => Quot.sound ⟨addEndoMapIso (hact.act r) e⟩)
  { zero := zero
    add := add
    smul := smul
    add_assoc := fun x y z =>
      Quot.inductionOn x fun X =>
        Quot.inductionOn y fun Y =>
          Quot.inductionOn z fun Z => Quot.sound ⟨biprodAssoc C X Y Z⟩
    zero_add := fun x => Quot.inductionOn x fun X => Quot.sound ⟨biprodZeroLeft C X⟩
    add_zero := fun x => Quot.inductionOn x fun X => Quot.sound ⟨biprodZeroRight C X⟩
    add_comm := fun x y =>
      Quot.inductionOn x fun X =>
        Quot.inductionOn y fun Y => Quot.sound ⟨biprodComm C X Y⟩
    smul_add := fun r x y =>
      Quot.inductionOn x fun X =>
        Quot.inductionOn y fun Y => Quot.sound (hact.act_biprod r X Y)
    add_smul := fun r s x =>
      Quot.inductionOn x fun X => Quot.sound (hact.add_act r s X)
    mul_smul := fun r s x =>
      Quot.inductionOn x fun X => Quot.sound (hact.mul_act r s X)
    one_smul := fun x => Quot.inductionOn x fun X => Quot.sound (hact.one_act X)
    zero_smul := fun x => Quot.inductionOn x fun X => Quot.sound (hact.zero_act X)
    zero_sum_free := fun x y =>
      Quot.inductionOn x fun X =>
        Quot.inductionOn y fun Y => fun h => by
          let isZeroProp : IsoClass C → Prop :=
            Quot.lift (fun Z => Nonempty (CatIso C Z C.zeroObj))
              (fun _ _ ⟨e⟩ => propext
                ⟨fun ⟨hz⟩ => ⟨catIsoTrans (catIsoSymm e) hz⟩,
                 fun ⟨hz⟩ => ⟨catIsoTrans e hz⟩⟩)
          change Quot.mk (IsoRel C) (C.biprodObj X Y) = Quot.mk (IsoRel C) C.zeroObj at h
          have hBiprodZero : isZeroProp (Quot.mk (IsoRel C) (C.biprodObj X Y)) :=
            h ▸ (⟨catIsoRefl C C.zeroObj⟩ : isZeroProp (Quot.mk (IsoRel C) C.zeroObj))
          rcases hBiprodZero with ⟨eXY⟩
          have hXZero := (biprodZeroCollapse eXY).2
          have hYZero := (biprodZeroCollapse (catIsoTrans (biprodComm C Y X) eXY)).2
          exact ⟨Quot.sound hXZero, Quot.sound hYZero⟩ }

end OMA.P_mo_404256

theorem OMA.solution : type_of% @OMA.S_mo_404256.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C hact X
    exact OMA.P_mo_404256.collapseOfOneAddEqZero hact (-1 : R) (add_neg_cancel 1) X
  · intro R _ R' _ _ hact
    rcases OMA.P_mo_404256.finFreeCatNontrivial R' with ⟨X, hne⟩
    exact hne (OMA.P_mo_404256.collapseOfOneAddEqZero hact (-1 : R) (add_neg_cancel 1) X).1
  · intro S _ C hnt hact s hs
    rcases hnt with ⟨X, hne⟩
    exact hne (OMA.P_mo_404256.collapseOfOneAddEqZero hact s hs X).1
  · intro C
    exact ⟨OMA.P_mo_404256.natCatAction C⟩
  · intro R' _ _
    exact ⟨OMA.P_mo_404256.finFreeCatNontrivial R', ⟨OMA.P_mo_404256.natCatAction _⟩⟩
  · intro S _ C hact
    refine ⟨OMA.P_mo_404256.isoClassSemimodule hact, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
