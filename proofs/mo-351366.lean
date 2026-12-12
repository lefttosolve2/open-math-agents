import OMAStatements.S_mo_351366

/-!
# Proof of MO-351366: Morphisms of hammocks in the simplicial localization

Completely constructive proof establishing all four parts of `OMA.S_mo_351366.main`.
-/

namespace OMA.P_mo_351366

open OMA.S_mo_351366

/-! ## Section 1: Outer-`W` zig-zags under 2-out-of-3 -/

theorem isDK_bwd_right {R : RelCat} (h23 : HasTwoOutOfThree R) :
    ∀ (q : Nat) {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R (List.replicate q .bwd) X₁ Y}
      {z₂ : ZigZag R (List.replicate q .bwd) X₂ Y}
      (α : HammockMorFrom R αX z₁ z₂),
      R.W αX ∧ IsDKHammock α
  | 0, _, _, _, _, _, _, .nil Y => ⟨R.w_id Y, trivial⟩
  | q + 1, _, _, _, _, .consBwd w₁ hw₁ r₁, .consBwd w₂ hw₂ r₂, .consBwd αM hsq rest => by
    have ⟨hM, hrest⟩ := isDK_bwd_right h23 q rest
    have hcomp : R.W (R.cat.comp w₂ αM) := R.w_comp hM hw₂
    rw [← hsq] at hcomp
    exact ⟨(h23 w₁ _).1 hw₁ hcomp, hM, hrest⟩

theorem isDK_outerBwd_from {R : RelCat} (h23 : HasTwoOutOfThree R) :
    ∀ (p q : Nat) {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R (outerBwdShape p q) X₁ Y}
      {z₂ : ZigZag R (outerBwdShape p q) X₂ Y}
      (α : HammockMorFrom R αX z₁ z₂),
      R.W αX → IsDKHammock α
  | 0, q, _, _, _, _, .consFwd _ _, .consFwd _ _, .consFwd _ _ rest, _ =>
    isDK_bwd_right h23 q rest
  | p + 1, q, _, _, _, _, .consBwd w₁ hw₁ r₁, .consBwd w₂ hw₂ r₂, .consBwd αM hsq rest, hX => by
    have hcomp : R.W (R.cat.comp _ w₁) := R.w_comp hw₁ hX
    rw [hsq] at hcomp
    have hM : R.W αM := (h23 αM w₂).2 hw₂ hcomp
    exact ⟨hM, isDK_outerBwd_from h23 p q rest hM⟩

theorem outerBwd_part1 (R : RelCat) (h23 : HasTwoOutOfThree R)
    (p q : Nat) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R (outerBwdShape p q) X Y) :
    (∀ α : RelaxedHammockMor z₁ z₂, IsDKHammock α) ∧
    Function.Bijective (Subtype.val : DKHammockMor z₁ z₂ → RelaxedHammockMor z₁ z₂) ∧
    (RelaxedConnected z₁ z₂ ↔ DKConnected z₁ z₂) := by
  have hall : ∀ {u v : ZigZag R (outerBwdShape p q) X Y} (α : RelaxedHammockMor u v),
      IsDKHammock α :=
    fun α => isDK_outerBwd_from h23 p q α (R.w_id X)
  refine ⟨hall, ⟨fun _ _ h => Subtype.ext h, fun α => ⟨⟨α, hall α⟩, rfl⟩⟩, ?_, ?_⟩
  · intro h
    induction h with
    | refl z => exact DKConnected.refl z
    | step α => exact DKConnected.step ⟨α, hall α⟩
    | symm _ ih => exact DKConnected.symm ih
    | trans _ _ ih₁ ih₂ => exact DKConnected.trans ih₁ ih₂
  · intro h
    induction h with
    | refl z => exact RelaxedConnected.refl z
    | step α => exact RelaxedConnected.step α.1
    | symm _ ih => exact RelaxedConnected.symm ih
    | trans _ _ ih₁ ih₂ => exact RelaxedConnected.trans ih₁ ih₂

/-! ## Section 2: Localization invariance of relaxed hammock morphisms -/

theorem evalZigZag_hammock {R : RelCat} {D : SmallCat} (F : LocalizingFunctor R D) :
    ∀ {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y},
      HammockMorFrom R αX z₁ z₂ →
      D.comp (evalZigZag F z₂) (F.map αX) = evalZigZag F z₁
  | _, _, _, _, _, _, _, .nil Y => by
    simp only [evalZigZag, F.map_id, D.id_comp]
  | _, _, _, _, αX, .consFwd f₁ r₁, .consFwd f₂ r₂, .consFwd αM hsq rest => by
    have ih := evalZigZag_hammock F rest
    simp only [evalZigZag]
    rw [D.comp_assoc, ← F.map_comp, ← hsq, F.map_comp, ← D.comp_assoc, ih]
  | _, _, _, _, αX, .consBwd w₁ hw₁ r₁, .consBwd w₂ hw₂ r₂, .consBwd αM hsq rest => by
    have ih := evalZigZag_hammock F rest
    have hmap : D.comp (F.map αX) (F.map w₁) = D.comp (F.map w₂) (F.map αM) := by
      rw [← F.map_comp, hsq, F.map_comp]
    have hinv : D.comp (F.invW hw₂).inv (F.map αX) = D.comp (F.map αM) (F.invW hw₁).inv := by
      calc D.comp (F.invW hw₂).inv (F.map αX)
          = D.comp (D.comp (F.invW hw₂).inv (F.map αX)) (D.id _) := (D.comp_id _).symm
        _ = D.comp (D.comp (F.invW hw₂).inv (F.map αX)) (D.comp (F.map w₁) (F.invW hw₁).inv) := by
          rw [(F.invW hw₁).right_inv]
        _ = D.comp (D.comp (F.invW hw₂).inv (D.comp (F.map αX) (F.map w₁))) (F.invW hw₁).inv := by
          rw [D.comp_assoc, ← D.comp_assoc (F.map αX), ← D.comp_assoc]
        _ = D.comp (D.comp (F.invW hw₂).inv (D.comp (F.map w₂) (F.map αM))) (F.invW hw₁).inv := by
          rw [hmap]
        _ = D.comp (D.comp (D.comp (F.invW hw₂).inv (F.map w₂)) (F.map αM)) (F.invW hw₁).inv := by
          rw [← D.comp_assoc (F.invW hw₂).inv]
        _ = D.comp (F.map αM) (F.invW hw₁).inv := by
          rw [(F.invW hw₂).left_inv, D.id_comp]
    simp only [evalZigZag]
    rw [D.comp_assoc, hinv, ← D.comp_assoc, ih]

theorem evalZigZag_relaxedConnected (R : RelCat) (s : List Dir) (X Y : R.cat.Obj)
    (z₁ z₂ : ZigZag R s X Y) (h : RelaxedConnected z₁ z₂)
    (D : SmallCat) (F : LocalizingFunctor R D) :
    evalZigZag F z₁ = evalZigZag F z₂ := by
  induction h with
  | refl _ => rfl
  | step α =>
    have he := evalZigZag_hammock F α
    rw [F.map_id, D.comp_id] at he
    exact he.symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Section 3: Wide zig-zag counterexample in a homotopical category -/

structure PosetHom4 (i j : Fin 4) : Type 0 where
  le : i.val ≤ j.val

theorem posetHom4_eq {i j : Fin 4} (f g : PosetHom4 i j) : f = g := by
  cases f; cases g; rfl

def posetCat4 : SmallCat where
  Obj := Fin 4
  Hom := PosetHom4
  id i := ⟨Nat.le_refl i.val⟩
  comp g f := ⟨Nat.le_trans f.le g.le⟩
  id_comp _ := posetHom4_eq _ _
  comp_id _ := posetHom4_eq _ _
  comp_assoc _ _ _ := posetHom4_eq _ _

def wideRelCat : RelCat where
  cat := posetCat4
  W {i j} _ := i = j
  w_id _ := rfl
  w_comp h₁ h₂ := h₁.trans h₂

theorem wideRelCat_twoOutOfThree : HasTwoOutOfThree wideRelCat := by
  intro X Y Z f g
  exact ⟨fun h₁ h₂ => h₁.symm.trans h₂, fun h₁ h₂ => h₂.trans h₁.symm⟩

def wideZ₁ : ZigZag wideRelCat [.fwd, .bwd, .fwd] ⟨0, by decide⟩ ⟨3, by decide⟩ :=
  ZigZag.consFwd (R := wideRelCat) (Y := (⟨1, by decide⟩ : Fin 4)) (PosetHom4.mk (by decide))
    (ZigZag.consBwd (R := wideRelCat) (Y := (⟨1, by decide⟩ : Fin 4)) (PosetHom4.mk (by decide)) rfl
      (ZigZag.consFwd (R := wideRelCat) (Y := (⟨3, by decide⟩ : Fin 4)) (PosetHom4.mk (by decide))
        (ZigZag.nil (R := wideRelCat) (⟨3, by decide⟩ : Fin 4))))

def wideZ₂ : ZigZag wideRelCat [.fwd, .bwd, .fwd] ⟨0, by decide⟩ ⟨3, by decide⟩ :=
  ZigZag.consFwd (R := wideRelCat) (Y := (⟨2, by decide⟩ : Fin 4)) (PosetHom4.mk (by decide))
    (ZigZag.consBwd (R := wideRelCat) (Y := (⟨2, by decide⟩ : Fin 4)) (PosetHom4.mk (by decide)) rfl
      (ZigZag.consFwd (R := wideRelCat) (Y := (⟨3, by decide⟩ : Fin 4)) (PosetHom4.mk (by decide))
        (ZigZag.nil (R := wideRelCat) (⟨3, by decide⟩ : Fin 4))))

def wideAlpha : RelaxedHammockMor wideZ₁ wideZ₂ :=
  HammockMorFrom.consFwd (R := wideRelCat) (PosetHom4.mk (by decide)) (posetHom4_eq _ _)
    (HammockMorFrom.consBwd (R := wideRelCat) (PosetHom4.mk (by decide)) (posetHom4_eq _ _)
      (HammockMorFrom.consFwd (R := wideRelCat) (PosetHom4.mk (by decide)) (posetHom4_eq _ _)
        (HammockMorFrom.nil (R := wideRelCat) (⟨3, by decide⟩ : Fin 4))))

def wideFirstMid {X Y : Fin 4} : ZigZag wideRelCat [.fwd, .bwd, .fwd] X Y → Fin 4
  | .consFwd (Y := M) _ _ => M

theorem wideFirstMid_dk {X Y : Fin 4} :
    ∀ {z₁ z₂ : ZigZag wideRelCat [.fwd, .bwd, .fwd] X Y}, DKHammockMor z₁ z₂ →
      wideFirstMid z₁ = wideFirstMid z₂
  | .consFwd _ _, .consFwd _ _, ⟨.consFwd _ _ _, hα⟩ => hα.1

theorem wideFirstMid_dkConnected {X Y : Fin 4} {z₁ z₂ : ZigZag wideRelCat [.fwd, .bwd, .fwd] X Y}
    (h : DKConnected z₁ z₂) : wideFirstMid z₁ = wideFirstMid z₂ := by
  induction h with
  | refl _ => rfl
  | step α => exact wideFirstMid_dk α
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem wide_counterexample :
    ∃ (R : RelCat), HasTwoOutOfThree R ∧
      ∃ (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R [.fwd, .bwd, .fwd] X Y)
        (α : RelaxedHammockMor z₁ z₂),
        ¬ IsDKHammock α ∧ ¬ DKConnected z₁ z₂ := by
  refine ⟨wideRelCat, wideRelCat_twoOutOfThree, ⟨0, by decide⟩, ⟨3, by decide⟩,
    wideZ₁, wideZ₂, wideAlpha, ?_, ?_⟩
  · intro hdk
    have h : (⟨1, by decide⟩ : Fin 4) = ⟨2, by decide⟩ := hdk.1
    exact absurd (congrArg Fin.val h) (by decide)
  · intro hconn
    have h : (⟨1, by decide⟩ : Fin 4) = ⟨2, by decide⟩ := wideFirstMid_dkConnected hconn
    exact absurd (congrArg Fin.val h) (by decide)

/-! ## Section 4: Necessity of 2-out-of-3 even for 3-arrow zig-zags -/

def Le4 (a b : Fin 4) : Prop :=
  a = b ∨ (a.val < 2 ∧ a.val < b.val)

structure Le4Hom (a b : Fin 4) : Type 0 where
  proof : Le4 a b

theorem le4Hom_eq {a b : Fin 4} (f g : Le4Hom a b) : f = g := by
  cases f; cases g; rfl

theorem le4_trans {a b c : Fin 4} (h₁ : Le4 a b) (h₂ : Le4 b c) : Le4 a c := by
  rcases h₁ with rfl | ⟨ha, hab⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨_, hbc⟩
    · exact Or.inr ⟨ha, hab⟩
    · exact Or.inr ⟨ha, Nat.lt_trans hab hbc⟩

def no23Cat : SmallCat where
  Obj := Fin 4
  Hom := Le4Hom
  id _ := ⟨Or.inl rfl⟩
  comp g f := ⟨le4_trans f.proof g.proof⟩
  id_comp _ := le4Hom_eq _ _
  comp_id _ := le4Hom_eq _ _
  comp_assoc _ _ _ := le4Hom_eq _ _

def no23RelCat : RelCat where
  cat := no23Cat
  W {a b} _ := a = b ∨ (a.val < 2 ∧ b.val = 2)
  w_id _ := Or.inl rfl
  w_comp {_ _ _} _ _ h₁ h₂ := by
    rcases h₂ with rfl | ⟨hb, hc⟩
    · exact h₁
    · rcases h₁ with rfl | ⟨_, hb2⟩
      · exact Or.inr ⟨hb, hc⟩
      · exact absurd hb2 (Nat.ne_of_lt hb)

def no23Z₁ : ZigZag no23RelCat [.bwd, .fwd, .bwd] ⟨2, by decide⟩ ⟨3, by decide⟩ :=
  ZigZag.consBwd (R := no23RelCat) (Y := (⟨0, by decide⟩ : Fin 4))
    (Le4Hom.mk (Or.inr ⟨by decide, by decide⟩)) (Or.inr ⟨by decide, rfl⟩)
    (ZigZag.consFwd (R := no23RelCat) (Y := (⟨3, by decide⟩ : Fin 4))
      (Le4Hom.mk (Or.inr ⟨by decide, by decide⟩))
      (ZigZag.consBwd (R := no23RelCat) (Y := (⟨3, by decide⟩ : Fin 4))
        (Le4Hom.mk (Or.inl rfl)) (Or.inl rfl)
        (ZigZag.nil (R := no23RelCat) (⟨3, by decide⟩ : Fin 4))))

def no23Z₂ : ZigZag no23RelCat [.bwd, .fwd, .bwd] ⟨2, by decide⟩ ⟨3, by decide⟩ :=
  ZigZag.consBwd (R := no23RelCat) (Y := (⟨1, by decide⟩ : Fin 4))
    (Le4Hom.mk (Or.inr ⟨by decide, by decide⟩)) (Or.inr ⟨by decide, rfl⟩)
    (ZigZag.consFwd (R := no23RelCat) (Y := (⟨3, by decide⟩ : Fin 4))
      (Le4Hom.mk (Or.inr ⟨by decide, by decide⟩))
      (ZigZag.consBwd (R := no23RelCat) (Y := (⟨3, by decide⟩ : Fin 4))
        (Le4Hom.mk (Or.inl rfl)) (Or.inl rfl)
        (ZigZag.nil (R := no23RelCat) (⟨3, by decide⟩ : Fin 4))))

def no23Alpha : RelaxedHammockMor no23Z₁ no23Z₂ :=
  HammockMorFrom.consBwd (R := no23RelCat)
    (Le4Hom.mk (Or.inr ⟨by decide, by decide⟩)) (le4Hom_eq _ _)
    (HammockMorFrom.consFwd (R := no23RelCat)
      (Le4Hom.mk (Or.inl rfl)) (le4Hom_eq _ _)
      (HammockMorFrom.consBwd (R := no23RelCat)
        (Le4Hom.mk (Or.inl rfl)) (le4Hom_eq _ _)
        (HammockMorFrom.nil (R := no23RelCat) (⟨3, by decide⟩ : Fin 4))))

def no23FirstMid {X Y : Fin 4} : ZigZag no23RelCat [.bwd, .fwd, .bwd] X Y → Fin 4
  | .consBwd (Y := M) _ _ _ => M

theorem no23FirstMid_lt_two :
    ∀ (z : ZigZag no23RelCat [.bwd, .fwd, .bwd] ⟨2, by decide⟩ ⟨3, by decide⟩),
      (no23FirstMid z).val < 2
  | .consBwd _ hw₁ (.consFwd (Y := B) f (.consBwd _ hw₂ (.nil _))) => by
    have hB : B = (⟨3, by decide⟩ : Fin 4) := by
      rcases hw₂ with h | ⟨h3, _⟩
      · exact h.symm
      · exact absurd h3 (by decide)
    subst hB
    rcases hw₁ with rfl | ⟨hA, _⟩
    · rcases f.proof with h23 | ⟨h2, _⟩
      · exact absurd (congrArg Fin.val h23) (by decide)
      · exact absurd h2 (by decide)
    · exact hA

theorem no23FirstMid_dk :
    ∀ {z₁ z₂ : ZigZag no23RelCat [.bwd, .fwd, .bwd] ⟨2, by decide⟩ ⟨3, by decide⟩},
      DKHammockMor z₁ z₂ → no23FirstMid z₁ = no23FirstMid z₂
  | .consBwd _ _ _, .consBwd (Y := M₂) w₂ hw₂ r₂, ⟨.consBwd _ _ _, hα⟩ => by
    have hlt₂ : M₂.val < 2 := no23FirstMid_lt_two (.consBwd w₂ hw₂ r₂)
    rcases hα.1 with heq | ⟨_, h2⟩
    · exact heq
    · exact absurd h2 (Nat.ne_of_lt hlt₂)

theorem no23FirstMid_dkConnected
    {z₁ z₂ : ZigZag no23RelCat [.bwd, .fwd, .bwd] ⟨2, by decide⟩ ⟨3, by decide⟩}
    (h : DKConnected z₁ z₂) : no23FirstMid z₁ = no23FirstMid z₂ := by
  induction h with
  | refl _ => rfl
  | step α => exact no23FirstMid_dk α
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem no23_counterexample :
    ∃ (R : RelCat) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R [.bwd, .fwd, .bwd] X Y)
      (α : RelaxedHammockMor z₁ z₂),
      ¬ IsDKHammock α ∧ ¬ DKConnected z₁ z₂ := by
  refine ⟨no23RelCat, ⟨2, by decide⟩, ⟨3, by decide⟩, no23Z₁, no23Z₂, no23Alpha, ?_, ?_⟩
  · intro hdk
    rcases hdk.1 with h | ⟨_, h2⟩
    · exact absurd (congrArg Fin.val h) (by decide)
    · exact absurd h2 (by decide)
  · intro hconn
    have h : (⟨0, by decide⟩ : Fin 4) = ⟨1, by decide⟩ := no23FirstMid_dkConnected hconn
    exact absurd (congrArg Fin.val h) (by decide)

end OMA.P_mo_351366

theorem OMA.solution : type_of% @OMA.S_mo_351366.main :=
  ⟨OMA.P_mo_351366.outerBwd_part1,
   OMA.P_mo_351366.evalZigZag_relaxedConnected,
   OMA.P_mo_351366.wide_counterexample,
   OMA.P_mo_351366.no23_counterexample⟩
