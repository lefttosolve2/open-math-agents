import OMAStatements.S_mo_232075

/-!
# Proof of MathOverflow 232075: Hom Sheaves Between Group Schemes

Zero extra imports beyond `OMAStatements.S_mo_232075`, and 100% constructive
(`[propext, Quot.sound]`, zero `Classical.choice`).
-/

namespace OMA.P_mo_232075

open OMA.S_mo_232075

/-! ## Section 1: Basic Group, `GrpIso`, and `PiGroup` Helpers -/

private theorem grpHom_map_one {A B : Type*} [Group A] [Group B] (f : GrpHom A B) :
    f.toFun 1 = 1 := by
  apply mul_left_cancel (a := f.toFun 1)
  rw [← f.map_mul, mul_one, mul_one]

private theorem grpHom_map_inv {A B : Type*} [Group A] [Group B] (f : GrpHom A B) (a : A) :
    f.toFun a⁻¹ = (f.toFun a)⁻¹ := by
  apply mul_right_cancel (b := f.toFun a)
  rw [← f.map_mul, inv_mul_cancel, inv_mul_cancel, grpHom_map_one]

private theorem grpIso_inv_mul {A B : Type*} [Group A] [Group B] (θ : GrpIso A B) (x y : B) :
    θ.invFun (x * y) = θ.invFun x * θ.invFun y := by
  have h : θ.toFun (θ.invFun (x * y)) = θ.toFun (θ.invFun x * θ.invFun y) := by
    rw [θ.right_inv, θ.map_mul, θ.right_inv, θ.right_inv]
  have h' := congrArg θ.invFun h
  rw [θ.left_inv, θ.left_inv] at h'
  exact h'

private def grpIso_symm {A B : Type*} [Group A] [Group B] (θ : GrpIso A B) : GrpIso B A where
  toFun := θ.invFun
  invFun := θ.toFun
  left_inv := θ.right_inv
  right_inv := θ.left_inv
  map_mul := grpIso_inv_mul θ

private def grpIso_id (A : Type*) [Group A] : GrpIso A A where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul _ _ := rfl

private theorem piGroup_act_one_elem {P A : Type*} [Group P] [Group A]
    (α : PiGroup P A) (g : P) : α.act g 1 = 1 := by
  apply mul_left_cancel (a := α.act g 1)
  rw [← α.act_hom, mul_one, mul_one]

private theorem piGroup_act_inv {P A : Type*} [Group P] [Group A]
    (α : PiGroup P A) (g : P) (a : A) : α.act g a⁻¹ = (α.act g a)⁻¹ := by
  apply mul_right_cancel (b := α.act g a)
  rw [← α.act_hom, inv_mul_cancel, inv_mul_cancel, piGroup_act_one_elem]

private theorem grpHom_ext {A B : Type*} [Group A] [Group B] {f g : GrpHom A B}
    (h : ∀ a : A, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  congr
  funext a
  exact h a

private theorem surjGrpHom_ext {A B : Type*} [Group A] [Group B] {f g : SurjGrpHom A B}
    (h : ∀ a : A, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  congr
  exact grpHom_ext h

/-! ## Section 2: Part 1 — Two Splittings of `1 -> K -> E -> P -> 1` Yield Inner Twists -/

private theorem part1_main (K E P : Type) [Group K] [Group E] [Group P]
    (S : DoublySplitExact K E P) (α₁ α₂ : PiGroup P K)
    (h₁ : InducedBySplitting S.ι S.σ₁ α₁) (h₂ : InducedBySplitting S.ι S.σ₂ α₂) :
    ∀ g : P, ∃ c : K, ∀ k : K, α₂.act g k = c * α₁.act g k * c⁻¹ := by
  intro g
  have hker : S.q.toFun (S.σ₂.toFun g * (S.σ₁.toFun g)⁻¹) = 1 := by
    rw [S.q.map_mul, grpHom_map_inv, S.sec₂, S.sec₁, mul_inv_cancel]
  obtain ⟨c, hc⟩ := (S.exact _).1 hker
  refine ⟨c, fun k => ?_⟩
  apply S.ι_inj
  have hσ₂ : S.σ₂.toFun g = S.ι.toFun c * S.σ₁.toFun g := by
    rw [hc, mul_assoc, inv_mul_cancel, mul_one]
  rw [h₂ g k, hσ₂, mul_inv_rev, S.ι.map_mul, S.ι.map_mul, grpHom_map_inv, h₁ g k]
  simp only [mul_assoc]

/-! ## Section 3: Part 2 — Canonical `P`-Equivariant Isomorphism of Quotient Hom Sheaves -/

private theorem pushHom_symm_cancel {A B G : Type*} [Group A] [Group B] [Group G]
    (θ : GrpIso A B) (φ : GrpHom A G) :
    pushHom (grpIso_symm θ) (pushHom θ φ) = φ := by
  apply grpHom_ext; intro a
  change φ.toFun (θ.invFun (θ.toFun a)) = φ.toFun a
  rw [θ.left_inv]

private theorem pushHom_cancel_symm {A B G : Type*} [Group A] [Group B] [Group G]
    (θ : GrpIso A B) (ψ : GrpHom B G) :
    pushHom θ (pushHom (grpIso_symm θ) ψ) = ψ := by
  apply grpHom_ext; intro b
  change ψ.toFun (θ.toFun (θ.invFun b)) = ψ.toFun b
  rw [θ.right_inv]

private theorem pushHom_act_rel {P A B G : Type*} [Group P] [Group A] [Group B] [Group G]
    {α : PiGroup P A} {β : PiGroup P B} (γ : PiGroup P G)
    {θ : GrpIso A B} (hinn : InnerEquiv α β θ) (g : P) (φ : GrpHom A G) :
    InnerRel B G (pushHom θ (homPiAct α γ g φ)) (homPiAct β γ g (pushHom θ φ)) := by
  obtain ⟨c, hc⟩ := hinn g⁻¹
  refine ⟨β.act g c, fun b => ?_⟩
  change γ.act g (φ.toFun (θ.invFun (β.act g⁻¹ b))) =
    γ.act g (φ.toFun (α.act g⁻¹ (θ.invFun ((β.act g c)⁻¹ * b * β.act g c))))
  congr 2
  have h1 := hc (θ.invFun ((β.act g c)⁻¹ * b * β.act g c))
  rw [θ.right_inv] at h1
  have h2 : β.act g⁻¹ ((β.act g c)⁻¹ * b * β.act g c) = c⁻¹ * β.act g⁻¹ b * c := by
    rw [β.act_hom, β.act_hom, piGroup_act_inv, ← β.act_mul, inv_mul_cancel, β.act_one]
  rw [h2] at h1
  have h3 : c * (c⁻¹ * β.act g⁻¹ b * c) * c⁻¹ = β.act g⁻¹ b := by
    rw [← mul_assoc c (c⁻¹ * β.act g⁻¹ b), ← mul_assoc c c⁻¹, mul_inv_cancel, one_mul,
      mul_assoc, mul_inv_cancel, mul_one]
  rw [h3] at h1
  have h4 := congrArg θ.invFun h1
  rw [θ.left_inv] at h4
  exact h4.symm

private theorem pushHom_conj_rel {A B G : Type*} [Group A] [Group B] [Group G]
    (θ θ' : GrpIso A B) {b₀ : B} (hconj : ∀ a : A, θ'.toFun a = b₀ * θ.toFun a * b₀⁻¹)
    (φ : GrpHom A G) :
    InnerRel B G (pushHom θ φ) (pushHom θ' φ) := by
  refine ⟨b₀, fun b => ?_⟩
  change φ.toFun (θ'.invFun b) = φ.toFun (θ.invFun (b₀⁻¹ * b * b₀))
  congr 1
  have h1 : θ'.toFun (θ.invFun (b₀⁻¹ * b * b₀)) = b := by
    rw [hconj, θ.right_inv, ← mul_assoc b₀ (b₀⁻¹ * b), ← mul_assoc b₀ b₀⁻¹, mul_inv_cancel,
      one_mul, mul_assoc, mul_inv_cancel, mul_one]
  have h2 := congrArg θ'.invFun h1
  rw [θ'.left_inv] at h2
  exact h2.symm

private theorem part2_main (P A B G : Type) [Group P] [Group A] [Group B] [Group G]
    (α : PiGroup P A) (β : PiGroup P B) (γ : PiGroup P G)
    (θ : GrpIso A B) (hinn : InnerEquiv α β θ) :
    (∃ F : PiSetIso (homQuotAct α γ) (homQuotAct β γ), F.toFun = pushHomQuot θ) ∧
    (∃ F : PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ), F.toFun = pushSurjHomQuot θ) ∧
    (∀ (θ' : GrpIso A B),
      (∃ b₀ : B, ∀ a : A, θ'.toFun a = b₀ * θ.toFun a * b₀⁻¹) →
      pushHomQuot θ' = pushHomQuot (G := G) θ ∧
      pushSurjHomQuot θ' = pushSurjHomQuot (G := G) θ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{
      toFun := pushHomQuot θ
      invFun := pushHomQuot (grpIso_symm θ)
      left_inv := fun q => by
        refine @Quot.ind _ (InnerRel A G)
          (fun x => pushHomQuot (grpIso_symm θ) (pushHomQuot θ x) = x) (fun φ => ?_) q
        change Quot.mk _ (pushHom (grpIso_symm θ) (pushHom θ φ)) = Quot.mk _ φ
        rw [pushHom_symm_cancel]
      right_inv := fun q => by
        refine @Quot.ind _ (InnerRel B G)
          (fun x => pushHomQuot θ (pushHomQuot (grpIso_symm θ) x) = x) (fun ψ => ?_) q
        change Quot.mk _ (pushHom θ (pushHom (grpIso_symm θ) ψ)) = Quot.mk _ ψ
        rw [pushHom_cancel_symm]
      map_act := fun g q => by
        refine @Quot.ind _ (InnerRel A G)
          (fun x => pushHomQuot θ (homQuotAct α γ g x) = homQuotAct β γ g (pushHomQuot θ x))
          (fun φ => ?_) q
        exact Quot.sound (pushHom_act_rel γ hinn g φ)
    }, rfl⟩
  · refine ⟨{
      toFun := pushSurjHomQuot θ
      invFun := pushSurjHomQuot (grpIso_symm θ)
      left_inv := fun q => by
        refine @Quot.ind _ (SurjInnerRel A G)
          (fun x => pushSurjHomQuot (grpIso_symm θ) (pushSurjHomQuot θ x) = x) (fun φ => ?_) q
        change Quot.mk _ (pushSurjHom (grpIso_symm θ) (pushSurjHom θ φ)) = Quot.mk _ φ
        congr 1
        apply surjGrpHom_ext; intro a
        change φ.toFun (θ.invFun (θ.toFun a)) = φ.toFun a
        rw [θ.left_inv]
      right_inv := fun q => by
        refine @Quot.ind _ (SurjInnerRel B G)
          (fun x => pushSurjHomQuot θ (pushSurjHomQuot (grpIso_symm θ) x) = x) (fun ψ => ?_) q
        change Quot.mk _ (pushSurjHom θ (pushSurjHom (grpIso_symm θ) ψ)) = Quot.mk _ ψ
        congr 1
        apply surjGrpHom_ext; intro b
        change ψ.toFun (θ.toFun (θ.invFun b)) = ψ.toFun b
        rw [θ.right_inv]
      map_act := fun g q => by
        refine @Quot.ind _ (SurjInnerRel A G)
          (fun x => pushSurjHomQuot θ (surjHomQuotAct α γ g x) = surjHomQuotAct β γ g (pushSurjHomQuot θ x))
          (fun φ => ?_) q
        exact Quot.sound (pushHom_act_rel γ hinn g φ.toGrpHom)
    }, rfl⟩
  · intro θ' ⟨b₀, hconj⟩
    constructor
    · funext q
      refine @Quot.ind _ (InnerRel A G)
        (fun x => pushHomQuot θ' x = pushHomQuot (G := G) θ x) (fun φ => ?_) q
      exact (Quot.sound (pushHom_conj_rel θ θ' hconj φ)).symm
    · funext q
      refine @Quot.ind _ (SurjInnerRel A G)
        (fun x => pushSurjHomQuot θ' x = pushSurjHomQuot (G := G) θ x) (fun φ => ?_) q
      exact (@Quot.sound _ (SurjInnerRel B G) (pushSurjHom θ φ) (pushSurjHom θ' φ) (pushHom_conj_rel θ θ' hconj φ.toGrpHom)).symm

/-! ## Section 4: Part 3 — Non-Vacuity (`Z/2Z` Inner Twist of `S_3`) -/

private def z2Mul (a b : Bool) : Bool := xor a b

private instance instGroupBool : Group Bool where
  mul := z2Mul
  mul_assoc := by decide
  one := false
  one_mul := by decide
  mul_one := by decide
  inv a := a
  inv_mul_cancel := by decide

private structure S3 where
  rot : Fin 3
  flip : Bool
  deriving DecidableEq

private def s3Mul (x y : S3) : S3 :=
  ⟨if x.flip then x.rot - y.rot else x.rot + y.rot, xor x.flip y.flip⟩

private def s3Inv (x : S3) : S3 :=
  ⟨if x.flip then x.rot else -x.rot, x.flip⟩

private instance instGroupS3 : Group S3 where
  mul := s3Mul
  mul_assoc := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    revert a1 a2 b1 b2 c1 c2; decide
  one := ⟨0, false⟩
  one_mul := by rintro ⟨a1, a2⟩; revert a1 a2; decide
  mul_one := by rintro ⟨a1, a2⟩; revert a1 a2; decide
  inv := s3Inv
  inv_mul_cancel := by rintro ⟨a1, a2⟩; revert a1 a2; decide

private def s3Tau : S3 := ⟨0, true⟩

private def s3TrivPi : PiGroup Bool S3 where
  act _ k := k
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_hom _ _ _ := rfl

private def s3TwistPi : PiGroup Bool S3 where
  act g k := if g then s3Tau * k * s3Tau⁻¹ else k
  act_one := by rintro ⟨a1, a2⟩; revert a1 a2; decide
  act_mul := by rintro g h ⟨a1, a2⟩; revert g h a1 a2; decide
  act_hom := by rintro g ⟨a1, a2⟩ ⟨b1, b2⟩; revert g a1 a2 b1 b2; decide

private theorem part3_main :
    ∃ (P K : Type) (_ : Group P) (_ : Group K)
      (α β : PiGroup P K),
      (¬ Nonempty (PiGroupIso α β)) ∧
      (∀ g : P, ∃ c : K, ∀ k : K, β.act g k = c * α.act g k * c⁻¹) ∧
      (∀ (G : Type) [Group G] (γ : PiGroup P G),
        Nonempty (PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ))) := by
  have hinner : ∀ g : Bool, ∃ c : S3, ∀ k : S3, s3TwistPi.act g k = c * s3TrivPi.act g k * c⁻¹ := by
    intro g
    cases g with
    | false =>
      refine ⟨1, fun k => ?_⟩
      change k = 1 * k * 1⁻¹
      have h1 : (1 : S3)⁻¹ = 1 := by decide
      rw [one_mul, h1, mul_one]
    | true =>
      exact ⟨s3Tau, fun _ => rfl⟩
  refine ⟨Bool, S3, instGroupBool, instGroupS3, s3TrivPi, s3TwistPi, ?_, hinner, ?_⟩
  · rintro ⟨f⟩
    let y : S3 := ⟨1, false⟩
    have hfix := f.map_act true (f.invFun y)
    change f.toFun (f.invFun y) = s3Tau * f.toFun (f.invFun y) * s3Tau⁻¹ at hfix
    rw [f.right_inv] at hfix
    have hne : y ≠ s3Tau * y * s3Tau⁻¹ := by decide
    exact hne hfix
  · intro G _ γ
    have hinn : InnerEquiv s3TrivPi s3TwistPi (grpIso_id S3) := by
      intro g
      obtain ⟨c, hc⟩ := hinner g
      refine ⟨c⁻¹, fun k => ?_⟩
      change k = c⁻¹ * s3TwistPi.act g k * (c⁻¹)⁻¹
      rw [hc k, inv_inv]
      change k = c⁻¹ * (c * k * c⁻¹) * c
      rw [← mul_assoc c⁻¹ (c * k), ← mul_assoc c⁻¹ c, inv_mul_cancel, one_mul,
        mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨F, _⟩ := (part2_main Bool S3 S3 G s3TrivPi s3TwistPi γ (grpIso_id S3) hinn).2.1
    exact ⟨F⟩

/-! ## Section 5: Part 4 — Abelian Counterexample (`Z/2Z` Acting on `Z/3Z`) -/

private structure Z3 where
  val : Fin 3
  deriving DecidableEq

private instance instGroupZ3 : Group Z3 where
  mul a b := ⟨a.val + b.val⟩
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
  one := ⟨0⟩
  one_mul := by rintro ⟨a⟩; revert a; decide
  mul_one := by rintro ⟨a⟩; revert a; decide
  inv a := ⟨-a.val⟩
  inv_mul_cancel := by rintro ⟨a⟩; revert a; decide

private def z3TrivPi : PiGroup Bool Z3 where
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_hom _ _ _ := rfl

private def z3InvPi : PiGroup Bool Z3 where
  act g x := if g then x⁻¹ else x
  act_one := by rintro ⟨a⟩; revert a; decide
  act_mul := by rintro g h ⟨a⟩; revert g h a; decide
  act_hom := by rintro g ⟨a⟩ ⟨b⟩; revert g a b; decide

private def z3IdSurj : SurjGrpHom Z3 Z3 where
  toFun x := x
  map_mul _ _ := rfl
  surj y := ⟨y, rfl⟩

private def z3Gen : Z3 := ⟨1⟩

private def evalAtGen : SurjHomQuot Z3 Z3 → Z3 :=
  Quot.lift (fun φ => φ.toFun z3Gen) (by
    intro φ ψ ⟨a, ha⟩
    have hcomm : a⁻¹ * z3Gen * a = z3Gen := by
      clear φ ψ ha
      cases a with
      | mk v => revert v; decide
    have h1 := ha z3Gen
    rw [hcomm] at h1
    exact h1.symm)

private theorem part4_main :
    ∃ (P K : Type) (_ : Group P) (_ : Group K)
      (α β γ : PiGroup P K),
      (∀ x y : K, x * y = y * x) ∧
      (¬ Nonempty (PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ))) := by
  refine ⟨Bool, Z3, instGroupBool, instGroupZ3, z3TrivPi, z3InvPi, z3TrivPi, ?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩; revert a b; decide
  · rintro ⟨F⟩
    let q0 : SurjHomQuot Z3 Z3 := Quot.mk (SurjInnerRel Z3 Z3) z3IdSurj
    have htriv : ∀ q : SurjHomQuot Z3 Z3, surjHomQuotAct z3TrivPi z3TrivPi true q = q := fun q => by
      refine @Quot.ind _ (SurjInnerRel Z3 Z3)
        (fun x => surjHomQuotAct z3TrivPi z3TrivPi true x = x) (fun φ => ?_) q
      change Quot.mk _ (surjHomPiAct z3TrivPi z3TrivPi true φ) = Quot.mk _ φ
      congr 1
    have hfix : surjHomQuotAct z3InvPi z3TrivPi true q0 = q0 := by
      have h1 := F.map_act true (F.invFun q0)
      rw [htriv, F.right_inv] at h1
      exact h1.symm
    have hev := congrArg evalAtGen hfix
    change z3Gen⁻¹ = z3Gen at hev
    have hne : z3Gen⁻¹ ≠ z3Gen := by decide
    exact hne hev

/-! ## Section 6: Assembly of `OMA.S_mo_232075.main` -/

private theorem main_proved : type_of% @OMA.S_mo_232075.main :=
  ⟨part1_main, part2_main, part3_main, part4_main⟩

end OMA.P_mo_232075

theorem OMA.solution : type_of% @OMA.S_mo_232075.main :=
  OMA.P_mo_232075.main_proved
