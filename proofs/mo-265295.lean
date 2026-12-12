import OMAStatements.S_mo_265295
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w6B

open OMA.S_mo_265295

universe u

theorem part1 (M : SymMonoidalCat.{u})
    (hcyc : ∀ y, M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y) =
        M.cat.id (M.tensorObj (M.tensorObj y y) y))
    (y : M.cat.Obj) (a b : M.cat.Hom y y) :
    ∃ p : M.cat.Obj,
      M.cat.comp (M.tensorHom (M.cat.id p) a) (M.tensorHom (M.cat.id p) b) =
        M.cat.comp (M.tensorHom (M.cat.id p) b) (M.tensorHom (M.cat.id p) a) := by
  have key : M.tensorHom (M.cat.id (M.tensorObj y y)) a =
      M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y) := by
    have hb := M.braid_nat (M.cat.id (M.tensorObj y y)) a
    have ha := M.assocInv_nat a (M.cat.id y) (M.cat.id y)
    rw [M.tensor_id] at ha
    calc M.tensorHom (M.cat.id (M.tensorObj y y)) a
        = M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) a)
            (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y)) := by
          rw [hcyc, M.cat.comp_id]
      _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y)
            (M.tensorHom a (M.cat.id (M.tensorObj y y)))) (M.assocInv y y y) := by
          rw [← M.cat.assoc, hb]
      _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y))
            (M.tensorHom (M.tensorHom a (M.cat.id y)) (M.cat.id y)) := by
          rw [M.cat.assoc, ← ha, M.cat.assoc]
      _ = _ := by rw [hcyc, M.cat.id_comp]
  refine ⟨M.tensorObj y y, ?_⟩
  rw [key, M.tensor_comp, M.tensor_comp, M.cat.comp_id, M.cat.id_comp, M.cat.id_comp,
    M.cat.comp_id]

section Tel

variable {M : Type u} [AddCommMonoid M]

abbrev GA (M : Type u) [AddCommMonoid M] := Algebra.GrothendieckAddGroup M

noncomputable def phiGA (e : M) : Telescope M e → GA M :=
  Quot.lift (fun p => Algebra.GrothendieckAddGroup.of p.1 - p.2 • Algebra.GrothendieckAddGroup.of e)
    (by
      rintro ⟨x, n⟩ ⟨y, m⟩ ⟨k, hk⟩
      have h := congrArg Algebra.GrothendieckAddGroup.of hk
      simp only [map_add, map_nsmul] at h
      show Algebra.GrothendieckAddGroup.of x - n • Algebra.GrothendieckAddGroup.of e =
        Algebra.GrothendieckAddGroup.of y - m • Algebra.GrothendieckAddGroup.of e
      rw [sub_eq_sub_iff_add_eq_add]
      rw [add_nsmul, add_nsmul, ← add_assoc, ← add_assoc] at h
      exact add_right_cancel h)

theorem of_eq_iff (x y : M) (h : Algebra.GrothendieckAddGroup.of x =
    (Algebra.GrothendieckAddGroup.of y : GA M)) : ∃ c : M, c + x = c + y := by
  change AddLocalization.mk x 0 = AddLocalization.mk y 0 at h
  rw [AddLocalization.mk_eq_mk_iff, AddLocalization.r_iff_exists] at h
  obtain ⟨⟨c, _⟩, hc⟩ := h
  refine ⟨c, ?_⟩
  simpa using hc

theorem ga_repr (z : GA M) : ∃ a b : M,
    z = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction z using AddLocalization.ind with
  | H y =>
    obtain ⟨a, ⟨s, hs⟩⟩ := y
    refine ⟨a, s, ?_⟩
    change AddLocalization.mk a ⟨s, hs⟩ = AddLocalization.mk a 0 - AddLocalization.mk s 0
    rw [Algebra.GrothendieckAddGroup.mk_sub_mk, AddLocalization.mk_eq_mk_iff,
      AddLocalization.r_iff_exists]
    refine ⟨0, ?_⟩
    simp [add_comm]

theorem phiGA_bij (e : M) (he : IsCofinal e) : Function.Bijective (phiGA e) := by
  constructor
  · intro t₁ t₂ h
    induction t₁ using Quot.ind with
    | mk p =>
    induction t₂ using Quot.ind with
    | mk q =>
    obtain ⟨x, n⟩ := p
    obtain ⟨y, m⟩ := q
    change Algebra.GrothendieckAddGroup.of x - n • Algebra.GrothendieckAddGroup.of e =
        Algebra.GrothendieckAddGroup.of y - m • Algebra.GrothendieckAddGroup.of e at h
    rw [sub_eq_sub_iff_add_eq_add, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add] at h
    obtain ⟨c, hc⟩ := of_eq_iff _ _ h
    obtain ⟨d, k, hd⟩ := he c
    apply Quot.sound
    refine ⟨k, ?_⟩
    show x + (m + k) • e = y + (n + k) • e
    calc x + (m + k) • e = (c + d) + (x + m • e) := by rw [hd, add_nsmul]; abel
      _ = (c + (x + m • e)) + d := by abel
      _ = (c + (y + n • e)) + d := by rw [hc]
      _ = (c + d) + (y + n • e) := by abel
      _ = y + (n + k) • e := by rw [hd, add_nsmul]; abel
  · intro z
    obtain ⟨a, b, rfl⟩ := ga_repr z
    obtain ⟨d, k, hd⟩ := he b
    refine ⟨Quot.mk _ (a + d, k), ?_⟩
    change Algebra.GrothendieckAddGroup.of (a + d) - k • Algebra.GrothendieckAddGroup.of e = _
    rw [sub_eq_sub_iff_add_eq_add, ← map_nsmul, ← map_add, ← map_add, ← hd]
    congr 1
    abel

theorem ga_isGC : IsGroupCompletion M (GA M) Algebra.GrothendieckAddGroup.of := by
  intro H _ f
  refine ⟨Algebra.GrothendieckAddGroup.lift f, ?_, ?_⟩
  · have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
    rwa [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  · intro g hg
    rw [← hg, ← Algebra.GrothendieckAddGroup.lift_symm_apply,
      Equiv.apply_symm_apply]

theorem isGC_transfer {G G' : Type u} [AddCommGroup G] [AddCommGroup G'] (ι : M →+ G)
    (hG : IsGroupCompletion M G ι) (E : G ≃+ G') (ι' : M →+ G') (h : ∀ x, ι' x = E (ι x)) :
    IsGroupCompletion M G' ι' := by
  intro H _ f
  obtain ⟨g, hg, hu⟩ := hG H f
  refine ⟨g.comp E.symm.toAddMonoidHom, ?_, ?_⟩
  · ext x
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, h,
      AddEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hg x
  · intro g' hg'
    have : g'.comp E.toAddMonoidHom = g := by
      apply hu
      ext x
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, ← h]
      exact DFunLike.congr_fun hg' x
    ext y
    rw [← this]
    simp

theorem phi_lemma (e : M) (he : IsCofinal e) (G : Type u) [AddCommGroup G] (ι : M →+ G)
    (hG : IsGroupCompletion M G ι) :
    ∃ φ : Telescope M e → G, Function.Bijective φ ∧
      ∀ x n, φ (Quot.mk _ (x, n)) = ι x - n • ι e := by
  obtain ⟨χ, hχ, -⟩ := hG (GA M) Algebra.GrothendieckAddGroup.of
  let ψ : GA M →+ G := Algebra.GrothendieckAddGroup.lift ι
  have hψ : ψ.comp Algebra.GrothendieckAddGroup.of = ι := by
    have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply ι
    rwa [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  have h1 : ψ.comp χ = AddMonoidHom.id G := by
    obtain ⟨_, _, hu⟩ := hG G ι
    rw [hu (ψ.comp χ) (by show (ψ.comp χ).comp ι = ι; rw [AddMonoidHom.comp_assoc, hχ, hψ]),
      hu (AddMonoidHom.id G) (AddMonoidHom.id_comp _)]
  have h2 : χ.comp ψ = AddMonoidHom.id (GA M) := by
    obtain ⟨_, _, hu⟩ := ga_isGC (M := M) (GA M) Algebra.GrothendieckAddGroup.of
    rw [hu (χ.comp ψ) (by
        show (χ.comp ψ).comp Algebra.GrothendieckAddGroup.of = Algebra.GrothendieckAddGroup.of
        rw [AddMonoidHom.comp_assoc, hψ, hχ]),
      hu (AddMonoidHom.id _) (AddMonoidHom.id_comp _)]
  have hψb : Function.Bijective ψ := by
    constructor
    · intro a b hab
      have := congrArg χ hab
      have ha := DFunLike.congr_fun h2 a
      have hb := DFunLike.congr_fun h2 b
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply] at ha hb
      rw [← ha, ← hb, this]
    · intro z
      refine ⟨χ z, ?_⟩
      have := DFunLike.congr_fun h1 z
      simpa using this
  refine ⟨fun t => ψ (phiGA e t), hψb.comp (phiGA_bij e he), ?_⟩
  intro x n
  show ψ (Algebra.GrothendieckAddGroup.of x - n • Algebra.GrothendieckAddGroup.of e) = _
  rw [map_sub, map_nsmul]
  have hx := DFunLike.congr_fun hψ x
  have he' := DFunLike.congr_fun hψ e
  simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hx he'
  rw [hx, he']

theorem part2 (e : M) (he : IsCofinal e) :
    ∃ (inst : AddCommGroup (Telescope M e))
        (ι : @AddMonoidHom M (Telescope M e) _ inst.toAddZeroClass.toAddZero),
        (∀ x, ι x = telescopeOf e x) ∧
        @IsGroupCompletion M _ (Telescope M e) inst ι := by
  let E : Telescope M e ≃ GA M := Equiv.ofBijective _ (phiGA_bij e he)
  letI inst : AddCommGroup (Telescope M e) := E.addCommGroup
  have hE : ∀ x, E (telescopeOf e x) = Algebra.GrothendieckAddGroup.of x := by
    intro x
    show Algebra.GrothendieckAddGroup.of x - (0 : ℕ) • Algebra.GrothendieckAddGroup.of e = _
    simp
  let EA : Telescope M e ≃+ GA M :=
    { E with
      map_add' := fun a b => by
        show E (a + b) = E a + E b
        rw [Equiv.add_def]
        simp }
  let ι : M →+ Telescope M e :=
    { toFun := telescopeOf e
      map_zero' := by
        apply EA.injective
        show E (telescopeOf e 0) = EA 0
        rw [hE, map_zero, map_zero]
      map_add' := fun x y => by
        apply EA.injective
        show E (telescopeOf e (x + y)) = EA (telescopeOf e x + telescopeOf e y)
        rw [map_add]
        show _ = E _ + E _
        rw [hE, hE, hE, map_add] }
  refine ⟨inst, ι, fun x => rfl, ?_⟩
  apply isGC_transfer Algebra.GrothendieckAddGroup.of ga_isGC EA.symm ι
  intro x
  apply EA.injective
  rw [AddEquiv.apply_symm_apply]
  exact hE x

end Tel

theorem part3 (C : SmallCat.{u}) (P : CofinalMonoidPresheaf C) (T K : C.Obj)
    (RT : RepresentsTelescope P T) (RK : RepresentsGroupCompletion P K) : AreIso C T K := by
  have hφ : ∀ X, letI := P.addCommMonoid X; letI := RK.addCommGroup X;
      ∃ φ : Telescope (P.obj X) (P.cofinalElem X) → RK.grp X, Function.Bijective φ ∧
        ∀ x n, φ (Quot.mk _ (x, n)) = RK.ι X x - n • RK.ι X (P.cofinalElem X) := by
    intro X
    letI := P.addCommMonoid X
    letI := RK.addCommGroup X
    exact phi_lemma (P.cofinalElem X) (P.cofinal_spec X) (RK.grp X) (RK.ι X) (RK.isGC X)
  choose φ hbij hform using hφ
  have hnat : ∀ {X Y : C.Obj} (f : C.Hom X Y) t,
      φ X (telescopeMap P f t) = RK.grpMap f (φ Y t) := by
    intro X Y f t
    induction t using Quot.ind with
    | mk p =>
    obtain ⟨y, n⟩ := p
    show φ X (Quot.mk _ (P.map f y, n)) = _
    rw [hform, hform]
    letI := P.addCommMonoid X
    letI := RK.addCommGroup X
    letI := P.addCommMonoid Y
    letI := RK.addCommGroup Y
    rw [map_sub, map_nsmul, RK.grpMap_ι, RK.grpMap_ι, P.map_cofinal]
  let inv := Function.surjInv (hbij K).2
  have hinv : ∀ z, φ K (inv z) = z := Function.surjInv_eq (hbij K).2
  let z := RK.toGrp K (C.id K)
  let F : C.Hom T K := RK.fromGrp T (φ T (RT.toTel T (C.id T)))
  let G : C.Hom K T := RT.fromTel K (inv z)
  refine ⟨F, G, ?_, ?_⟩
  · rw [← RT.left_inv T (C.comp F G), ← RT.left_inv T (C.id T)]
    congr 1
    apply (hbij T).1
    rw [RT.nat, RT.right_inv, hnat, hinv]
    show RK.grpMap F (RK.toGrp K (C.id K)) = _
    rw [← RK.nat, C.comp_id, RK.right_inv]
  · rw [← RK.left_inv K (C.comp G F), ← RK.left_inv K (C.id K)]
    congr 1
    rw [RK.nat, RK.right_inv, ← hnat, ← RT.nat, C.comp_id, RT.right_inv, hinv]

def H4 : Bool → Bool → Type
  | _, false => Unit
  | false, true => Empty
  | true, true => Bool

def comp4 : {X Y Z : Bool} → H4 X Y → H4 Y Z → H4 X Z
  | false, false, false, _, _ => ()
  | false, true, false, _, _ => ()
  | true, false, false, _, _ => ()
  | true, true, false, _, _ => ()
  | false, false, true, _, g => g
  | false, true, true, f, _ => f
  | true, false, true, _, g => Empty.elim g
  | true, true, true, f, g => xor f g

def id4 : (X : Bool) → H4 X X
  | false => ()
  | true => false

def cat4 : SmallCat.{0} where
  Obj := Bool
  Hom := H4
  id := id4
  comp := comp4
  id_comp := by
    intro X Y f
    cases X <;> cases Y <;> (try cases f) <;> rfl
  comp_id := by
    intro X Y f
    cases X <;> cases Y <;> (try cases f) <;> rfl
  assoc := by
    intro W X Y Z f g h
    cases W <;> cases X <;> cases Y <;> cases Z <;> (try cases f) <;> (try cases g) <;>
      (try cases h) <;> rfl

theorem part4 : ∃ (C : SmallCat.{0}) (T K : C.Obj),
      (∀ X, Nonempty (C.Hom X T) ∧ ∀ f g : C.Hom X T, f = g) ∧
      (∃ (X : C.Obj) (k₁ k₂ : C.Hom X K), k₁ ≠ k₂) ∧
      ¬ AreIso C T K := by
  refine ⟨cat4, false, true, ?_, ⟨true, (false : Bool), (true : Bool), fun h => Bool.false_ne_true h⟩, ?_⟩
  · intro X
    cases X
    · exact ⟨⟨()⟩, fun _ _ => rfl⟩
    · exact ⟨⟨()⟩, fun _ _ => rfl⟩
  · rintro ⟨f, -, -, -⟩
    exact Empty.elim f

end OMA.X186w6B

open OMA.S_mo_265295 OMA.X186w6B in
theorem OMA.solution : type_of% @OMA.S_mo_265295.main :=
  ⟨part1, fun _ _ e he => part2 e he, part3, part4⟩
