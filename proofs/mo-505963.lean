import OMAStatements.S_mo_505963
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

open OMA.S_mo_505963

namespace OMA.P_mo_505963

variable {A D G E F : Type}
variable [AddCommGroup A] [AddCommGroup D] [AddCommGroup G] [AddCommGroup E] [AddCommGroup F]
variable {B : BocksteinData A D G E F} {w : E} (S : SpinCSystem B w)

theorem charNonempty : Nonempty (CharLifts B w) ↔ B.β₂ w = 0 := by
  change Nonempty (CharLifts B w) ↔ w ∈ B.β₂.ker
  rw [B.exact_H2_2]
  exact ⟨fun ⟨⟨x, hx⟩⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x, hx⟩⟩⟩

theorem charBij (c : CharLifts B w) : Function.Bijective (translateCharLift c) := by
  constructor
  · intro x y h
    exact Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  · intro x
    have h : x.val - c.val ∈ B.ρ₂.ker := by
      change B.ρ₂ (x.val - c.val) = 0
      rw [map_sub, x.property, c.property, sub_self]
    rw [B.exact_H2Z_right] at h
    exact ⟨⟨x.val - c.val, h⟩, Subtype.ext ((add_comm _ _).trans (sub_add_cancel x.val c.val))⟩

theorem actInj {X : Type} {G : Type} [AddCommGroup G] (T : AddGroupTorsor G X)
    (x : X) : Function.Injective (fun a => T.act a x) := by
  intro a b h
  obtain ⟨c, _, hc⟩ := T.act_free_trans x (T.act b x)
  exact (hc a h).trans (hc b rfl).symm

theorem forgetSurj (c : CharLifts B w) (s : S.SpinC) (hs : S.detClass s = c) :
    ∃ l : S.RigidLift c, S.forget c l = s := by
  obtain ⟨l⟩ := (S.liftTorsor c).nonempty
  obtain ⟨a, ha, _⟩ := S.spinCTorsor.act_free_trans (S.forget c l) s
  have hz := S.detClass_equivariant a (S.forget c l)
  rw [ha, hs, S.forget_detClass] at hz
  have hm : a ∈ (mul2 G).ker :=
    add_right_cancel (hz.symm.trans (zero_add c.val).symm)
  rw [B.exact_H2Z_left] at hm
  obtain ⟨d, hd⟩ := hm
  exact ⟨(S.liftTorsor c).act d l, by rw [S.forget_equivariant, hd, ha]⟩

theorem forgetFix (c : CharLifts B w) (l : S.RigidLift c) (a : D) :
    S.forget c ((S.liftTorsor c).act a l) = S.forget c l ↔ a ∈ B.β₁.ker := by
  rw [S.forget_equivariant]
  change _ ↔ B.β₁ a = 0
  constructor
  · intro h
    exact actInj S.spinCTorsor _ (h.trans (S.spinCTorsor.act_zero _).symm)
  · intro h
    rw [h, S.spinCTorsor.act_zero]

theorem forgetGauge (c : CharLifts B w) (l m : S.RigidLift c) :
    S.forget c l = S.forget c m ↔ ∃ a : A, (S.liftTorsor c).act (B.ρ₁ a) l = m := by
  constructor
  · intro h
    obtain ⟨d, hd, _⟩ := (S.liftTorsor c).act_free_trans l m
    have hk := (forgetFix S c l d).mp (hd.symm ▸ h.symm)
    rw [B.exact_H1_2] at hk
    obtain ⟨a, ha⟩ := hk
    exact ⟨a, ha.symm ▸ hd⟩
  · rintro ⟨a, ha⟩
    rw [← ha]
    refine ((forgetFix S c l _).mpr ?_).symm
    rw [B.exact_H1_2]
    exact ⟨a, rfl⟩

theorem quotBij : Function.Bijective (totalForgetQuot S) := by
  constructor
  · rintro ⟨c, q⟩ ⟨d, r⟩
    induction q using Quotient.inductionOn with
    | h l =>
      induction r using Quotient.inductionOn with
      | h m =>
        intro h
        change S.forget c l = S.forget d m at h
        have e := congrArg S.detClass h
        rw [S.forget_detClass, S.forget_detClass] at e
        subst d
        exact congrArg (Sigma.mk c) (Quotient.sound ((forgetGauge S c l m).mp h))
  · intro s
    obtain ⟨l, hl⟩ := forgetSurj S (S.detClass s) s rfl
    exact ⟨⟨S.detClass s, Quotient.mk _ l⟩, hl⟩

theorem fiberBij (s : S.SpinC) (l : S.RigidLift (S.detClass s))
    (hl : S.forget (S.detClass s) l = s) : Function.Bijective (fiberParam S s l hl) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply actInj (S.liftTorsor (S.detClass s)) l
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
  · rintro ⟨⟨c, m⟩, hm⟩
    change S.forget c m = s at hm
    have hc := congrArg S.detClass hm
    rw [S.forget_detClass] at hc
    subst c
    obtain ⟨a, ha, _⟩ := (S.liftTorsor (S.detClass s)).act_free_trans l m
    have hk := (forgetFix S (S.detClass s) l a).mp (ha.symm ▸ (hm.trans hl.symm))
    exact ⟨⟨a, hk⟩, Subtype.ext (congrArg (Sigma.mk (S.detClass s)) ha)⟩

theorem homCard (f : G →+ E) : Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := f.ker) |>.trans
    (Equiv.prodCongr (QuotientAddGroup.quotientKerEquivRange f).toEquiv (Equiv.refl _)))

theorem spinCard : Nat.card S.SpinC = Nat.card G := by
  obtain ⟨x⟩ := S.spinCTorsor.nonempty
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨actInj S.spinCTorsor x,
    fun y => let ⟨a, ha, _⟩ := S.spinCTorsor.act_free_trans x y; ⟨a, ha⟩⟩)).symm

theorem totalCard : Nat.card (Σ c, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker := by
  classical
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv (totalForget S)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun s =>
      let h := forgetSurj S (S.detClass s) s rfl
      (Equiv.ofBijective _ (fiberBij S s h.choose h.choose_spec)).symm))

theorem quotCard : Nat.card (Σ c, GaugeQuotient S c) = Nat.card S.SpinC :=
  Nat.card_congr (Equiv.ofBijective _ (quotBij S))

theorem groupCounts :
    Nat.card D * Nat.card (mul2 G).range = Nat.card G * Nat.card B.β₁.ker ∧
    Nat.card (D ⧸ B.ρ₁.range) * Nat.card (mul2 G).range = Nat.card G := by
  have hg := homCard (mul2 G)
  rw [B.exact_H2Z_left] at hg
  have hq : Nat.card (D ⧸ B.ρ₁.range) = Nat.card B.β₁.range := by
    rw [← B.exact_H1_2]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv
  constructor
  · rw [homCard B.β₁, hg]
    ac_rfl
  · rw [hq, hg, Nat.mul_comm]

def translation (G : Type) [AddCommGroup G] : AddGroupTorsor G G where
  act := (· + ·)
  nonempty := ⟨0⟩
  act_zero := zero_add
  act_add := add_assoc
  act_free_trans x y := ⟨y - x, sub_add_cancel y x,
    fun a ha => (eq_sub_iff_add_eq.mpr ha)⟩

abbrev W := ZMod 4 × ZMod 2

theorem witnessRange : Nat.card (mul2 W).range = 2 := by
  let t : Finset W := Finset.univ.image (mul2 W)
  have h : ((mul2 W).range : Set W) = (t : Set W) := by
    ext x
    simp [t, AddMonoidHom.mem_range]
  change Nat.card ↥((mul2 W).range : Set W) = 2
  rw [Nat.card_coe_set_eq, h, Set.ncard_coe_finset]
  decide +kernel

theorem witnessCard : Nat.card W = 8 := by
  rw [Nat.card_prod]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem witnessKer : Nat.card (mul2 W).ker = 4 := by
  have h := homCard (mul2 W)
  rw [witnessCard, witnessRange] at h
  omega

end OMA.P_mo_505963

open OMA.P_mo_505963

theorem OMA.solution : type_of% @OMA.S_mo_505963.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros
    exact ⟨charNonempty, charBij⟩
  · intro _ _ _ _ _ _ _ _ _ _ B w S c
    exact ⟨forgetSurj S c, forgetGauge S c, forgetFix S c⟩
  · intro _ _ _ _ _ _ _ _ _ _ B w S
    exact ⟨quotBij S, fiberBij S⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ B w S
    exact ⟨groupCounts (B := B) |>.1, groupCounts (B := B) |>.2, totalCard S,
      quotCard S, spinCard S⟩
  · classical
    let K := (mul2 W).ker
    let R := (mul2 W).range
    let q : W →+ W ⧸ R := QuotientAddGroup.mk' R
    letI : Fintype (K × ZMod 2) := Fintype.ofFinite _
    let B : BocksteinData (ZMod 2) (K × ZMod 2) W (W ⧸ R) (W ⧸ R) :=
      { ρ₁ := AddMonoidHom.inr K (ZMod 2)
        β₁ := K.subtype.comp (AddMonoidHom.fst K (ZMod 2))
        ρ₂ := q
        β₂ := 0
        exact_H1_2 := by
          ext ⟨x, y⟩
          change (x : W) = 0 ↔ ∃ a : ZMod 2, (0, a) = (x, y)
          exact ⟨fun hx => ⟨y, Prod.ext (Subtype.ext hx.symm) rfl⟩,
            fun ⟨a, ha⟩ => congrArg (fun p : K × ZMod 2 => (p.1 : W)) ha.symm⟩
        exact_H2Z_left := by
          ext x
          change x ∈ K ↔ ∃ a : K × ZMod 2, (a.1 : W) = x
          exact ⟨fun hx => ⟨(⟨x, hx⟩, 0), rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.1.property⟩
        exact_H2Z_right := QuotientAddGroup.ker_mk' R
        exact_H2_2 := by
          ext x
          change 0 = (0 : W ⧸ R) ↔ ∃ a, q a = x
          exact ⟨fun _ => QuotientAddGroup.mk'_surjective R x, fun _ => rfl⟩ }
    have lift (c : CharLifts B 0) : ∃ x, mul2 W x = c.val := by
      have hc : c.val ∈ B.ρ₂.ker := c.property
      rwa [B.exact_H2Z_right] at hc
    let base (c : CharLifts B 0) : W := (lift c).choose
    let S : SpinCSystem B 0 :=
      { SpinC := W
        spinCTorsor := translation W
        detClass := fun a => ⟨mul2 W a, by
          change mul2 W a ∈ q.ker
          rw [show q.ker = R from QuotientAddGroup.ker_mk' R]
          exact ⟨a, rfl⟩⟩
        detClass_equivariant := fun a s => map_add (mul2 W) a s
        RigidLift := fun _ => K × ZMod 2
        liftTorsor := fun _ => translation _
        forget := fun c l => (l.1 : W) + base c
        forget_detClass := by
          intro c l
          apply Subtype.ext
          change mul2 W ((l.1 : W) + base c) = c.val
          rw [map_add, l.1.property, zero_add]
          exact (lift c).choose_spec
        forget_equivariant := fun c a l => add_assoc _ _ _ }
    have hk : Nat.card B.β₁.ker = 2 := by
      let e : B.β₁.ker ≃ ZMod 2 :=
        { toFun := fun x => x.val.2
          invFun := fun y => ⟨(0, y), rfl⟩
          left_inv := fun x => Subtype.ext (Prod.ext (Subtype.ext x.property.symm) rfl)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
    have hr : Nat.card B.β₁.range = 4 := by rw [← B.exact_H2Z_left, witnessKer]
    have hs : Nat.card S.SpinC = 8 := witnessCard
    refine ⟨ZMod 2, K × ZMod 2, W, W ⧸ R, W ⧸ R, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      B, 0, S, hs, witnessRange, hk, hr, ?_, ?_⟩
    · rw [totalCard S, hs, hk]
    · rw [quotCard S, hs]
