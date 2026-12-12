import OMAStatements.S_mo_232075
import Mathlib

open OMA.S_mo_232075

namespace OMA.P_mo_232075

def asMonoidHom {A B : Type*} [Group A] [Group B]
    (f : GrpHom A B) : A →* B :=
  { toFun := f.toFun
    map_mul' := f.map_mul
    map_one' := by
      apply mul_left_cancel (a := f.toFun 1)
      rw [← f.map_mul, mul_one, mul_one] }

def symmIso {A B : Type*} [Group A] [Group B] (θ : GrpIso A B) : GrpIso B A where
  toFun := θ.invFun
  invFun := θ.toFun
  left_inv := θ.right_inv
  right_inv := θ.left_inv
  map_mul x y := by
    apply (Function.LeftInverse.injective θ.left_inv)
    rw [θ.right_inv, θ.map_mul, θ.right_inv, θ.right_inv]

theorem inv_map {A B : Type*} [Group A] [Group B] (θ : GrpIso A B) (a : A) :
    θ.toFun a⁻¹ = (θ.toFun a)⁻¹ :=
  map_inv (asMonoidHom ⟨θ.toFun, θ.map_mul⟩) a

theorem inv_conj {A B : Type*} [Group A] [Group B] (θ : GrpIso A B) (c x : B) :
    θ.invFun (c⁻¹ * x * c) = (θ.invFun c)⁻¹ * θ.invFun x * θ.invFun c := by
  change (symmIso θ).toFun _ = _
  rw [(symmIso θ).map_mul, (symmIso θ).map_mul, inv_map]
  rfl

theorem hom_ext {A B : Type*} [Group A] [Group B] {f g : GrpHom A B}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem surj_ext {A B : Type*} [Group A] [Group B] {f g : SurjGrpHom A B}
    (h : f.toFun = g.toFun) : f = g := by
  have hh : f.toGrpHom = g.toGrpHom := hom_ext h
  cases f
  cases g
  cases hh
  rfl

theorem split {K E P : Type*} [Group K] [Group E] [Group P]
    (S : DoublySplitExact K E P) {α₁ α₂ : PiGroup P K}
    (h₁ : InducedBySplitting S.ι S.σ₁ α₁) (h₂ : InducedBySplitting S.ι S.σ₂ α₂)
    (g : P) : ∃ c : K, ∀ k : K, α₂.act g k = c * α₁.act g k * c⁻¹ := by
  let q := asMonoidHom S.q
  have hq : q (S.σ₂.toFun g * (S.σ₁.toFun g)⁻¹) = 1 := by
    rw [map_mul, map_inv]
    change S.q.toFun (S.σ₂.toFun g) * (S.q.toFun (S.σ₁.toFun g))⁻¹ = 1
    rw [S.sec₂, S.sec₁, mul_inv_cancel]
  obtain ⟨c, hc⟩ := (S.exact _).mp hq
  refine ⟨c, fun k => S.ι_inj _ _ ?_⟩
  have hi : S.ι.toFun c⁻¹ = (S.ι.toFun c)⁻¹ := map_inv (asMonoidHom S.ι) c
  rw [h₂, S.ι.map_mul, S.ι.map_mul, h₁, hi, hc]
  group

theorem twist {P A B : Type*} [Group P] [Group A] [Group B]
    {α : PiGroup P A} {β : PiGroup P B} {θ : GrpIso A B}
    (h : InnerEquiv α β θ) (g : P) :
    ∃ a : A, ∀ b : B, θ.invFun (β.act g b) =
      a⁻¹ * α.act g (θ.invFun b) * a := by
  obtain ⟨c, hc⟩ := h g
  refine ⟨θ.invFun c, fun b => ?_⟩
  apply (Function.LeftInverse.injective θ.left_inv)
  rw [θ.right_inv, θ.map_mul, θ.map_mul, inv_map, θ.right_inv, hc, θ.right_inv]
  group

theorem commute_act {P A B : Type*} [Group P] [Group A] [Group B]
    {α : PiGroup P A} {β : PiGroup P B} {θ : GrpIso A B}
    (h : InnerEquiv α β θ) (g : P) : ∃ c : B, ∀ b : B,
    θ.invFun (β.act g⁻¹ b) = α.act g⁻¹ (θ.invFun (c⁻¹ * b * c)) := by
  obtain ⟨a, ha⟩ := twist h g⁻¹
  refine ⟨θ.toFun (α.act g a), fun b => ?_⟩
  have hi := map_inv (asMonoidHom ⟨α.act g⁻¹, α.act_hom g⁻¹⟩) (α.act g a)
  change α.act g⁻¹ (α.act g a)⁻¹ = (α.act g⁻¹ (α.act g a))⁻¹ at hi
  rw [ha, inv_conj, θ.left_inv, α.act_hom, α.act_hom, hi,
    ← α.act_mul, inv_mul_cancel, α.act_one]

def homIso {P A B G : Type*} [Group P] [Group A] [Group B] [Group G]
    {α : PiGroup P A} {β : PiGroup P B} (γ : PiGroup P G)
    (θ : GrpIso A B) (h : InnerEquiv α β θ) :
    PiSetIso (homQuotAct α γ) (homQuotAct β γ) where
  toFun := pushHomQuot θ
  invFun := pushHomQuot (symmIso θ)
  left_inv := Quot.ind fun f => congrArg (Quot.mk _) (hom_ext (funext fun a => by
    change f.toFun (θ.invFun (θ.toFun a)) = f.toFun a
    rw [θ.left_inv]))
  right_inv := Quot.ind fun f => congrArg (Quot.mk _) (hom_ext (funext fun b => by
    change f.toFun (θ.toFun (θ.invFun b)) = f.toFun b
    rw [θ.right_inv]))
  map_act g := Quot.ind fun f => by
    obtain ⟨c, hc⟩ := commute_act h g
    apply Quot.sound
    exact ⟨c, fun b => congrArg (fun a => γ.act g (f.toFun a)) (hc b)⟩

def surjIso {P A B G : Type*} [Group P] [Group A] [Group B] [Group G]
    {α : PiGroup P A} {β : PiGroup P B} (γ : PiGroup P G)
    (θ : GrpIso A B) (h : InnerEquiv α β θ) :
    PiSetIso (surjHomQuotAct α γ) (surjHomQuotAct β γ) where
  toFun := pushSurjHomQuot θ
  invFun := pushSurjHomQuot (symmIso θ)
  left_inv := Quot.ind fun f => congrArg (Quot.mk _) (surj_ext (funext fun a => by
    change f.toFun (θ.invFun (θ.toFun a)) = f.toFun a
    rw [θ.left_inv]))
  right_inv := Quot.ind fun f => congrArg (Quot.mk _) (surj_ext (funext fun b => by
    change f.toFun (θ.toFun (θ.invFun b)) = f.toFun b
    rw [θ.right_inv]))
  map_act g := Quot.ind fun f => by
    obtain ⟨c, hc⟩ := commute_act h g
    apply Quot.sound
    exact ⟨c, fun b => congrArg (fun a => γ.act g (f.toFun a)) (hc b)⟩

def trivialAction (P K : Type*) [Group P] [Group K] : PiGroup P K where
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_hom _ _ _ := rfl

def conjugation (K : Type*) [Group K] : PiGroup K K where
  act g x := g * x * g⁻¹
  act_one _ := by simp
  act_mul _ _ _ := by group
  act_hom _ _ _ := by group

theorem undo_conj {K : Type*} [Group K] (g a : K) :
    a = g⁻¹ * (g * a * g⁻¹) * (g⁻¹)⁻¹ := by
  group

def unitAction : PiGroup ℤˣ (Multiplicative ℤ) where
  act g x := Multiplicative.ofAdd ((g : ℤ) * x.toAdd)
  act_one x := by change Multiplicative.ofAdd (1 * x.toAdd) = x; simp
  act_mul g h x := by
    change Multiplicative.ofAdd (((g * h : ℤˣ) : ℤ) * x.toAdd) =
      Multiplicative.ofAdd ((g : ℤ) * ((h : ℤ) * x.toAdd))
    rw [Units.val_mul, mul_assoc]
  act_hom g x y := by
    change Multiplicative.ofAdd ((g : ℤ) * (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd ((g : ℤ) * x.toAdd + (g : ℤ) * y.toAdd)
    rw [mul_add]

end OMA.P_mo_232075

open OMA.P_mo_232075

theorem OMA.solution : type_of% @OMA.S_mo_232075.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K E P _ _ _ S α₁ α₂ h₁ h₂
    exact split S h₁ h₂
  · intro P A B G _ _ _ _ α β γ θ h
    refine ⟨⟨homIso γ θ h, rfl⟩, ⟨surjIso γ θ h, rfl⟩, ?_⟩
    rintro θ' ⟨c, hc⟩
    have he (b : B) : θ'.invFun b = θ.invFun (c⁻¹ * b * c) := by
      apply (Function.LeftInverse.injective θ'.left_inv)
      rw [θ'.right_inv, hc, θ.right_inv]
      group
    constructor <;> (funext q; induction q using Quot.ind with | _ f => ?_) <;>
      symm <;> apply Quot.sound <;>
      exact ⟨c, fun b => congrArg f.toFun (he b)⟩
  · let K := Equiv.Perm (Fin 3)
    let α := trivialAction K K
    let β := conjugation K
    refine ⟨K, K, inferInstance, inferInstance, α, β, ?_, fun g => ⟨g, fun _ => rfl⟩, ?_⟩
    · rintro ⟨F⟩
      let g : K := Equiv.swap 0 1
      let b : K := Equiv.swap 1 2
      have h := F.map_act g (F.invFun b)
      change F.toFun (F.invFun b) = g * F.toFun (F.invFun b) * g⁻¹ at h
      rw [F.right_inv] at h
      have hn : b 0 ≠ (g * b * g⁻¹) 0 := by decide +kernel
      exact hn (congrArg (fun p : K => p 0) h)
    · intro G _ γ
      let θ : GrpIso K K := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
      refine ⟨surjIso γ θ (fun g => ⟨g⁻¹, fun a => ?_⟩)⟩
      exact undo_conj g a
  · let K := Multiplicative ℤ
    let α := trivialAction ℤˣ K
    refine ⟨ℤˣ, K, inferInstance, inferInstance, α, unitAction, α, mul_comm, ?_⟩
    rintro ⟨F⟩
    let f : SurjGrpHom K K := ⟨⟨id, fun _ _ => rfl⟩, fun x => ⟨x, rfl⟩⟩
    let y : SurjHomQuot K K := Quot.mk _ f
    let g : ℤˣ := -1
    have fixed (x : SurjHomQuot K K) : surjHomQuotAct α α g x = x := by
      induction x using Quot.ind with
      | _ p => exact congrArg (Quot.mk _) (surj_ext rfl)
    have h := F.map_act g (F.invFun y)
    rw [fixed, F.right_inv] at h
    let z : K := Multiplicative.ofAdd 1
    let ev : SurjHomQuot K K → K := Quot.lift (fun p => p.toFun z) (by
      rintro p q ⟨c, hc⟩
      rw [hc, mul_comm c⁻¹ z, mul_assoc, inv_mul_cancel, mul_one])
    have hz := congrArg (fun q => (ev q).toAdd) h
    change (1 : ℤ) = ((g⁻¹ : ℤˣ) : ℤ) * 1 at hz
    exact (by decide : (1 : ℤ) ≠ (-1 : ℤ) * 1) hz
