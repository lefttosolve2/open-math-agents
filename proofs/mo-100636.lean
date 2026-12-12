import OMAStatements.S_mo_100636
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_100636

namespace OMA.P_mo_100636

variable {K A B : Type} {F : FieldData K} {VA : VSpace F A} {VB : VSpace F B}

lemma map_diff {X Y : Type} (S : VSpace F X) (f : X → Y)
    (add : Y → Y → Y) (zero : Y) (neg : Y → Y)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (zl : ∀ x, add zero x = x) (zr : ∀ x, add x zero = x)
    (nl : ∀ x, add (neg x) x = zero) (comm : ∀ x y, add x y = add y x)
    (hf : ∀ x y, f (S.add x y) = add (f x) (f y)) (x y : X) :
    f (S.add x (S.neg y)) = zero ↔ f x = f y := by
  have hx : S.add (S.add x (S.neg y)) y = x := by
    rw [S.add_assoc, S.add_left_neg, S.add_zero]
  have h := congrArg f hx
  rw [hf] at h
  constructor
  · intro hz
    rw [hz, zl] at h
    exact h.symm
  · intro he
    have h := h.trans (he.trans (zl (f y)).symm)
    have e := congrArg (fun z => add z (neg (f y))) h
    have hy : add (f y) (neg (f y)) = zero := by rw [comm, nl]
    change add (add (f (S.add x (S.neg y))) (f y)) (neg (f y)) =
      add (add zero (f y)) (neg (f y)) at e
    simpa only [assoc, hy, zr] using e

lemma lin_diff (g : LinMap VA VB) (x y : A) :
    g.toFun (VA.add x (VA.neg y)) = VB.zero ↔ g.toFun x = g.toFun y :=
  map_diff VA g.toFun VB.add VB.zero VB.neg VB.add_assoc VB.zero_add VB.add_zero
    VB.add_left_neg VB.add_comm g.map_add x y

lemma scalar_diff {X : Type} (S : VSpace F X) (f : X → K)
    (hf : ∀ x y, f (S.add x y) = F.add (f x) (f y)) (x y : X) :
    f (S.add x (S.neg y)) = F.zero ↔ f x = f y :=
  map_diff S f F.add F.zero F.neg F.add_assoc F.zero_add F.add_zero
    F.add_left_neg F.add_comm hf x y

lemma field_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have e := congrArg (F.add (F.neg (F.mul a F.zero))) h
  simpa only [← F.add_assoc, F.add_left_neg, F.zero_add] using e

def pullSpace {X Y : Type} (S : VSpace F Y) (f : X → Y) (inj : Function.Injective f)
    (z : X) (add : X → X → X) (neg : X → X) (smul : K → X → X)
    (hz : f z = S.zero) (ha : ∀ x y, f (add x y) = S.add (f x) (f y))
    (hn : ∀ x, f (neg x) = S.neg (f x))
    (hs : ∀ a x, f (smul a x) = S.smul a (f x)) : VSpace F X where
  zero := z
  add := add
  neg := neg
  smul := smul
  add_assoc := fun _ _ _ => inj (by simp only [ha, S.add_assoc])
  zero_add := fun _ => inj (by simp only [ha, hz, S.zero_add])
  add_zero := fun _ => inj (by simp only [ha, hz, S.add_zero])
  add_left_neg := fun _ => inj (by simp only [ha, hn, hz, S.add_left_neg])
  add_comm := fun _ _ => inj (by simp only [ha]; apply S.add_comm)
  one_smul := fun _ => inj (by simp only [hs, S.one_smul])
  mul_smul := fun _ _ _ => inj (by simp only [hs, S.mul_smul])
  smul_add := fun _ _ _ => inj (by simp only [ha, hs, S.smul_add])
  add_smul := fun _ _ _ => inj (by simp only [ha, hs, S.add_smul])

lemma aug_criterion (J : LinMap VA VB) (lam : LinFunc VB)
    (h : HasCorankOne J lam) (v : B) :
    InIm J v ↔ ¬ Function.Surjective (augMap J v) := by
  have hj (u : A) : lam.toFun (J.toFun u) = F.zero := (h.2 _).mp ⟨u, rfl⟩
  constructor
  · intro hv surj
    obtain ⟨w, hw⟩ := h.1
    obtain ⟨⟨u, t⟩, ht⟩ := surj w
    apply hw
    rw [← ht]
    change lam.toFun (VB.add (J.toFun u) (VB.smul t v)) = F.zero
    rw [lam.map_add, lam.map_smul, hj, (h.2 v).mp hv, field_mul_zero, F.zero_add]
  · intro hn
    by_contra hv
    have hv0 : lam.toFun v ≠ F.zero := fun e => hv ((h.2 v).mpr e)
    apply hn
    intro w
    let t := F.mul (lam.toFun w) (F.inv (lam.toFun v))
    have ht : lam.toFun (VB.smul t v) = lam.toFun w := by
      rw [lam.map_smul]
      change F.mul (F.mul (lam.toFun w) (F.inv (lam.toFun v))) (lam.toFun v) = _
      rw [F.mul_assoc, F.mul_comm (F.inv (lam.toFun v)), F.mul_inv_cancel _ hv0, F.mul_one]
    obtain ⟨u, hu⟩ := (h.2 _).mpr ((scalar_diff VB lam.toFun lam.map_add _ _).mpr ht.symm)
    refine ⟨(u, t), ?_⟩
    change VB.add (J.toFun u) (VB.smul t v) = w
    rw [hu, VB.add_assoc, VB.add_left_neg, VB.add_zero]

end OMA.P_mo_100636

open OMA.P_mo_100636

theorem OMA.solution : type_of% @OMA.S_mo_100636.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K A B T F VA VB VT df delta surj ex
    have he (x y : B) : CokerRel df x y ↔ delta.toFun x = delta.toFun y :=
      (ex _).symm.trans (lin_diff delta x y)
    let f : Coker df → T := Quot.lift delta.toFun (fun x y h => (he x y).mp h)
    have bij : Function.Bijective f := by
      constructor
      · intro x y
        induction x using Quot.ind with
        | mk a =>
          induction y using Quot.ind with
          | mk b => exact fun h => Quot.sound ((he a b).mpr h)
      · intro t
        obtain ⟨b, rfl⟩ := surj t
        exact ⟨Quot.mk _ b, rfl⟩
    let e := Equiv.ofBijective f bij
    let S := pullSpace VT e e.injective (e.symm VT.zero)
      (fun x y => e.symm (VT.add (e x) (e y))) (fun x => e.symm (VT.neg (e x)))
      (fun a x => e.symm (VT.smul a (e x))) (e.apply_symm_apply _)
      (fun _ _ => e.apply_symm_apply _) (fun _ => e.apply_symm_apply _)
      (fun _ _ => e.apply_symm_apply _)
    exact ⟨S, ⟨e, fun _ _ => e.apply_symm_apply _, fun _ _ => e.apply_symm_apply _⟩, bij, fun _ => rfl⟩
  · intro K E A B F VE VA VB piE df surj b
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨piE.toFun x, hx⟩
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := surj a
      exact ⟨x, ha⟩
  · intro K H1X H1T T L F VX VH VT VL leray alpha rho hb ha he
    let g := compLin alpha leray
    have existsPre (x : T) (hx : InKer rho x) : ∃ y, g.toFun y = x := by
      obtain ⟨z, rfl⟩ := (he x).mpr hx
      obtain ⟨y, rfl⟩ := hb.2 z
      exact ⟨y, rfl⟩
    let f : H1X → KerSub rho := fun x => ⟨g.toFun x, (he _).mp ⟨_, rfl⟩⟩
    have bij : Function.Bijective f :=
      ⟨fun _ _ h => hb.1 (ha (congrArg Subtype.val h)),
       fun x => (existsPre x.val x.property).imp (fun _ h => Subtype.ext h)⟩
    let e := Equiv.ofBijective f bij
    let S := pullSpace VX e.symm e.symm.injective (e VX.zero)
      (fun x y => e (VX.add (e.symm x) (e.symm y))) (fun x => e (VX.neg (e.symm x)))
      (fun a x => e (VX.smul a (e.symm x))) (e.symm_apply_apply _)
      (fun _ _ => e.symm_apply_apply _) (fun _ => e.symm_apply_apply _)
      (fun _ _ => e.symm_apply_apply _)
    exact ⟨S, ⟨e, fun x y => congrArg e (by simp), fun a x => congrArg e (by simp)⟩, bij, fun _ => rfl⟩
  · intro K U V F VU VV J lam h v
    exact ⟨h.2 v, aug_criterion J lam h v⟩
  · intro K A B I U V F VA VB VU VV df ev J lam h he
    let f (b : B) (p : I) := (lam p).toFun ((ev p).toFun b)
    have hadd (p : I) (x y : B) : f (VB.add x y) p = F.add (f x p) (f y p) := by
      dsimp [f]
      rw [(ev p).map_add, (lam p).map_add]
    refine ⟨Quot.lift f ?_, fun _ _ => rfl, ?_⟩
    · rintro x y ⟨a, ha⟩
      funext p
      apply (scalar_diff VB (fun b => f b p) (hadd p) x y).mp
      change (lam p).toFun ((ev p).toFun (VB.add x (VB.neg y))) = F.zero
      rw [← ha]
      exact ((h p).2 _).mp (he p a)
    · intro b
      exact forall_congr' (fun p => ((h p).2 _).symm.trans (aug_criterion (J p) (lam p) (h p) _))
  · have hc : HasCorankOne J_rank1 lam_proj2 := by
      refine ⟨⟨(0, 1), by decide⟩, ?_⟩
      rintro ⟨x, y⟩
      constructor
      · rintro ⟨u, hu⟩
        exact (congrArg Prod.snd hu).symm
      · intro h
        change y = 0 at h
        subst y
        exact ⟨(x, 0), rfl⟩
    have hi : InIm J_rank1 (1, 0) := ⟨(1, 0), rfl⟩
    have ho : ¬ InIm J_rank1 (0, 1) := fun h => by
      have e : (1 : Fin 3) = 0 := (hc.2 _).mp h
      cases e
    refine ⟨hc, hi, (aug_criterion _ _ hc _).mp hi, ho, ?_, ?_, ?_⟩
    · rintro ⟨x, y⟩
      exact ⟨((x, 0), y), by fin_cases x <;> fin_cases y <;> rfl⟩
    · rintro ⟨u, hu⟩
      have e : (0 : Fin 3) = 1 := congrArg Prod.fst hu
      cases e
    · intro hs
      obtain ⟨⟨u, t⟩, ht⟩ := hs (0, 1)
      have e := congrArg Prod.snd ht
      fin_cases t <;> cases e
