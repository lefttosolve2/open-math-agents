-- Upstream: statements/mo-434953.lean (declaration OMA.S_mo_434953.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_434953
import Mathlib

namespace OMA.P434953
open OMA.S_mo_434953

instance instZ (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance instA (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance instN (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun x => (A.add_comm x A.zero).trans (A.zero_add x)
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_eq (A : AbGroup) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem neg_eq (A : AbGroup) (x : A.Carrier) : A.neg x = -x := rfl
theorem zero_eq (A : AbGroup) : A.zero = 0 := rfl
theorem sub_eq' {A : AbGroup} (x y : A.Carrier) : abSub x y = x - y :=
  (sub_eq_add_neg x y).symm

def toAMH {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun (fun x y => f.map_add x y)

theorem hadd {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem hzero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := (toAMH f).map_zero
theorem hsub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toAMH f).map_sub x y

theorem lin {G : Type} [AddCommGroup G] {a b x y : G} (h : x = y) (e : a - b = x - y) :
    a = b := by
  rw [h, sub_self] at e
  exact sub_eq_zero.mp e

variable {RI : RealWithInt} (D : SphereBundleData RI)

theorem wd (y1 y2 : D.C2n1S.Carrier) (w1 w2 : D.C2nM.Carrier)
    (h1 : D.d1S.toFun y1 = 0) (h2 : D.d1S.toFun y2 = 0)
    (he : D.pi1.toFun y1 + D.d2M.toFun w1 = D.pi1.toFun y2 + D.d2M.toFun w2) :
    ∃ k : Int, (D.Q.toFun y1 + D.P.toFun w1) - (D.Q.toFun y2 + D.P.toFun w2) =
      RI.iota.toFun k := by
  obtain ⟨τ, hτ⟩ := D.pi2_surj (w1 - w2)
  have hv1 : D.d1S.toFun (y1 - y2 + D.d2S.toFun τ) = 0 := by
    rw [hadd, hsub, h1, h2, D.dS_sq τ, zero_eq, sub_self, add_zero]
  have he' := sub_eq_zero.mpr he
  have hv2 : D.pi1.toFun (y1 - y2 + D.d2S.toFun τ) = 0 := by
    rw [hadd, hsub, D.pi_comm2, hτ, hsub, ← he']
    abel
  refine ⟨D.u.toFun (y1 - y2 + D.d2S.toFun τ), ?_⟩
  rw [← D.fiber_norm _ hv1 hv2, hadd, hsub, D.dQ_eq_piP, hτ, hsub]
  abel

theorem key2 (w : D.C2nM.Carrier) :
    D.Q.toFun (D.s1.toFun (D.d2M.toFun w)) - D.P.toFun w =
      RI.iota.toFun (D.u.toFun (D.s1.toFun (D.d2M.toFun w))) - RI.iota.toFun (D.e.toFun w) := by
  obtain ⟨τ, hτ⟩ := D.pi2_surj w
  have hv1 : D.d1S.toFun (D.s1.toFun (D.d2M.toFun w) - D.d2S.toFun τ) = 0 := by
    rw [hsub, D.s1_cycle _ (D.dM_sq w), D.dS_sq τ, zero_eq, sub_self]
  have hv2 : D.pi1.toFun (D.s1.toFun (D.d2M.toFun w) - D.d2S.toFun τ) = 0 := by
    rw [hsub, D.pi1_s1, D.pi_comm2, hτ, sub_self]
  have hf := D.fiber_norm _ hv1 hv2
  rw [hsub, hsub, hsub, D.dQ_eq_piP, D.du_eq_pie, hτ] at hf
  exact hf

theorem t1bd (w : D.C2nM.Carrier) :
    (liftT1 D).toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun (D.e.toFun w)) := by
  show abSub _ _ = _
  rw [sub_eq', sub_eq']
  exact lin (key2 D w) (by abel)

def iotaW : AbHom intGroup intGroup :=
  ⟨fun k => intGroup.add k k, fun (x y : Int) => by
    change (x + y) + (x + y) = (x + x) + (y + y); omega⟩

def RIw : RealWithInt :=
  ⟨intGroup, iotaW, fun (m n : Int) h => by change m + m = n + n at h; omega⟩

def idH (A : AbGroup) : AbHom A A := ⟨id, fun _ _ => rfl⟩
def zH (A B : AbGroup) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm⟩

def Dw : SphereBundleData RIw where
  C2nM := intGroup
  C2n1M := intGroup
  C2n2M := intGroup
  d2M := idH _
  d1M := zH _ _
  dM_sq := fun _ => rfl
  C2nS := intGroup
  C2n1S := intGroup
  C2n2S := intGroup
  d2S := idH _
  d1S := zH _ _
  dS_sq := fun _ => rfl
  pi2 := idH _
  pi1 := idH _
  pi0 := idH _
  pi_comm2 := fun _ => rfl
  pi_comm1 := fun _ => rfl
  Q := idH intGroup
  P := idH intGroup
  dQ_eq_piP := fun _ => rfl
  u := idH _
  e := idH _
  du_eq_pie := fun _ => rfl
  fiber_norm := fun v _ h => by
    change v = (0 : Int) at h
    subst h
    rfl
  s1 := idH _
  pi1_s1 := fun _ => rfl
  s1_cycle := fun _ _ => rfl
  pi2_surj := fun w => ⟨w, rfl⟩
  cycleRetract := idH _
  retract_cycle := fun _ => rfl
  retract_id_on_cycle := fun _ _ => rfl

theorem main_proof : type_of% @S_mo_434953.main := by
  refine ⟨fun RI D => ⟨?_, ?_, ⟨?_, t1bd D⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro z hz
    refine ⟨D.s1.toFun z, 0, D.s1_cycle z hz, ?_⟩
    rw [add_eq, hzero, add_zero, D.pi1_s1]
  · intro z y1 y2 w1 w2 h1 h2 e1 e2
    obtain ⟨k, hk⟩ := wd D y1 y2 w1 w2 h1 h2 (by rw [← add_eq, ← add_eq, ← e1, ← e2])
    exact ⟨k, by rw [sub_eq']; exact hk⟩
  · intro z y w hz hy e
    obtain ⟨k, hk⟩ := wd D (D.s1.toFun z) y 0 w (D.s1_cycle z hz) hy
      (by rw [hzero, add_zero, D.pi1_s1, ← add_eq]; exact e)
    refine ⟨(show intGroup.Carrier from k) - D.u.toFun (D.s1.toFun z), ?_⟩
    show abSub (abSub _ _) _ = _
    rw [sub_eq', sub_eq', hsub, ← hk, hzero, csRaw, add_eq]
    abel
  · intro z y w hz hy e
    obtain ⟨k, hk⟩ := wd D (D.s1.toFun z) y 0 w (D.s1_cycle z hz) hy
      (by rw [hzero, add_zero, D.pi1_s1, ← add_eq]; exact e)
    refine ⟨k, ?_⟩
    show abSub (D.Q.toFun (D.s1.toFun z)) _ = _
    rw [sub_eq', ← hk, hzero, add_zero, csRaw, add_eq]
  · intro w
    show D.Q.toFun (D.s1.toFun (D.d2M.toFun w)) = abSub _ (RI.iota.toFun (abSub _ _))
    rw [sub_eq', sub_eq', hsub]
    exact lin (key2 D w) (by abel)
  · refine ⟨⟨fun x => intGroup.neg (D.u.toFun (D.s1.toFun x)), fun x y => ?_⟩, fun w => ?_⟩
    · simp only [neg_eq, add_eq]
      rw [hadd, hadd, neg_add]
    · show abSub (abSub _ _) _ = intGroup.neg _
      rw [sub_eq', sub_eq', neg_eq]
      abel
  · intro T c diffInt hT hc
    have dadd : ∀ a b : D.C2n1M.Carrier, D.d1M.toFun a = 0 → D.d1M.toFun b = 0 →
        diffInt (a + b) = intGroup.add (diffInt a) (diffInt b) := by
      intro a b ha hb
      apply RI.iota_inj
      rw [show RI.iota.toFun (intGroup.add (diffInt a) (diffInt b)) =
          RI.iota.toFun (diffInt a) + RI.iota.toFun (diffInt b) from RI.iota.map_add _ _,
        ← hT a ha, ← hT b hb,
        ← hT (a + b) (by rw [hadd, ha, hb, add_zero]; rfl), sub_eq', sub_eq', sub_eq',
        hadd, hadd]
      abel
    refine ⟨⟨fun x => intGroup.neg (diffInt (D.cycleRetract.toFun x)), fun x y => ?_⟩,
      fun w => ?_⟩
    · show intGroup.neg (diffInt (D.cycleRetract.toFun (x + y))) = intGroup.add _ _
      rw [hadd, dadd _ _ (D.retract_cycle x) (D.retract_cycle y)]
      generalize diffInt (D.cycleRetract.toFun x) = p
      generalize diffInt (D.cycleRetract.toFun y) = q
      change -(p + q) = -p + -q
      omega
    · show abSub _ _ = intGroup.neg (diffInt (D.cycleRetract.toFun (D.d2M.toFun w)))
      rw [D.retract_id_on_cycle _ (D.dM_sq w)]
      have h1 := hT _ (D.dM_sq w)
      rw [hc w, t1bd D w, sub_eq', sub_eq', sub_eq'] at h1
      have h2 : RI.iota.toFun (diffInt (D.d2M.toFun w)) =
          RI.iota.toFun (D.e.toFun w - c.toFun w) := by
        rw [← h1, hsub]; abel
      rw [RI.iota_inj _ _ h2, sub_eq', neg_eq, neg_sub]
  · refine ⟨RIw, Dw, (1 : Int), (1 : Int), by change (1 : Int) ≠ 0; omega, rfl, ?_⟩
    rintro ⟨k, hk⟩
    change (1 : Int) + -0 = k + k at hk
    omega

end OMA.P434953

theorem OMA.solution : type_of% @OMA.S_mo_434953.main := OMA.P434953.main_proof
