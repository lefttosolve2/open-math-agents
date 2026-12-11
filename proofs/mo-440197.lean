import OMAStatements.S_mo_440197
import Mathlib

-- Problem: mo-440197
-- Upstream: https://mathoverflow.net/questions/440197
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_440197

open OMA.S_mo_440197

def homId (A : Grp) : GrpHom A A where
  toFun x := x
  map_mul _ _ := rfl
  map_one := rfl

def homComp {A B C : Grp} (g : GrpHom B C) (f : GrpHom A B) : GrpHom A C where
  toFun x := g.toFun (f.toFun x)
  map_mul x y := by rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]

theorem pushoutIso {K G1 G2 P : Grp} (f : GrpHom K G1) (g : GrpIso K G2)
    (i1 : GrpHom G1 P) (i2 : GrpHom G2 P)
    (h : IsGrpPushout f g.toHom i1 i2) : Function.Bijective i1.toFun := by
  obtain ⟨u, hu1, hu2, _⟩ := h.2 G1 (homId G1) (homComp f g.invHom) (by
    intro k
    change f.toFun k = f.toFun (g.invHom.toFun (g.toHom.toFun k))
    rw [g.left_inv])
  obtain ⟨v, _, _, hv⟩ := h.2 P i1 i2 h.1
  have hi := hv (homId P) (by intro x; rfl) (by intro y; rfl)
  have hc := hv (homComp i1 u) (by
    intro x
    change i1.toFun (u.toFun (i1.toFun x)) = i1.toFun x
    rw [hu1]
    rfl) (by
    intro y
    change i1.toFun (u.toFun (i2.toFun y)) = i2.toFun y
    rw [hu2]
    change i1.toFun (f.toFun (g.invHom.toFun y)) = i2.toFun y
    rw [h.1, g.right_inv])
  constructor
  · intro x y he
    calc
      x = u.toFun (i1.toFun x) := (hu1 x).symm
      _ = u.toFun (i1.toFun y) := congrArg u.toFun he
      _ = y := hu1 y
  · intro p
    exact ⟨u.toFun p, (hc p).trans (hi p).symm⟩

noncomputable def isoOfBij {A B : Grp} (f : GrpHom A B)
    (h : Function.Bijective f.toFun) : GrpIso A B := by
  classical
  let v : B.G → A.G := fun y => Classical.choose (h.2 y)
  have hv : ∀ y, f.toFun (v y) = y := fun y => Classical.choose_spec (h.2 y)
  exact {
    toHom := f
    invHom := {
      toFun := v
      map_mul := by
        intro x y
        apply h.1
        rw [hv, f.map_mul, hv, hv]
      map_one := by
        apply h.1
        rw [hv, f.map_one] }
    left_inv := fun x => h.1 (hv (f.toFun x))
    right_inv := hv }

theorem invMap {A B : Grp} (f : GrpHom A B) (x : A.G) :
    f.toFun (A.inv x) = B.inv (f.toFun x) := by
  calc
    f.toFun (A.inv x) = B.mul (f.toFun (A.inv x)) B.one := (B.mul_one _).symm
    _ = B.mul (f.toFun (A.inv x)) (B.mul (f.toFun x) (B.inv (f.toFun x))) := by
      rw [B.mul_inv]
    _ = B.mul (B.mul (f.toFun (A.inv x)) (f.toFun x)) (B.inv (f.toFun x)) :=
      (B.mul_assoc _ _ _).symm
    _ = B.inv (f.toFun x) := by
      rw [← f.map_mul, A.inv_mul, f.map_one, B.one_mul]

theorem injectiveOfKernel {A B : Grp} (f : GrpHom A B)
    (h : ∀ x, f.toFun x = B.one → x = A.one) : Function.Injective f.toFun := by
  intro x y he
  have hk : A.mul (A.inv x) y = A.one := h _ (by
    rw [f.map_mul, invMap, he, B.inv_mul])
  calc
    x = A.mul x A.one := (A.mul_one x).symm
    _ = A.mul x (A.mul (A.inv x) y) := by rw [hk]
    _ = A.mul (A.mul x (A.inv x)) y := (A.mul_assoc _ _ _).symm
    _ = y := by rw [A.mul_inv, A.one_mul]

theorem lesBij (L : FiberBundleLES)
    (h : ∀ a, L.incl.toFun a = L.pi1E.one) : Function.Bijective L.proj.toFun := by
  refine ⟨injectiveOfKernel L.proj ?_, fun b => ⟨L.proj_lift b, L.proj_lift_spec b⟩⟩
  intro e he
  obtain ⟨a, ha⟩ := (L.exact_E e).mp he
  exact ha.symm.trans (h a)

theorem fiberTrivial (L : FiberBundleLES) (h : IsTrivialGrp L.pi1F) :
    Function.Bijective L.proj.toFun :=
  lesBij L (fun a => (congrArg L.incl.toFun (h a)).trans L.incl.map_one)

theorem boundarySurj (L : FiberBundleLES) (h : ∀ a, ∃ b, L.boundary.toFun b = a) :
    Function.Bijective L.proj.toFun :=
  lesBij L (fun a => (L.exact_F a).mpr (h a))

theorem transferBij {A B A' B' : Grp} (f : GrpHom A B) (g : GrpHom A' B')
    (hA : A = A') (hB : B = B')
    (he : ∀ x : A'.G, g.toFun x = hB ▸ f.toFun (hA.symm ▸ x))
    (hf : Function.Bijective f.toFun) : Function.Bijective g.toFun := by
  subst A'
  subst B'
  have hh : g.toFun = f.toFun := funext he
  rwa [hh]

theorem blowup (D : BlowUpPi1Data) :
      Function.Bijective D.pS.toFun ∧
      Function.Bijective D.pE.toFun ∧
      Function.Bijective D.qE.toFun ∧
      Function.Bijective D.iU.toFun ∧
      Function.Bijective D.iU'.toFun ∧
      Function.Bijective D.piStar.toFun ∧
      (IsTrivialGrp D.pi1M ↔ IsTrivialGrp D.pi1M') := by
  have hs := transferBij D.sphereBundle.proj D.pS D.sphere_E D.sphere_B D.pS_eq
    (fiberTrivial _ D.sphere_fiber_trivial)
  have he := transferBij D.projBundle.proj D.pE D.proj_E D.proj_B D.pE_eq
    (fiberTrivial _ D.proj_fiber_trivial)
  have hq : Function.Bijective D.qE.toFun := by
    constructor
    · intro x y hxy
      apply hs.1
      rw [← D.bundle_comm, ← D.bundle_comm, hxy]
    · intro y
      obtain ⟨x, hx⟩ := hs.2 (D.pE.toFun y)
      exact ⟨x, he.1 ((D.bundle_comm x).trans hx)⟩
  have hu : Function.Bijective D.iU.toFun :=
    pushoutIso D.fM (isoOfBij D.pS hs) D.iU D.iC D.svk_M
  have hu' : Function.Bijective D.iU'.toFun :=
    pushoutIso D.fM' (isoOfBij D.qE hq) D.iU' D.iE D.svk_M'
  have hpi : Function.Bijective D.piStar.toFun := by
    constructor
    · intro x y hxy
      obtain ⟨u, rfl⟩ := hu'.2 x
      obtain ⟨v, rfl⟩ := hu'.2 y
      rw [D.blowup_comm, D.blowup_comm] at hxy
      have h := hu.1 hxy
      have h' := congrArg D.psi.invHom.toFun h
      rw [D.psi.left_inv, D.psi.left_inv] at h'
      rw [h']
    · intro y
      obtain ⟨u, rfl⟩ := hu.2 y
      refine ⟨D.iU'.toFun (D.psi.invHom.toFun u), ?_⟩
      rw [D.blowup_comm, D.psi.right_inv]
  refine ⟨hs, he, hq, hu, hu', hpi, ?_⟩
  constructor
  · intro h x
    apply hpi.1
    rw [D.piStar.map_one]
    exact h _
  · intro h y
    obtain ⟨x, rfl⟩ := hpi.2 y
    rw [h x, D.piStar.map_one]

def toUnit (A : Grp) : GrpHom A unitGrp where
  toFun _ := ()
  map_mul _ _ := rfl
  map_one := rfl

def hopf : FiberBundleLES where
  pi2B := intGrp
  pi1F := intGrp
  pi1E := unitGrp
  pi1B := unitGrp
  boundary := homId intGrp
  incl := toUnit intGrp
  proj := homId unitGrp
  exact_F a := ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  exact_E e := ⟨fun _ => ⟨intGrp.one, by cases e; rfl⟩, fun _ => by cases e; rfl⟩
  proj_lift b := b
  proj_lift_spec _ := rfl

theorem intNontrivial : ¬ IsTrivialGrp intGrp := by
  intro h
  have h' : (1 : Int) = 0 := h (1 : Int)
  omega

theorem z2Nontrivial : ¬ IsTrivialGrp z2Grp := by
  intro h
  have h' : true = false := h true
  cases h'

theorem z2NoIso : IsEmpty (GrpIso z2Grp unitGrp) := by
  constructor
  intro g
  apply z2Nontrivial
  intro a
  have h : g.toHom.toFun a = g.toHom.toFun z2Grp.one := @Subsingleton.elim Unit inferInstance _ _
  have h' := congrArg g.invHom.toFun h
  rwa [g.left_inv, g.left_inv] at h'

end OMA.Aux_mo_440197

theorem OMA.solution : type_of% @OMA.S_mo_440197.main := by
  open OMA.S_mo_440197 OMA.Aux_mo_440197 in
  exact ⟨@pushoutIso, fun L => ⟨fiberTrivial L, boundarySurj L⟩, blowup,
    ⟨⟨hopf, rfl, rfl, rfl, rfl, intNontrivial, Function.bijective_id⟩,
      z2Nontrivial, z2NoIso⟩⟩
