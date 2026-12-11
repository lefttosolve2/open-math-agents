-- Upstream: statements/mo-440197.lean (declaration OMA.S_mo_440197.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_440197
import Mathlib

open OMA.S_mo_440197

namespace SB440197

def compH {A B C : Grp} (g : GrpHom B C) (f : GrpHom A B) : GrpHom A C :=
  ⟨fun x => g.toFun (f.toFun x), fun x y => by rw [f.map_mul, g.map_mul], by rw [f.map_one, g.map_one]⟩

def idH (A : Grp) : GrpHom A A := ⟨id, fun _ _ => rfl, rfl⟩

lemma hom_inv {A B : Grp} (f : GrpHom A B) (a : A.G) : f.toFun (A.inv a) = B.inv (f.toFun a) :=
  calc f.toFun (A.inv a) = B.mul (f.toFun (A.inv a)) B.one := (B.mul_one _).symm
    _ = B.mul (f.toFun (A.inv a)) (B.mul (f.toFun a) (B.inv (f.toFun a))) := by rw [B.mul_inv]
    _ = B.mul (B.mul (f.toFun (A.inv a)) (f.toFun a)) (B.inv (f.toFun a)) := (B.mul_assoc _ _ _).symm
    _ = B.inv (f.toFun a) := by rw [← f.map_mul, A.inv_mul, f.map_one, B.one_mul]

lemma eq_of_mul_inv (A : Grp) {a b : A.G} (h : A.mul a (A.inv b) = A.one) : a = b :=
  calc a = A.mul a A.one := (A.mul_one a).symm
    _ = A.mul a (A.mul (A.inv b) b) := by rw [A.inv_mul]
    _ = A.mul (A.mul a (A.inv b)) b := (A.mul_assoc _ _ _).symm
    _ = b := by rw [h, A.one_mul]

lemma bij_LES (L : FiberBundleLES) (h : ∀ a : L.pi1F.G, L.incl.toFun a = L.pi1E.one) :
    Function.Bijective L.proj.toFun := by
  refine ⟨fun e1 e2 he => ?_, fun b => ⟨L.proj_lift b, L.proj_lift_spec b⟩⟩
  apply eq_of_mul_inv
  have h1 : L.proj.toFun (L.pi1E.mul e1 (L.pi1E.inv e2)) = L.pi1B.one := by
    rw [L.proj.map_mul, hom_inv, he, L.pi1B.mul_inv]
  obtain ⟨a, ha⟩ := (L.exact_E _).1 h1
  rw [← ha, h]

lemma part1 {K G1 G2 P : Grp} (f : GrpHom K G1) (g : GrpIso K G2)
    (i1 : GrpHom G1 P) (i2 : GrpHom G2 P) (hp : IsGrpPushout f g.toHom i1 i2) :
    Function.Bijective i1.toFun := by
  obtain ⟨hc, hu⟩ := hp
  obtain ⟨u, hu1, hu2, _⟩ := hu G1 (idH G1) (compH f g.invHom)
    (fun k => (congrArg f.toFun (g.left_inv k)).symm)
  obtain ⟨w, _, _, hw⟩ := hu P i1 i2 hc
  refine ⟨fun x y h => (hu1 x).symm.trans ((congrArg u.toFun h).trans (hu1 y)), fun p => ⟨u.toFun p, ?_⟩⟩
  have e1 := hw (compH i1 u) (fun x => congrArg i1.toFun (hu1 x))
    (fun y => (congrArg i1.toFun (hu2 y)).trans ((hc _).trans (congrArg i2.toFun (g.right_inv y)))) p
  have e2 := hw (idH P) (fun _ => rfl) (fun _ => rfl) p
  exact e1.trans e2.symm

lemma tri_bij {X Y E E' : Grp} (h : X = Y) (hE : E = E') (p : GrpHom E X) (q : E'.G → Y.G)
    (hq : ∀ e, q e = h ▸ p.toFun (hE.symm ▸ e)) (hp : Function.Bijective p.toFun) :
    Function.Bijective q := by
  subst h hE
  have : q = p.toFun := funext hq
  rw [this]
  exact hp

lemma iso_of_bij {A B : Grp} (f : GrpHom A B) (hf : Function.Bijective f.toFun) :
    ∃ g : GrpIso A B, g.toHom = f := by
  let e := Equiv.ofBijective f.toFun hf
  refine ⟨⟨f, ⟨e.symm, fun x y => e.injective ?_, e.injective ?_⟩, e.symm_apply_apply,
    e.apply_symm_apply⟩, rfl⟩
  · show f.toFun (e.symm (B.mul x y)) = f.toFun (A.mul (e.symm x) (e.symm y))
    rw [f.map_mul]
    show e (e.symm (B.mul x y)) = B.mul (e (e.symm x)) (e (e.symm y))
    simp only [Equiv.apply_symm_apply]
  · show e (e.symm B.one) = f.toFun A.one
    rw [Equiv.apply_symm_apply, f.map_one]

lemma bij_pushout {K G1 G2 P : Grp} (f : GrpHom K G1) (g : GrpHom K G2)
    (i1 : GrpHom G1 P) (i2 : GrpHom G2 P) (hp : IsGrpPushout f g i1 i2)
    (hg : Function.Bijective g.toFun) : Function.Bijective i1.toFun := by
  obtain ⟨g', hg'⟩ := iso_of_bij g hg
  subst hg'
  exact part1 f g' i1 i2 hp

lemma part3 (D : BlowUpPi1Data) :
    Function.Bijective D.pS.toFun ∧
    Function.Bijective D.pE.toFun ∧
    Function.Bijective D.qE.toFun ∧
    Function.Bijective D.iU.toFun ∧
    Function.Bijective D.iU'.toFun ∧
    Function.Bijective D.piStar.toFun ∧
    (IsTrivialGrp D.pi1M ↔ IsTrivialGrp D.pi1M') := by
  have bS := tri_bij D.sphere_B D.sphere_E D.sphereBundle.proj D.pS.toFun D.pS_eq
    (bij_LES _ fun a => by rw [D.sphere_fiber_trivial a, D.sphereBundle.incl.map_one])
  have bE := tri_bij D.proj_B D.proj_E D.projBundle.proj D.pE.toFun D.pE_eq
    (bij_LES _ fun a => by rw [D.proj_fiber_trivial a, D.projBundle.incl.map_one])
  have bQ : Function.Bijective D.qE.toFun := by
    refine ⟨fun a b h => bS.1 ?_, fun e => ?_⟩
    · rw [← D.bundle_comm, ← D.bundle_comm, h]
    · obtain ⟨s, hs⟩ := bS.2 (D.pE.toFun e)
      exact ⟨s, bE.1 (by rw [D.bundle_comm, hs])⟩
  have bU := bij_pushout _ _ _ _ D.svk_M bS
  have bU' := bij_pushout _ _ _ _ D.svk_M' bQ
  have bpsi : Function.Bijective D.psi.toHom.toFun :=
    ⟨fun a b h => by rw [← D.psi.left_inv a, h, D.psi.left_inv],
     fun y => ⟨D.psi.invHom.toFun y, D.psi.right_inv y⟩⟩
  have bP : Function.Bijective D.piStar.toFun := by
    refine ⟨fun m1 m2 h => ?_, fun m => ?_⟩
    · obtain ⟨u1, rfl⟩ := bU'.2 m1
      obtain ⟨u2, rfl⟩ := bU'.2 m2
      rw [D.blowup_comm, D.blowup_comm] at h
      rw [bpsi.1 (bU.1 h)]
    · obtain ⟨x, rfl⟩ := bU.2 m
      obtain ⟨u', rfl⟩ := bpsi.2 x
      exact ⟨D.iU'.toFun u', D.blowup_comm u'⟩
  refine ⟨bS, bE, bQ, bU, bU', bP, ⟨fun hM m' => bP.1 ?_, fun hM' m => ?_⟩⟩
  · rw [hM (D.piStar.toFun m'), D.piStar.map_one]
  · obtain ⟨m', rfl⟩ := bP.2 m
    rw [hM' m', D.piStar.map_one]

def hopf : FiberBundleLES where
  pi2B := intGrp
  pi1F := intGrp
  pi1E := unitGrp
  pi1B := unitGrp
  boundary := idH intGrp
  incl := ⟨fun _ => (), fun _ _ => rfl, rfl⟩
  proj := idH unitGrp
  exact_F := fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  exact_E := fun e => ⟨fun _ => ⟨(0 : Int), rfl⟩, fun _ => rfl⟩
  proj_lift := id
  proj_lift_spec := fun _ => rfl

end SB440197

open SB440197 in
theorem OMA.solution : type_of% @OMA.S_mo_440197.main := by
  refine ⟨fun f g i1 i2 hp => part1 f g i1 i2 hp,
    fun L => ⟨fun hT => bij_LES L fun a => by rw [hT a, L.incl.map_one],
      fun hS => bij_LES L fun a => (L.exact_F a).2 (hS a)⟩, part3, ⟨⟨hopf, rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro h
    have h1 : (1 : Int) = 0 := h (1 : Int)
    omega
  · exact ⟨fun a b _ => rfl, fun b => ⟨b, rfl⟩⟩
  · intro h
    exact Bool.noConfusion (h true : true = false)
  · refine ⟨fun g => ?_⟩
    have h1 := g.left_inv true
    have h2 : g.invHom.toFun (g.toHom.toFun true) = g.invHom.toFun unitGrp.one := rfl
    have h3 := g.invHom.map_one
    exact Bool.noConfusion ((h1.symm.trans (h2.trans h3)) : true = false)
