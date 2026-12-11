import OMAStatements.S_mo_159084
import Mathlib

-- Problem: mo-159084
-- Upstream: https://mathoverflow.net/questions/159084
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_159084
open OMA.S_mo_159084

abbrev grpInst (G : Grp) : Group G.Carrier := by
  letI : Mul G.Carrier := ⟨G.mul⟩
  letI : One G.Carrier := ⟨G.one⟩
  letI : Inv G.Carrier := ⟨G.inv⟩
  exact Group.ofLeftAxioms G.mul_assoc G.one_mul G.inv_mul

theorem inverseOne (G : Grp) : G.inv G.one = G.one := by
  let _ := grpInst G
  exact inv_one

theorem inverseInverse (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  let _ := grpInst G
  exact inv_inv a

theorem inverseMul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  let _ := grpInst G
  exact mul_inv_rev a b

theorem actInverseMul {G : Grp} (X : GAction G) (a b : G.Carrier) (x : X.Carrier) :
    X.act (G.inv (G.mul a b)) x = X.act (G.inv b) (X.act (G.inv a) x) := by
  rw [inverseMul, X.act_mul]

theorem actInverseOne {G : Grp} (X : GAction G) (x : X.Carrier) :
    X.act (G.inv G.one) x = x := by
  rw [inverseOne, X.act_one]

theorem actInverseInverse {G : Grp} (X : GAction G) (g : G.Carrier) (x : X.Carrier) :
    X.act (G.inv (G.inv g)) x = X.act g x := by
  rw [inverseInverse]

theorem sigmaTransport {Y : Type} {F : Y → Type} {x y : Y}
    {v : F x} {w : F y} (h : x = y) :
    (⟨x, v⟩ : Sigma F) = ⟨y, w⟩ ↔ h ▸ v = w := by
  subst y
  simp

def cMap {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (g : G.Carrier) (p : Sigma F) : Sigma F :=
  ⟨X.act (G.inv g) p.1, θ.theta g p.1 p.2⟩

theorem cMap_one {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (p : Sigma F) :
    cMap θ G.one p = p := by
  rcases p with ⟨x,v⟩
  exact (sigmaTransport (actInverseOne X x)).2 (θ.norm x v _)

theorem cMap_mul {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (a b : G.Carrier) (p : Sigma F) :
    cMap θ (G.mul a b) p = cMap θ b (cMap θ a p) := by
  exact (sigmaTransport (actInverseMul X a b p.1)).2 (θ.cocycle a b p.1 p.2 _).symm

def aMap {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (α : EquivBundleAction X F) (g : G.Carrier) (p : Sigma F) : Sigma F :=
  ⟨X.act g p.1, α.lift g p.1 p.2⟩

theorem aMap_one {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (α : EquivBundleAction X F) (p : Sigma F) :
    aMap α G.one p = p := by
  rcases p with ⟨x,v⟩
  exact (sigmaTransport (X.act_one x)).2 (α.lift_one x v)

theorem aMap_mul {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (α : EquivBundleAction X F) (a b : G.Carrier) (p : Sigma F) :
    aMap α (G.mul a b) p = aMap α a (aMap α b p) := by
  symm
  exact (sigmaTransport (X.act_mul a b p.1).symm).2 (α.lift_mul a b p.1 p.2).symm

def tLift {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (g : G.Carrier) (x : X.Carrier) (v : F x) : F (X.act g x) :=
  actInverseInverse X g x ▸ θ.theta (G.inv g) x v

def tMap {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (g : G.Carrier) (p : Sigma F) : Sigma F :=
  ⟨X.act g p.1, tLift θ g p.1 p.2⟩

theorem tMap_eq {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (g : G.Carrier) (p : Sigma F) :
    tMap θ g p = cMap θ (G.inv g) p := by
  symm
  exact (sigmaTransport (actInverseInverse X g p.1)).2 rfl

def toAct {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) : EquivBundleAction X F where
  lift := tLift θ
  lift_one := by
    intro x v
    apply (sigmaTransport (X.act_one x)).1
    change tMap θ G.one ⟨x,v⟩ = ⟨x,v⟩
    rw [tMap_eq, inverseOne, cMap_one]
  lift_mul := by
    intro a b x v
    symm
    apply (sigmaTransport (X.act_mul a b x).symm).1
    change tMap θ a (tMap θ b ⟨x,v⟩) = tMap θ (G.mul a b) ⟨x,v⟩
    simp only [tMap_eq, inverseMul, cMap_mul]

def ofAct {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (α : EquivBundleAction X F) : EquivCocycle X F where
  theta := fun g x v => α.lift (G.inv g) x v
  cocycle := by
    intro a b x v h
    symm
    apply (sigmaTransport h).1
    change aMap α (G.inv (G.mul a b)) ⟨x,v⟩ =
      aMap α (G.inv b) (aMap α (G.inv a) ⟨x,v⟩)
    rw [inverseMul, aMap_mul]
  norm := by
    intro x v h
    apply (sigmaTransport h).1
    change aMap α (G.inv G.one) ⟨x,v⟩ = ⟨x,v⟩
    rw [inverseOne, aMap_one]

theorem cMap_injective {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    {θ ψ : EquivCocycle X F} (h : ∀ g p, cMap θ g p = cMap ψ g p) : θ = ψ := by
  have htheta : θ.theta = ψ.theta := by
    funext g x v
    exact eq_of_heq (Sigma.mk.inj (h g ⟨x,v⟩)).2
  cases θ
  cases ψ
  cases htheta
  rfl

theorem aMap_injective {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    {α β : EquivBundleAction X F} (h : ∀ g p, aMap α g p = aMap β g p) : α = β := by
  have hlift : α.lift = β.lift := by
    funext g x v
    exact eq_of_heq (Sigma.mk.inj (h g ⟨x,v⟩)).2
  cases α
  cases β
  cases hlift
  rfl

theorem ofAct_toAct {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) : ofAct (toAct θ) = θ := by
  apply cMap_injective
  intro g p
  change tMap θ (G.inv g) p = cMap θ g p
  rw [tMap_eq, inverseInverse]

theorem toAct_ofAct {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (α : EquivBundleAction X F) : toAct (ofAct α) = α := by
  apply aMap_injective
  intro g p
  change tMap (ofAct α) g p = aMap α g p
  rw [tMap_eq]
  change aMap α (G.inv (G.inv g)) p = aMap α g p
  rw [inverseInverse]

theorem cMap_inverse₁ {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (g : G.Carrier) (p : Sigma F) :
    cMap θ (G.inv g) (cMap θ g p) = p := by
  rw [← cMap_mul, G.mul_inv, cMap_one]

theorem cMap_inverse₂ {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (g : G.Carrier) (p : Sigma F) :
    cMap θ g (cMap θ (G.inv g) p) = p := by
  rw [← cMap_mul, G.inv_mul, cMap_one]


theorem cocycleOne {G : Grp} {A : GGroup G} (α : Cocycle1 A) :
    α.val G.one = A.grp.one := by
  let _ := grpInst A.grp
  have h := α.cocycle G.one G.one
  rw [G.one_mul, A.act_one] at h
  change α.val G.one = α.val G.one * α.val G.one at h
  change α.val G.one = 1
  apply mul_left_cancel (a := α.val G.one)
  simpa only [mul_one] using h.symm

theorem actInv {G : Grp} (A : GGroup G) (g : G.Carrier) (a : A.grp.Carrier) :
    A.act g (A.grp.inv a) = A.grp.inv (A.act g a) := by
  let _ := grpInst A.grp
  have h : A.grp.mul (A.act g a) (A.act g (A.grp.inv a)) = A.grp.one := by
    rw [← A.act_hom_mul, A.grp.mul_inv, A.act_hom_one]
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem cohomRefl {G : Grp} {A : GGroup G} (α : Cocycle1 A) :
    Cohomologous α α := by
  refine ⟨A.grp.one, fun g => ?_⟩
  rw [inverseOne, A.act_hom_one, A.grp.one_mul, A.grp.mul_one]

theorem cohomSymm {G : Grp} {A : GGroup G} (α β : Cocycle1 A) :
    Cohomologous α β → Cohomologous β α := by
  rintro ⟨a, ha⟩
  refine ⟨A.grp.inv a, fun g => ?_⟩
  rw [inverseInverse, ha g, actInv]
  let _ := grpInst A.grp
  change α.val g = a * ((a⁻¹ * (α.val g * A.act g a)) * (A.act g a)⁻¹)
  simp [mul_assoc]

theorem cohomTrans {G : Grp} {A : GGroup G} (α β γ : Cocycle1 A) :
    Cohomologous α β → Cohomologous β γ → Cohomologous α γ := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨A.grp.mul a b, fun g => ?_⟩
  rw [hb g, ha g, inverseMul, A.act_hom_mul]
  let _ := grpInst A.grp
  change b⁻¹ * ((a⁻¹ * (α.val g * A.act g a)) * A.act g b) =
    (b⁻¹ * a⁻¹) * (α.val g * (A.act g a * A.act g b))
  simp only [mul_assoc]

abbrev abGroup {G : Grp} (A : AbGMod G) : AddCommGroup A.Carrier := by
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  exact { AddGroup.ofLeftAxioms A.add_assoc A.zero_add
      (fun a => (A.add_comm (A.neg a) a).trans (A.add_neg a)) with
    add_comm := A.add_comm }

theorem delta10 {G : Grp} (A : AbGMod G) (a : A.Carrier) (g h : G.Carrier) :
    delta1 A (delta0 A a) g h = A.zero := by
  simp only [delta1, delta0, A.act_add, A.act_neg, ← A.act_mul]
  let _ := abGroup A
  change (A.act (G.mul g h) a + -(A.act g a)) +
    -(A.act (G.mul g h) a + -a) + (A.act g a + -a) = 0
  abel

theorem delta21 {G : Grp} (A : AbGMod G) (f : G.Carrier → A.Carrier)
    (g h k : G.Carrier) : delta2 A (delta1 A f) g h k = A.zero := by
  simp only [delta2, delta1, A.act_add, A.act_neg, ← A.act_mul, G.mul_assoc]
  let _ := abGroup A
  change ((A.act (G.mul g h) (f k) + -(A.act g (f (G.mul h k))) +
    A.act g (f h) + -(A.act (G.mul g h) (f k) +
      -(f (G.mul g (G.mul h k))) + f (G.mul g h))) +
    (A.act g (f (G.mul h k)) + -(f (G.mul g (G.mul h k))) + f g)) +
    -(A.act g (f h) + -(f (G.mul g h)) + f g) = 0
  abel

theorem deltaKernel {G : Grp} (A : AbGMod G) (f : G.Carrier → A.Carrier) :
    (∀ g h, delta1 A f g h = A.zero) ↔
      (∀ g h, f (G.mul g h) = A.add (f g) (A.act g (f h))) := by
  let _ := abGroup A
  constructor
  · intro hh g h
    have he := hh g h
    change A.act g (f h) + -(f (G.mul g h)) + f g = 0 at he
    change f (G.mul g h) = f g + A.act g (f h)
    have h0 : f (G.mul g h) + (A.act g (f h) + -(f (G.mul g h)) + f g) =
      f g + A.act g (f h) := by abel
    simpa only [he, add_zero] using h0
  · intro hh g h
    unfold delta1
    rw [hh]
    change A.act g (f h) + -(f g + A.act g (f h)) + f g = 0
    abel

end OMA.Aux_mo_159084

open OMA.S_mo_159084 OMA.Aux_mo_159084 in
theorem OMA.solution : type_of% @OMA.S_mo_159084.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨actInverseOne X x, rfl⟩
    · rintro ⟨a,b,x⟩
      exact ⟨actInverseMul X a b x, rfl, rfl⟩
    · rintro ⟨a,b,c,x⟩
      refine ⟨?_, rfl, rfl, ?_, rfl, rfl⟩
      · simp only [d20, d31, d30, actInverseMul]
      · simp only [d21, d32, d31, G.mul_assoc]
  · intro G X F
    constructor
    · intro θ g x v h₁ h₂
      exact ⟨(sigmaTransport h₁).1 (cMap_inverse₁ θ g ⟨x,v⟩),
        (sigmaTransport h₂).1 (cMap_inverse₂ θ g ⟨x,v⟩)⟩
    · exact ⟨toAct, ofAct, ofAct_toAct, toAct_ofAct⟩
  · intro G A
    exact ⟨cocycleOne, cohomRefl, cohomSymm, cohomTrans⟩
  · intro G A
    exact ⟨delta10 A, delta21 A, deltaKernel A⟩
