import OMAStatements.S_mo_262658

namespace OMA.P_mo_262658

open OMA.S_mo_262658

/-! ### Reusable Abelian Group, Ring, Algebra, and Module Lemmas -/

private theorem ab_add_right_neg (A : AbGrp) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_eq_neg_of_add_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a b = A.zero) : a = A.neg b := by
  have h1 := congrArg (fun z => A.add z (A.neg b)) h
  rw [A.add_assoc, ab_add_right_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_eq_neg_of_add_eq_zero A (A.zero_add A.zero)).symm

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_eq_neg_of_add_eq_zero A (ab_add_right_neg A a)).symm

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_eq_neg_of_add_eq_zero
  rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a, A.add_left_neg, A.add_zero, A.add_left_neg]

private theorem ab_sub_self (A : AbGrp) (a : A.Carrier) : A.sub a a = A.zero :=
  ab_add_right_neg A a

private theorem ab_sub_zero (A : AbGrp) (a : A.Carrier) : A.sub a A.zero = a := by
  unfold AbGrp.sub
  rw [ab_neg_zero, A.add_zero]

private theorem ab_eq_of_sub_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.sub a b = A.zero) : a = b := by
  have h1 := congrArg (fun z => A.add z b) h
  unfold AbGrp.sub at h1
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem ab_hom_zero {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (hadd : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h := hadd A.zero A.zero
  rw [A.zero_add] at h
  have h1 : B.add (f A.zero) (f A.zero) = B.add (f A.zero) B.zero := by
    rw [B.add_zero]; exact h.symm
  exact ab_add_left_cancel B h1

private theorem ab_hom_neg {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (hadd : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.Carrier) :
    f (A.neg x) = B.neg (f x) := by
  apply ab_eq_neg_of_add_eq_zero
  rw [← hadd, A.add_left_neg, ab_hom_zero f hadd]

private theorem ab_hom_sub {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (hadd : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x y : A.Carrier) :
    f (A.sub x y) = B.sub (f x) (f y) := by
  unfold AbGrp.sub
  rw [hadd, ab_hom_neg f hadd]

private theorem alg_zero_mul {R : CRing} (A : RAlg R) (a : A.Carrier) :
    A.mul A.zero a = A.zero :=
  ab_hom_zero (fun x => A.mul x a) (fun x y => A.right_distrib x y a)

private theorem alg_mul_zero {R : CRing} (A : RAlg R) (a : A.Carrier) :
    A.mul a A.zero = A.zero :=
  ab_hom_zero (fun x => A.mul a x) (fun x y => A.left_distrib a x y)

private theorem alg_zero_smul {R : CRing} (A : RAlg R) (a : A.Carrier) :
    A.smul R.zero a = A.zero :=
  ab_hom_zero (fun r => A.smul r a) (fun r s => A.add_smul r s a)

private theorem alg_smul_zero {R : CRing} (A : RAlg R) (r : R.Carrier) :
    A.smul r A.zero = A.zero :=
  ab_hom_zero (fun x => A.smul r x) (fun x y => A.smul_add r x y)

private theorem alg_neg_smul {R : CRing} (A : RAlg R) (r : R.Carrier) (a : A.Carrier) :
    A.smul (R.neg r) a = A.neg (A.smul r a) :=
  ab_hom_neg (fun s => A.smul s a) (fun s t => A.add_smul s t a) r

private theorem alg_mul_neg {R : CRing} (A : RAlg R) (a b : A.Carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) :=
  ab_hom_neg (fun x => A.mul a x) (fun x y => A.left_distrib a x y) b

private theorem mod_act_zero {R : CRing} {A : RAlg R} (M : AMod A) (a : A.Carrier) :
    M.act a M.zero = M.zero :=
  ab_hom_zero (fun m => M.act a m) (fun m n => M.act_add a m n)

private theorem mod_zero_act {R : CRing} {A : RAlg R} (M : AMod A) (m : M.Carrier) :
    M.act A.zero m = M.zero :=
  ab_hom_zero (fun a => M.act a m) (fun a b => M.add_act a b m)

private theorem mod_act_neg {R : CRing} {A : RAlg R} (M : AMod A) (a : A.Carrier) (m : M.Carrier) :
    M.act a (M.neg m) = M.neg (M.act a m) :=
  ab_hom_neg (fun n => M.act a n) (fun n1 n2 => M.act_add a n1 n2) m

private theorem mod_neg_act {R : CRing} {A : RAlg R} (M : AMod A) (a : A.Carrier) (m : M.Carrier) :
    M.act (A.neg a) m = M.neg (M.act a m) :=
  ab_hom_neg (fun b => M.act b m) (fun b1 b2 => M.add_act b1 b2 m) a

/-! ### Part 1: Split-Null Extension Algebra A |x M and Universal Property of I_A -/

/-- The split-null extension R-algebra A |x M with multiplication
(a1, m1) * (a2, m2) = (a1 * a2, a1 . m2 + (eps a2 . 1) . m1). -/
private abbrev splitNullAlg {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg) : RAlg R where
  Carrier := A.Carrier × M.Carrier
  zero := (A.zero, M.zero)
  add := fun p q => (A.add p.1 q.1, M.add p.2 q.2)
  neg := fun p => (A.neg p.1, M.neg p.2)
  add_assoc := fun a b c => Prod.ext (A.add_assoc a.1 b.1 c.1) (M.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (A.zero_add a.1) (M.zero_add a.2)
  add_zero := fun a => Prod.ext (A.add_zero a.1) (M.add_zero a.2)
  add_left_neg := fun a => Prod.ext (A.add_left_neg a.1) (M.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (A.add_comm a.1 b.1) (M.add_comm a.2 b.2)
  one := (A.one, M.zero)
  mul := fun p q => (A.mul p.1 q.1, M.add (M.act p.1 q.2) (M.act (A.smul (A.eps.toFun q.1) A.one) p.2))
  smul := fun r p => (A.smul r p.1, M.act (A.smul r A.one) p.2)
  mul_assoc := fun p q s => Prod.ext (A.mul_assoc p.1 q.1 s.1) (by
    change M.add (M.act (A.mul p.1 q.1) s.2)
        (M.act (A.smul (A.eps.toFun s.1) A.one)
          (M.add (M.act p.1 q.2) (M.act (A.smul (A.eps.toFun q.1) A.one) p.2))) =
      M.add (M.act p.1 (M.add (M.act q.1 s.2) (M.act (A.smul (A.eps.toFun s.1) A.one) q.2)))
        (M.act (A.smul (A.eps.toFun (A.mul q.1 s.1)) A.one) p.2)
    rw [M.mul_act, M.act_add, M.act_add, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act,
      A.smul_mul_assoc, A.one_mul, A.mul_smul_comm, A.mul_one,
      A.mul_smul_comm, A.mul_one, ← A.mul_smul, A.eps.map_mul, M.add_assoc])
  one_mul := fun p => Prod.ext (A.one_mul p.1) (by
    change M.add (M.act A.one p.2) (M.act (A.smul (A.eps.toFun p.1) A.one) M.zero) = p.2
    rw [M.one_act, mod_act_zero, M.add_zero])
  mul_one := fun p => Prod.ext (A.mul_one p.1) (by
    change M.add (M.act p.1 M.zero) (M.act (A.smul (A.eps.toFun A.one) A.one) p.2) = p.2
    rw [mod_act_zero, M.zero_add, A.eps.map_one, A.one_smul, M.one_act])
  left_distrib := fun p q s => Prod.ext (A.left_distrib p.1 q.1 s.1) (by
    change M.add (M.act p.1 (M.add q.2 s.2))
        (M.act (A.smul (A.eps.toFun (A.add q.1 s.1)) A.one) p.2) =
      M.add (M.add (M.act p.1 q.2) (M.act (A.smul (A.eps.toFun q.1) A.one) p.2))
        (M.add (M.act p.1 s.2) (M.act (A.smul (A.eps.toFun s.1) A.one) p.2))
    rw [M.act_add, A.eps.map_add, A.add_smul, M.add_act,
      M.add_assoc (M.act p.1 q.2), ← M.add_assoc (M.act p.1 s.2),
      M.add_comm (M.act p.1 s.2), M.add_assoc (M.act (A.smul (A.eps.toFun q.1) A.one) p.2),
      ← M.add_assoc])
  right_distrib := fun p q s => Prod.ext (A.right_distrib p.1 q.1 s.1) (by
    change M.add (M.act (A.add p.1 q.1) s.2)
        (M.act (A.smul (A.eps.toFun s.1) A.one) (M.add p.2 q.2)) =
      M.add (M.add (M.act p.1 s.2) (M.act (A.smul (A.eps.toFun s.1) A.one) p.2))
        (M.add (M.act q.1 s.2) (M.act (A.smul (A.eps.toFun s.1) A.one) q.2))
    rw [M.add_act, M.act_add,
      M.add_assoc (M.act p.1 s.2), ← M.add_assoc (M.act q.1 s.2),
      M.add_comm (M.act q.1 s.2), M.add_assoc (M.act (A.smul (A.eps.toFun s.1) A.one) p.2),
      ← M.add_assoc])
  smul_add := fun r p q => Prod.ext (A.smul_add r p.1 q.1) (M.act_add (A.smul r A.one) p.2 q.2)
  add_smul := fun r s p => Prod.ext (A.add_smul r s p.1) (by
    change M.act (A.smul (R.add r s) A.one) p.2 =
      M.add (M.act (A.smul r A.one) p.2) (M.act (A.smul s A.one) p.2)
    rw [A.add_smul, M.add_act])
  mul_smul := fun r s p => Prod.ext (A.mul_smul r s p.1) (by
    change M.act (A.smul (R.mul r s) A.one) p.2 =
      M.act (A.smul r A.one) (M.act (A.smul s A.one) p.2)
    rw [← M.mul_act, A.smul_mul_assoc, A.one_mul, A.mul_smul])
  one_smul := fun p => Prod.ext (A.one_smul p.1) (by
    change M.act (A.smul R.one A.one) p.2 = p.2
    rw [A.one_smul, M.one_act])
  smul_mul_assoc := fun r p q => Prod.ext (A.smul_mul_assoc r p.1 q.1) (by
    change M.add (M.act (A.smul r p.1) q.2)
        (M.act (A.smul (A.eps.toFun q.1) A.one) (M.act (A.smul r A.one) p.2)) =
      M.act (A.smul r A.one)
        (M.add (M.act p.1 q.2) (M.act (A.smul (A.eps.toFun q.1) A.one) p.2))
    rw [M.act_add, ← M.mul_act, ← M.mul_act, ← M.mul_act,
      A.smul_mul_assoc, A.one_mul, A.smul_mul_assoc, A.one_mul,
      A.smul_mul_assoc, A.one_mul, ← A.mul_smul, ← A.mul_smul, R.mul_comm r])
  mul_smul_comm := fun r p q => Prod.ext (A.mul_smul_comm r p.1 q.1) (by
    change M.add (M.act p.1 (M.act (A.smul r A.one) q.2))
        (M.act (A.smul (A.eps.toFun (A.smul r q.1)) A.one) p.2) =
      M.act (A.smul r A.one)
        (M.add (M.act p.1 q.2) (M.act (A.smul (A.eps.toFun q.1) A.one) p.2))
    rw [M.act_add, ← M.mul_act, ← M.mul_act, ← M.mul_act,
      A.mul_smul_comm, A.mul_one, A.smul_mul_assoc, A.one_mul,
      A.smul_mul_assoc, A.one_mul, ← A.mul_smul, A.eps.map_smul])

private def splitNullFst {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg) :
    RAlgHom (splitNullAlg A M) A.toRAlg where
  toFun := Prod.fst
  map_add := fun _ _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def rAlgHomComp {R : CRing} {A B C : RAlg R}
    (f : RAlgHom A B) (g : RAlgHom B C) : RAlgHom A C where
  toFun := fun a => g.toFun (f.toFun a)
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_one := by rw [f.map_one, g.map_one]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]
  map_smul := fun r a => by rw [f.map_smul, g.map_smul]

private def rAlgHomId {R : CRing} (A : RAlg R) : RAlgHom A A where
  toFun := fun a => a
  map_add := fun _ _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Project an element a of A into the augmentation ideal via a |-> a - eps(a) . 1. -/
private def augProj {R : CRing} (A : AugAlg R) (a : A.Carrier) : (augIdeal A).Carrier :=
  ⟨A.sub a (A.smul (A.eps.toFun a) A.one), by
    rw [ab_hom_sub A.eps.toFun A.eps.map_add, A.eps.map_smul, A.eps.map_one]
    change R.sub (A.eps.toFun a) (R.mul (A.eps.toFun a) R.one) = R.zero
    rw [R.mul_one, ab_sub_self]⟩

/-- Every A-module map psi : I_A -> M induces an R-algebra section A -> A |x M. -/
private def modHomToSection {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg)
    (psi : AModHom (augIdeal A) M) : RAlgHom A.toRAlg (splitNullAlg A M) where
  toFun := fun a => (a, psi.toFun (augProj A a))
  map_add := fun a b => Prod.ext rfl (by
    have hproj : augProj A (A.add a b) = (augIdeal A).add (augProj A a) (augProj A b) := by
      apply Subtype.ext
      change A.sub (A.add a b) (A.smul (A.eps.toFun (A.add a b)) A.one) =
        A.add (A.sub a (A.smul (A.eps.toFun a) A.one)) (A.sub b (A.smul (A.eps.toFun b) A.one))
      unfold AbGrp.sub
      rw [A.eps.map_add, A.add_smul, ab_neg_add A.toAbGrp,
        A.add_assoc a, ← A.add_assoc b, A.add_comm b, A.add_assoc (A.neg (A.smul (A.eps.toFun a) A.one)),
        ← A.add_assoc]
    rw [hproj, psi.map_add])
  map_one := Prod.ext rfl (by
    have hproj : augProj A A.one = (augIdeal A).zero := by
      apply Subtype.ext
      change A.sub A.one (A.smul (A.eps.toFun A.one) A.one) = A.zero
      rw [A.eps.map_one, A.one_smul, ab_sub_self]
    rw [hproj, ab_hom_zero psi.toFun psi.map_add])
  map_mul := fun a b => Prod.ext rfl (by
    have hproj : augProj A (A.mul a b) =
        (augIdeal A).add ((augIdeal A).act a (augProj A b))
          ((augIdeal A).act (A.smul (A.eps.toFun b) A.one) (augProj A a)) := by
      apply Subtype.ext
      change A.sub (A.mul a b) (A.smul (A.eps.toFun (A.mul a b)) A.one) =
        A.add (A.mul a (A.sub b (A.smul (A.eps.toFun b) A.one)))
          (A.mul (A.smul (A.eps.toFun b) A.one) (A.sub a (A.smul (A.eps.toFun a) A.one)))
      unfold AbGrp.sub
      rw [A.left_distrib, alg_mul_neg, A.mul_smul_comm, A.mul_one,
        A.left_distrib, alg_mul_neg, A.smul_mul_assoc, A.one_mul,
        A.smul_mul_assoc, A.one_mul, ← A.mul_smul, A.eps.map_mul, R.mul_comm (A.eps.toFun b)]
      rw [A.add_assoc (A.mul a b), ← A.add_assoc (A.neg (A.smul (A.eps.toFun b) a)),
        A.add_left_neg, A.zero_add]
    rw [hproj, psi.map_add, psi.map_act, psi.map_act])
  map_smul := fun r a => Prod.ext rfl (by
    have hproj : augProj A (A.smul r a) =
        (augIdeal A).act (A.smul r A.one) (augProj A a) := by
      apply Subtype.ext
      change A.sub (A.smul r a) (A.smul (A.eps.toFun (A.smul r a)) A.one) =
        A.mul (A.smul r A.one) (A.sub a (A.smul (A.eps.toFun a) A.one))
      unfold AbGrp.sub
      rw [A.left_distrib, alg_mul_neg, A.smul_mul_assoc, A.one_mul,
        A.smul_mul_assoc, A.one_mul, ← A.mul_smul, A.eps.map_smul]
    rw [hproj, psi.map_act])

/-- From any section s : A -> A |x M with fst . s = id_A, extract an A-module map I_A -> M. -/
private def sectionToModHom {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg)
    (s : RAlgHom A.toRAlg (splitNullAlg A M))
    (hfst : ∀ a, (s.toFun a).1 = a) : AModHom (augIdeal A) M where
  toFun := fun x => (s.toFun x.1).2
  map_add := fun x y => congrArg Prod.snd (s.map_add x.1 y.1)
  map_act := fun a x => by
    have h := congrArg Prod.snd (s.map_mul a x.1)
    change (s.toFun (A.mul a x.1)).2 =
      M.add (M.act (s.toFun a).1 (s.toFun x.1).2)
        (M.act (A.smul (A.eps.toFun (s.toFun x.1).1) A.one) (s.toFun a).2) at h
    rw [hfst a, hfst x.1, x.2, alg_zero_smul, mod_zero_act, M.add_zero] at h
    exact h

private theorem part1_lie (R : CRing) (g : LieAlg R) (U : EnvAlg R g) (M : AMod U.alg.toRAlg) :
    ∃ e : AModHom (augIdeal U.alg) M ≃ LieDer U M,
      (∀ psi, e psi = modHomToLieDer U M psi) ∧
      (∀ psi, IsInnerLieDer (e psi) ↔
        ∃ h : AModHom (freeAMod U.alg.toRAlg) M,
          ∀ x : (augIdeal U.alg).Carrier, psi.toFun x = h.toFun x.1) := by
  let liftSec : LieDer U M → RAlgHom U.alg.toRAlg (splitNullAlg U.alg M) := fun d =>
    U.lift (splitNullAlg U.alg M) (fun x => (U.iota x, d.toFun x))
      (fun x y => Prod.ext (U.iota_add x y) (d.map_add x y))
      (fun r x => Prod.ext (U.iota_smul r x) (d.map_smul r x))
      (fun x y => Prod.ext (U.iota_bracket x y) (by
        change d.toFun (g.bracket x y) =
          M.sub
            (M.add (M.act (U.iota x) (d.toFun y)) (M.act (U.alg.smul (U.alg.eps.toFun (U.iota y)) U.alg.one) (d.toFun x)))
            (M.add (M.act (U.iota y) (d.toFun x)) (M.act (U.alg.smul (U.alg.eps.toFun (U.iota x)) U.alg.one) (d.toFun y)))
        rw [U.eps_iota y, U.eps_iota x, alg_zero_smul, mod_zero_act, mod_zero_act,
          M.add_zero, M.add_zero, d.map_bracket]))
  let invFun : LieDer U M → AModHom (augIdeal U.alg) M := fun d =>
    have hfst : ∀ a, ((liftSec d).toFun a).1 = a := by
      have heq : rAlgHomComp (liftSec d) (splitNullFst U.alg M) = rAlgHomId U.alg.toRAlg :=
        U.lift_uniq U.alg.toRAlg _ _ (fun x => by
          change ((liftSec d).toFun (U.iota x)).1 = U.iota x
          exact congrArg Prod.fst (U.lift_iota (splitNullAlg U.alg M) _ _ _ _ x))
      exact fun a => congrFun (congrArg RAlgHom.toFun heq) a
    sectionToModHom U.alg M (liftSec d) hfst
  let e : AModHom (augIdeal U.alg) M ≃ LieDer U M :=
    { toFun := modHomToLieDer U M
      invFun := invFun
      left_inv := fun psi => by
        cases psi with
        | mk f hf1 hf2 =>
          dsimp [invFun, sectionToModHom]
          congr 1
          funext x
          have hsec : liftSec (modHomToLieDer U M ⟨f, hf1, hf2⟩) =
              modHomToSection U.alg M ⟨f, hf1, hf2⟩ := by
            apply U.lift_uniq
            intro y
            dsimp [liftSec]
            rw [U.lift_iota]
            dsimp [modHomToSection]
            refine Prod.ext rfl ?_
            change f ⟨U.iota y, U.eps_iota y⟩ = f (augProj U.alg (U.iota y))
            apply congrArg f
            apply Subtype.ext
            change U.iota y = U.alg.sub (U.iota y) (U.alg.smul (U.alg.eps.toFun (U.iota y)) U.alg.one)
            rw [U.eps_iota, alg_zero_smul, ab_sub_zero]
          have hval := congrArg (fun k : RAlgHom U.alg.toRAlg (splitNullAlg U.alg M) => (k.toFun x.1).2) hsec
          change ((liftSec (modHomToLieDer U M ⟨f, hf1, hf2⟩)).toFun x.1).2 = f x
          rw [hval]
          change f (augProj U.alg x.1) = f x
          apply congrArg f
          apply Subtype.ext
          change U.alg.sub x.1 (U.alg.smul (U.alg.eps.toFun x.1) U.alg.one) = x.1
          rw [x.2, alg_zero_smul, ab_sub_zero]
      right_inv := fun d => by
        cases d with
        | mk f hf1 hf2 hf3 =>
          dsimp [modHomToLieDer, invFun, sectionToModHom]
          congr 1
          funext x
          exact congrArg Prod.snd (U.lift_iota (splitNullAlg U.alg M) _ _ _ _ x) }
  refine ⟨e, fun _ => rfl, fun psi => ?_⟩
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨⟨fun a => M.act a m, fun a b => M.add_act a b m, fun a b => M.mul_act a b m⟩, ?_⟩
    let psi2 : AModHom (augIdeal U.alg) M :=
      ⟨fun x => M.act x.1 m, fun x y => M.add_act x.1 y.1 m, fun a x => M.mul_act a x.1 m⟩
    have he : e psi = e psi2 := by
      change modHomToLieDer U M psi = modHomToLieDer U M psi2
      dsimp [modHomToLieDer]
      congr 1
      funext x
      exact hm x
    have hpsi : psi = psi2 := e.injective he
    intro x
    exact congrFun (congrArg AModHom.toFun hpsi) x
  · rintro ⟨h, hh⟩
    refine ⟨h.toFun U.alg.one, fun x => ?_⟩
    have hact := h.map_act (U.iota x) U.alg.one
    change h.toFun (U.alg.mul (U.iota x) U.alg.one) = M.act (U.iota x) (h.toFun U.alg.one) at hact
    rw [U.alg.mul_one] at hact
    exact (hh ⟨U.iota x, U.eps_iota x⟩).trans hact

private theorem part1_grp (R : CRing) (G : Grp) (RG : GroupAlg R G) (M : AMod RG.alg.toRAlg) :
    ∃ e : AModHom (augIdeal RG.alg) M ≃ GrpDer RG M,
      (∀ psi, e psi = modHomToGrpDer RG M psi) ∧
      (∀ psi, IsInnerGrpDer (e psi) ↔
        ∃ h : AModHom (freeAMod RG.alg.toRAlg) M,
          ∀ x : (augIdeal RG.alg).Carrier, psi.toFun x = h.toFun x.1) := by
  let liftSec : GrpDer RG M → RAlgHom RG.alg.toRAlg (splitNullAlg RG.alg M) := fun d =>
    have hd1 : d.toFun G.one = M.zero := by
      have h := d.map_mul G.one G.one
      rw [G.one_mul, RG.iota_one, M.one_act] at h
      have h1 : M.add (d.toFun G.one) (d.toFun G.one) = M.add (d.toFun G.one) M.zero := by
        rw [M.add_zero]; exact h.symm
      exact ab_add_left_cancel M.toAbGrp h1
    RG.lift (splitNullAlg RG.alg M) (fun g => (RG.iota g, d.toFun g))
      (Prod.ext RG.iota_one hd1)
      (fun g h => Prod.ext (RG.iota_mul g h) (by
        change d.toFun (G.mul g h) =
          M.add (M.act (RG.iota g) (d.toFun h))
            (M.act (RG.alg.smul (RG.alg.eps.toFun (RG.iota h)) RG.alg.one) (d.toFun g))
        rw [RG.eps_iota, RG.alg.one_smul, M.one_act, M.add_comm, d.map_mul]))
  let invFun : GrpDer RG M → AModHom (augIdeal RG.alg) M := fun d =>
    have hfst : ∀ a, ((liftSec d).toFun a).1 = a := by
      have heq : rAlgHomComp (liftSec d) (splitNullFst RG.alg M) = rAlgHomId RG.alg.toRAlg :=
        RG.lift_uniq RG.alg.toRAlg _ _ (fun g => by
          change ((liftSec d).toFun (RG.iota g)).1 = RG.iota g
          exact congrArg Prod.fst (RG.lift_iota (splitNullAlg RG.alg M) _ _ _ g))
      exact fun a => congrFun (congrArg RAlgHom.toFun heq) a
    sectionToModHom RG.alg M (liftSec d) hfst
  let e : AModHom (augIdeal RG.alg) M ≃ GrpDer RG M :=
    { toFun := modHomToGrpDer RG M
      invFun := invFun
      left_inv := fun psi => by
        cases psi with
        | mk f hf1 hf2 =>
          dsimp [invFun, sectionToModHom]
          congr 1
          funext x
          have hsec : liftSec (modHomToGrpDer RG M ⟨f, hf1, hf2⟩) =
              modHomToSection RG.alg M ⟨f, hf1, hf2⟩ := by
            apply RG.lift_uniq
            intro g
            dsimp [liftSec]
            rw [RG.lift_iota]
            dsimp [modHomToSection]
            refine Prod.ext rfl ?_
            change f (grpAugGen RG g) = f (augProj RG.alg (RG.iota g))
            apply congrArg f
            apply Subtype.ext
            change RG.alg.sub (RG.iota g) RG.alg.one =
              RG.alg.sub (RG.iota g) (RG.alg.smul (RG.alg.eps.toFun (RG.iota g)) RG.alg.one)
            rw [RG.eps_iota, RG.alg.one_smul]
          have hval := congrArg (fun k : RAlgHom RG.alg.toRAlg (splitNullAlg RG.alg M) => (k.toFun x.1).2) hsec
          change ((liftSec (modHomToGrpDer RG M ⟨f, hf1, hf2⟩)).toFun x.1).2 = f x
          rw [hval]
          change f (augProj RG.alg x.1) = f x
          apply congrArg f
          apply Subtype.ext
          change RG.alg.sub x.1 (RG.alg.smul (RG.alg.eps.toFun x.1) RG.alg.one) = x.1
          rw [x.2, alg_zero_smul, ab_sub_zero]
      right_inv := fun d => by
        cases d with
        | mk f hf =>
          dsimp [modHomToGrpDer, invFun, sectionToModHom]
          congr 1
          funext g
          let s := liftSec ⟨f, hf⟩
          have h1 : (s.toFun (RG.iota g)).2 = f g :=
            congrArg Prod.snd (RG.lift_iota (splitNullAlg RG.alg M) _ _ _ g)
          have h2 : (s.toFun RG.alg.one).2 = M.zero := congrArg Prod.snd s.map_one
          change (s.toFun (RG.alg.sub (RG.iota g) RG.alg.one)).2 = f g
          have hsub := congrArg Prod.snd (ab_hom_sub s.toFun s.map_add (RG.iota g) RG.alg.one)
          rw [hsub]
          change M.sub (s.toFun (RG.iota g)).2 (s.toFun RG.alg.one).2 = f g
          rw [h1, h2]
          exact ab_sub_zero M.toAbGrp (f g) }
  refine ⟨e, fun _ => rfl, fun psi => ?_⟩
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨⟨fun a => M.act a m, fun a b => M.add_act a b m, fun a b => M.mul_act a b m⟩, ?_⟩
    let psi2 : AModHom (augIdeal RG.alg) M :=
      ⟨fun x => M.act x.1 m, fun x y => M.add_act x.1 y.1 m, fun a x => M.mul_act a x.1 m⟩
    have he : e psi = e psi2 := by
      change modHomToGrpDer RG M psi = modHomToGrpDer RG M psi2
      dsimp [modHomToGrpDer]
      congr 1
      funext g
      change (e psi).toFun g = M.act (RG.alg.sub (RG.iota g) RG.alg.one) m
      rw [hm g]
      unfold AbGrp.sub
      rw [M.add_act, mod_neg_act, M.one_act]
    have hpsi : psi = psi2 := e.injective he
    intro x
    exact congrFun (congrArg AModHom.toFun hpsi) x
  · rintro ⟨h, hh⟩
    refine ⟨h.toFun RG.alg.one, fun g => ?_⟩
    let hf : RG.alg.Carrier → M.Carrier := h.toFun
    have hadd : ∀ a b : RG.alg.Carrier, hf (RG.alg.add a b) = M.add (hf a) (hf b) := h.map_add
    have hact := h.map_act (RG.iota g) RG.alg.one
    change hf (RG.alg.mul (RG.iota g) RG.alg.one) = M.act (RG.iota g) (hf RG.alg.one) at hact
    rw [RG.alg.mul_one] at hact
    have hsub := ab_hom_sub hf hadd (RG.iota g) RG.alg.one
    rw [hact] at hsub
    exact (hh (grpAugGen RG g)).trans hsub

/-! ### Part 2: Abelian-Category Dimension Shift Ext^i_A(R, M) ~ Ext^{i-1}_A(I_A, M) -/

private theorem part2 (R : CRing) (A : AugAlg R) (P : Resolution (augIdeal A)) (M : AMod A.toRAlg) :
    (∃ e1 : HomAugQuot A M ≃ ResExt (spliceResolution A P) M 0,
      ∀ q, e1 q = homAugToExt1 A P M q) ∧
    (∀ n : Nat, ∃ en : ResExt P M n ≃ ResExt (spliceResolution A P) M (n + 1),
      ∀ q, en q = shiftExtMap A P M n q) := by
  constructor
  · -- Degree 1: HomAugQuot A M ~ ResExt (spliceResolution A P) M 0
    let descCocycle : ResCocycle (spliceResolution A P) M 1 → AModHom (augIdeal A) M := fun f =>
      let f0 : AModHom (P.obj 0) M := f.1
      have hwell : ∀ x1 x2 : (P.obj 0).Carrier, P.aug.toFun x1 = P.aug.toFun x2 →
          f0.toFun x1 = f0.toFun x2 := by
        intro x1 x2 h12
        have hker : P.aug.toFun ((P.obj 0).sub x1 x2) = (augIdeal A).zero := by
          rw [ab_hom_sub P.aug.toFun P.aug.map_add, h12, ab_sub_self]
        obtain ⟨y, hy⟩ := (P.exact_zero ((P.obj 0).sub x1 x2)).mp hker
        have hf0 : f0.toFun ((P.obj 0).sub x1 x2) = M.zero := by
          rw [← hy]
          exact f.2 y
        rw [ab_hom_sub f0.toFun f0.map_add] at hf0
        exact ab_eq_of_sub_eq_zero M.toAbGrp hf0
      { toFun := fun y => f0.toFun (P.aug_sec y)
        map_add := fun y1 y2 => by
          rw [← f0.map_add]
          apply hwell
          rw [P.aug.map_add, P.aug_sec_eq, P.aug_sec_eq, P.aug_sec_eq]
        map_act := fun a y => by
          rw [← f0.map_act]
          apply hwell
          rw [P.aug.map_act, P.aug_sec_eq, P.aug_sec_eq] }
    let inv1 : ResExt (spliceResolution A P) M 0 → HomAugQuot A M :=
      Quot.lift (fun f => Quot.mk _ (descCocycle f))
        (fun f g ⟨h, hh⟩ => Quot.sound ⟨h, fun y => by
          change M.sub (f.1.toFun (P.aug_sec y)) (g.1.toFun (P.aug_sec y)) = h.toFun y.1
          rw [hh (P.aug_sec y)]
          change h.toFun (P.aug.toFun (P.aug_sec y)).1 = h.toFun y.1
          rw [P.aug_sec_eq]⟩)
    refine ⟨{
      toFun := homAugToExt1 A P M
      invFun := inv1
      left_inv := Quot.ind (fun f => by
        change Quot.mk _ (descCocycle _) = Quot.mk _ f
        apply congrArg (Quot.mk _)
        cases f with
        | mk fn h1 h2 =>
          dsimp [descCocycle]
          congr 1
          funext y
          change fn (P.aug.toFun (P.aug_sec y)) = fn y
          rw [P.aug_sec_eq])
      right_inv := Quot.ind (fun f => by
        change Quot.mk _ _ = Quot.mk _ f
        apply congrArg (Quot.mk _)
        apply Subtype.ext
        cases f with
        | mk fn hf =>
          cases fn with
          | mk g hg1 hg2 =>
            dsimp [descCocycle, AModHom.comp]
            congr 1
            funext (x : (P.obj 0).Carrier)
            change g (P.aug_sec (P.aug.toFun x)) = g x
            have hker : P.aug.toFun ((P.obj 0).sub (P.aug_sec (P.aug.toFun x)) x) = (augIdeal A).zero := by
              rw [ab_hom_sub P.aug.toFun P.aug.map_add, P.aug_sec_eq, ab_sub_self]
            obtain ⟨y, hy⟩ := (P.exact_zero _).mp hker
            let g0 : (P.obj 0).Carrier → M.Carrier := g
            have hg0 : g0 ((P.obj 0).sub (P.aug_sec (P.aug.toFun x)) x) = M.zero := by
              rw [← hy]; exact hf y
            have hg1' : ∀ m n : (P.obj 0).Carrier, g0 ((P.obj 0).add m n) = M.add (g0 m) (g0 n) := hg1
            rw [ab_hom_sub g0 hg1'] at hg0
            exact ab_eq_of_sub_eq_zero M.toAbGrp hg0)
    }, fun _ => rfl⟩
  · -- Degree n + 2: ResExt P M n ~ ResExt (spliceResolution A P) M (n + 1)
    intro n
    let invN : ResExt (spliceResolution A P) M (n + 1) → ResExt P M n :=
      Quot.lift (fun f => Quot.mk _ f) (fun _ _ h => Quot.sound h)
    refine ⟨{
      toFun := shiftExtMap A P M n
      invFun := invN
      left_inv := Quot.ind (fun _ => rfl)
      right_inv := Quot.ind (fun _ => rfl)
    }, fun _ => rfl⟩

/-! ### Part 3: Classification of Abelian Lie Extensions by H^2_CE(g, M) -/

private theorem lieMod_act_zero_left {R : CRing} {g : LieAlg R} (M : LieMod g) (m : M.Carrier) :
    M.act g.zero m = M.zero :=
  ab_hom_zero (fun x => M.act x m) (fun x y => M.act_add_left x y m)

private theorem lieMod_act_zero_right {R : CRing} {g : LieAlg R} (M : LieMod g) (x : g.Carrier) :
    M.act x M.zero = M.zero :=
  ab_hom_zero (fun m => M.act x m) (fun m n => M.act_add_right x m n)

private theorem lieMod_act_neg_right {R : CRing} {g : LieAlg R} (M : LieMod g)
    (x : g.Carrier) (m : M.Carrier) : M.act x (M.neg m) = M.neg (M.act x m) :=
  ab_hom_neg (fun n => M.act x n) (fun n1 n2 => M.act_add_right x n1 n2) m

private theorem lieMod_act_neg_left {R : CRing} {g : LieAlg R} (M : LieMod g)
    (x : g.Carrier) (m : M.Carrier) : M.act (g.neg x) m = M.neg (M.act x m) :=
  ab_hom_neg (fun y => M.act y m) (fun y1 y2 => M.act_add_left y1 y2 m) x

private theorem lieExt_skew {R : CRing} {g : LieAlg R} {M : LieMod g} (E : LieExt g M)
    (p q : M.Carrier × g.Carrier) :
    (E.bracket p q).1 = M.neg (E.bracket q p).1 := by
  have h := congrArg Prod.fst (E.bracket_self (M.add p.1 q.1, g.add p.2 q.2))
  rw [E.bracket_add_left, E.bracket_add_right, E.bracket_add_right,
    E.bracket_self p, E.bracket_self q, M.zero_add, M.add_zero] at h
  exact ab_eq_neg_of_add_eq_zero M.toAbGrp h

private theorem lieExt_bracket_formula {R : CRing} {g : LieAlg R} {M : LieMod g}
    (E : LieExt g M) (m1 m2 : M.Carrier) (x1 x2 : g.Carrier) :
    E.bracket (m1, x1) (m2, x2) =
      (M.add (M.sub (M.act x1 m2) (M.act x2 m1)) (lieExtToCocycleFun E x1 x2),
       g.bracket x1 x2) := by
  apply Prod.ext _ (E.proj_bracket (m1, x1) (m2, x2))
  have hp : (m1, x1) = (M.add m1 M.zero, g.add g.zero x1) :=
    Prod.ext (M.add_zero m1).symm (g.zero_add x1).symm
  have hq : (m2, x2) = (M.add m2 M.zero, g.add g.zero x2) :=
    Prod.ext (M.add_zero m2).symm (g.zero_add x2).symm
  have h1 := congrArg Prod.fst (show E.bracket (m1, x1) (m2, x2) =
      E.bracket (M.add m1 M.zero, g.add g.zero x1) (M.add m2 M.zero, g.add g.zero x2) by
        rw [← hp, ← hq])
  rw [E.bracket_add_left (m1, g.zero) (M.zero, x1) (M.add m2 M.zero, g.add g.zero x2),
    E.bracket_add_right (m1, g.zero) (m2, g.zero) (M.zero, x2),
    E.bracket_add_right (M.zero, x1) (m2, g.zero) (M.zero, x2),
    E.ideal_left, E.action_compat, M.zero_add] at h1
  have hskew : (E.bracket (m1, g.zero) (M.zero, x2)).1 = M.neg (M.act x2 m1) := by
    rw [lieExt_skew E (m1, g.zero) (M.zero, x2), E.action_compat]
  rw [hskew] at h1
  rw [h1]
  change M.add (M.neg (M.act x2 m1)) (M.add (M.act x1 m2) (E.bracket (M.zero, x1) (M.zero, x2)).1) =
    M.add (M.add (M.act x1 m2) (M.neg (M.act x2 m1))) (E.bracket (M.zero, x1) (M.zero, x2)).1
  rw [← M.add_assoc, M.add_comm (M.neg (M.act x2 m1))]

private def lieExtToCocycle {R : CRing} {g : LieAlg R} {M : LieMod g}
    (E : LieExt g M) : LieCocycle2 g M where
  toFun := lieExtToCocycleFun E
  alt := fun x => congrArg Prod.fst (E.bracket_self (M.zero, x))
  add_left := fun x y z => by
    unfold lieExtToCocycleFun
    have h := congrArg Prod.fst (E.bracket_add_left (M.zero, x) (M.zero, y) (M.zero, z))
    rw [M.zero_add] at h
    exact h
  add_right := fun x y z => by
    unfold lieExtToCocycleFun
    have h := congrArg Prod.fst (E.bracket_add_right (M.zero, x) (M.zero, y) (M.zero, z))
    rw [M.zero_add] at h
    exact h
  smul_left := fun r x y => by
    unfold lieExtToCocycleFun
    have h := congrArg Prod.fst (E.bracket_smul_left r (M.zero, x) (M.zero, y))
    have h0 : M.smul r M.zero = M.zero := ab_hom_zero (M.smul r) (M.smul_add r)
    rw [h0] at h
    exact h
  smul_right := fun r x y => by
    unfold lieExtToCocycleFun
    have h := congrArg Prod.fst (E.bracket_smul_right r (M.zero, x) (M.zero, y))
    have h0 : M.smul r M.zero = M.zero := ab_hom_zero (M.smul r) (M.smul_add r)
    rw [h0] at h
    exact h
  cocycle := fun x y z => by
    have hj := congrArg Prod.fst (E.jacobi (M.zero, x) (M.zero, y) (M.zero, z))
    have term : ∀ u v w : g.Carrier,
        (E.bracket (M.zero, u) (E.bracket (M.zero, v) (M.zero, w))).1 =
        M.sub (M.act u (lieExtToCocycleFun E v w)) (lieExtToCocycleFun E (g.bracket v w) u) := by
      intro u v w
      rw [lieExt_bracket_formula E M.zero M.zero v w, lieMod_act_zero_right, lieMod_act_zero_right,
        ab_sub_self, M.zero_add,
        lieExt_bracket_formula E M.zero (lieExtToCocycleFun E v w) u (g.bracket v w),
        lieMod_act_zero_right, ab_sub_zero]
      unfold AbGrp.sub
      have hsk : lieExtToCocycleFun E u (g.bracket v w) = M.neg (lieExtToCocycleFun E (g.bracket v w) u) :=
        lieExt_skew E (M.zero, u) (M.zero, g.bracket v w)
      rw [hsk]
    rw [term x y z, term y z x, term z x y] at hj
    exact hj

private def cocycleToLieExt {R : CRing} {g : LieAlg R} {M : LieMod g}
    (w : LieCocycle2 g M) : LieExt g M where
  bracket := fun p q =>
    (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2), g.bracket p.2 q.2)
  proj_bracket := fun _ _ => rfl
  ideal_left := fun m1 m2 => Prod.ext (by
    rw [lieMod_act_zero_left, lieMod_act_zero_left, ab_sub_self, w.alt, M.zero_add])
    (g.bracket_self g.zero)
  action_compat := fun x m => Prod.ext (by
    rw [lieMod_act_zero_left, ab_sub_zero]
    have hw0 : w.toFun x g.zero = M.zero :=
      ab_hom_zero (fun y => w.toFun x y) (fun y z => w.add_right x y z)
    rw [hw0, M.add_zero])
    (ab_hom_zero (fun y => g.bracket x y) (fun y z => g.bracket_add_right x y z))
  bracket_self := fun p => Prod.ext (by
    rw [ab_sub_self, w.alt, M.zero_add]) (g.bracket_self p.2)
  bracket_add_left := fun p q r => Prod.ext (by
    change M.add (M.sub (M.act (g.add p.2 q.2) r.1) (M.act r.2 (M.add p.1 q.1)))
        (w.toFun (g.add p.2 q.2) r.2) =
      M.add (M.add (M.sub (M.act p.2 r.1) (M.act r.2 p.1)) (w.toFun p.2 r.2))
        (M.add (M.sub (M.act q.2 r.1) (M.act r.2 q.1)) (w.toFun q.2 r.2))
    unfold AbGrp.sub
    rw [M.act_add_left, M.act_add_right, ab_neg_add M.toAbGrp, w.add_left]
    have hrearr : ∀ a1 a2 b1 b2 c1 c2 : M.Carrier,
        M.add (M.add (M.add a1 a2) (M.add b1 b2)) (M.add c1 c2) =
        M.add (M.add (M.add a1 b1) c1) (M.add (M.add a2 b2) c2) := by
      intro a1 a2 b1 b2 c1 c2
      have h4 : ∀ u v s t : M.Carrier,
          M.add (M.add u v) (M.add s t) = M.add (M.add u s) (M.add v t) := fun u v s t => by
        rw [M.add_assoc u v, ← M.add_assoc v s, M.add_comm v s, M.add_assoc s v, ← M.add_assoc]
      rw [h4 a1 a2 b1 b2, h4 (M.add a1 b1) (M.add a2 b2) c1 c2]
    exact hrearr _ _ _ _ _ _) (g.bracket_add_left p.2 q.2 r.2)
  bracket_add_right := fun p q r => Prod.ext (by
    change M.add (M.sub (M.act p.2 (M.add q.1 r.1)) (M.act (g.add q.2 r.2) p.1))
        (w.toFun p.2 (g.add q.2 r.2)) =
      M.add (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2))
        (M.add (M.sub (M.act p.2 r.1) (M.act r.2 p.1)) (w.toFun p.2 r.2))
    unfold AbGrp.sub
    rw [M.act_add_right, M.act_add_left, ab_neg_add M.toAbGrp, w.add_right]
    have h4 : ∀ u v s t : M.Carrier,
        M.add (M.add u v) (M.add s t) = M.add (M.add u s) (M.add v t) := fun u v s t => by
      rw [M.add_assoc u v, ← M.add_assoc v s, M.add_comm v s, M.add_assoc s v, ← M.add_assoc]
    rw [h4 (M.act p.2 q.1) (M.act p.2 r.1), h4]) (g.bracket_add_right p.2 q.2 r.2)
  bracket_smul_left := fun c p q => Prod.ext (by
    change M.add (M.sub (M.act (g.smul c p.2) q.1) (M.act q.2 (M.smul c p.1)))
        (w.toFun (g.smul c p.2) q.2) =
      M.smul c (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2))
    unfold AbGrp.sub
    rw [M.act_smul_left, M.act_smul_right, w.smul_left, M.smul_add, M.smul_add,
      ab_hom_neg (M.smul c) (M.smul_add c)]) (g.bracket_smul_left c p.2 q.2)
  bracket_smul_right := fun c p q => Prod.ext (by
    change M.add (M.sub (M.act p.2 (M.smul c q.1)) (M.act (g.smul c q.2) p.1))
        (w.toFun p.2 (g.smul c q.2)) =
      M.smul c (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2))
    unfold AbGrp.sub
    rw [M.act_smul_right, M.act_smul_left, w.smul_right, M.smul_add, M.smul_add,
      ab_hom_neg (M.smul c) (M.smul_add c)]) (g.bracket_smul_right c p.2 q.2)
  jacobi := fun p q r => Prod.ext (by
    have hskew : ∀ u v : g.Carrier, w.toFun u v = M.neg (w.toFun v u) := by
      intro u v
      have h := w.alt (g.add u v)
      rw [w.add_left, w.add_right, w.add_right, w.alt u, w.alt v, M.zero_add, M.add_zero] at h
      exact ab_eq_neg_of_add_eq_zero M.toAbGrp h
    have hterm : ∀ a b c : M.Carrier × g.Carrier,
        M.add (M.sub (M.act a.2 (M.add (M.sub (M.act b.2 c.1) (M.act c.2 b.1)) (w.toFun b.2 c.2)))
            (M.act (g.bracket b.2 c.2) a.1))
          (w.toFun a.2 (g.bracket b.2 c.2)) =
        M.add
          (M.add (M.sub (M.act a.2 (M.act b.2 c.1)) (M.act a.2 (M.act c.2 b.1)))
            (M.sub (M.act c.2 (M.act b.2 a.1)) (M.act b.2 (M.act c.2 a.1))))
          (M.sub (M.act a.2 (w.toFun b.2 c.2)) (w.toFun (g.bracket b.2 c.2) a.2)) := by
      intro a b c
      unfold AbGrp.sub
      rw [M.act_add_right, M.act_add_right, lieMod_act_neg_right, M.act_bracket,
        ab_neg_add M.toAbGrp, ab_neg_neg, M.add_comm (M.neg (M.act b.2 (M.act c.2 a.1))),
        hskew a.2 (g.bracket b.2 c.2)]
      have h4 : ∀ u v s t : M.Carrier,
          M.add (M.add (M.add u v) s) t = M.add (M.add u s) (M.add v t) := fun u v s t => by
        rw [M.add_assoc u v, M.add_comm v s, ← M.add_assoc u s, M.add_assoc (M.add u s)]
      exact h4 _ _ _ _
    change M.add
      (M.add (M.sub (M.act p.2 (M.add (M.sub (M.act q.2 r.1) (M.act r.2 q.1)) (w.toFun q.2 r.2)))
          (M.act (g.bracket q.2 r.2) p.1))
        (w.toFun p.2 (g.bracket q.2 r.2)))
      (M.add
        (M.add (M.sub (M.act q.2 (M.add (M.sub (M.act r.2 p.1) (M.act p.2 r.1)) (w.toFun r.2 p.2)))
            (M.act (g.bracket r.2 p.2) q.1))
          (w.toFun q.2 (g.bracket r.2 p.2)))
        (M.add (M.sub (M.act r.2 (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2)))
            (M.act (g.bracket p.2 q.2) r.1))
          (w.toFun r.2 (g.bracket p.2 q.2)))) = M.zero
    rw [hterm p q r, hterm q r p, hterm r p q]
    have hsplit : ∀ u1 v1 u2 v2 u3 v3 : M.Carrier,
        M.add (M.add u1 v1) (M.add (M.add u2 v2) (M.add u3 v3)) =
        M.add (M.add u1 (M.add u2 u3)) (M.add v1 (M.add v2 v3)) := by
      intro u1 v1 u2 v2 u3 v3
      have h4 : ∀ a b c d : M.Carrier,
          M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := fun a b c d => by
        rw [M.add_assoc a b, ← M.add_assoc b c, M.add_comm b c, M.add_assoc c b, ← M.add_assoc]
      rw [h4 u2 v2 u3 v3, h4 u1 v1]
    rw [hsplit, w.cocycle p.2 q.2 r.2, M.add_zero]
    have hcancel6 : ∀ a b c d e f : M.Carrier,
        M.add (M.add (M.sub a b) (M.sub c d))
          (M.add (M.add (M.sub d e) (M.sub b f)) (M.add (M.sub f c) (M.sub e a))) = M.zero := by
      intro a b c d e f
      have hsub_add : ∀ x y z : M.Carrier, M.add (M.sub x y) (M.sub y z) = M.sub x z := fun x y z => by
        unfold AbGrp.sub
        rw [M.add_assoc x (M.neg y), ← M.add_assoc (M.neg y) y, M.add_left_neg, M.zero_add]
      have h4 : ∀ u v s t : M.Carrier,
          M.add (M.add u v) (M.add s t) = M.add (M.add u s) (M.add v t) := fun u v s t => by
        rw [M.add_assoc u v, ← M.add_assoc v s, M.add_comm v s, M.add_assoc s v, ← M.add_assoc u s]
      rw [M.add_comm (M.sub d e) (M.sub b f),
        h4 (M.sub b f) (M.sub d e) (M.sub f c) (M.sub e a),
        hsub_add b f c, hsub_add d e a,
        h4 (M.sub a b) (M.sub c d) (M.sub b c) (M.sub d a),
        hsub_add a b c, hsub_add c d a, hsub_add a c a, ab_sub_self]
    exact hcancel6 (M.act p.2 (M.act q.2 r.1)) (M.act p.2 (M.act r.2 q.1))
      (M.act r.2 (M.act q.2 p.1)) (M.act q.2 (M.act r.2 p.1))
      (M.act q.2 (M.act p.2 r.1)) (M.act r.2 (M.act p.2 q.1)))
    (g.jacobi p.2 q.2 r.2)

private theorem part3 (R : CRing) (g : LieAlg R) (M : LieMod g) :
    ∃ e : LieExtClass g M ≃ LieH2 g M,
      ∀ E : LieExt g M, ∃ w : LieCocycle2 g M,
        w.toFun = lieExtToCocycleFun E ∧ e (Quot.mk _ E) = Quot.mk _ w := by
  let toH2 : LieExtClass g M → LieH2 g M :=
    Quot.lift (fun E => Quot.mk _ (lieExtToCocycle E))
      (fun E1 E2 ⟨a, ha⟩ => Quot.sound ⟨a, fun x y => by
        have h := congrArg Prod.fst (ha (M.zero, x) (M.zero, y))
        change M.add (lieExtToCocycleFun E1 x y) (a.toFun (E1.bracket (M.zero, x) (M.zero, y)).2) =
          (E2.bracket (M.add M.zero (a.toFun x), x) (M.add M.zero (a.toFun y), y)).1 at h
        rw [E1.proj_bracket, M.zero_add, M.zero_add,
          lieExt_bracket_formula E2 (a.toFun x) (a.toFun y) x y] at h
        change M.add (lieExtToCocycleFun E1 x y) (a.toFun (g.bracket x y)) =
          M.add (M.sub (M.act x (a.toFun y)) (M.act y (a.toFun x))) (lieExtToCocycleFun E2 x y) at h
        have h1 := congrArg (fun z => M.add (M.neg (lieExtToCocycleFun E2 x y))
            (M.add z (M.neg (a.toFun (g.bracket x y))))) h
        unfold AbGrp.sub
        change M.add (lieExtToCocycleFun E1 x y) (M.neg (lieExtToCocycleFun E2 x y)) = _
        rw [M.add_assoc (lieExtToCocycleFun E1 x y), ab_add_right_neg, M.add_zero,
          M.add_comm (M.neg (lieExtToCocycleFun E2 x y))] at h1
        rw [h1, M.add_comm (M.sub (M.act x (a.toFun y)) (M.act y (a.toFun x))),
          M.add_assoc (lieExtToCocycleFun E2 x y), ← M.add_assoc (M.neg (lieExtToCocycleFun E2 x y)),
          M.add_left_neg, M.zero_add]
        rfl⟩)
  let toExt : LieH2 g M → LieExtClass g M :=
    Quot.lift (fun w => Quot.mk _ (cocycleToLieExt w))
      (fun w1 w2 ⟨a, ha⟩ => Quot.sound ⟨a, fun p q => Prod.ext (by
        change M.add (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w1.toFun p.2 q.2))
            (a.toFun (g.bracket p.2 q.2)) =
          M.add (M.sub (M.act p.2 (M.add q.1 (a.toFun q.2))) (M.act q.2 (M.add p.1 (a.toFun p.2))))
            (w2.toFun p.2 q.2)
        have hw := ha p.2 q.2
        have hw' : M.add (w1.toFun p.2 q.2) (a.toFun (g.bracket p.2 q.2)) =
            M.add (M.sub (M.act p.2 (a.toFun q.2)) (M.act q.2 (a.toFun p.2))) (w2.toFun p.2 q.2) := by
          have h1 := congrArg (fun z => M.add (M.add z (w2.toFun p.2 q.2)) (a.toFun (g.bracket p.2 q.2))) hw
          unfold AbGrp.sub at h1
          rw [M.add_assoc (w1.toFun p.2 q.2), M.add_left_neg, M.add_zero] at h1
          rw [h1, M.add_assoc (M.add (M.act p.2 (a.toFun q.2)) (M.neg (M.act q.2 (a.toFun p.2)))),
            M.add_comm (M.neg (a.toFun (g.bracket p.2 q.2))) (w2.toFun p.2 q.2),
            ← M.add_assoc (M.add (M.act p.2 (a.toFun q.2)) (M.neg (M.act q.2 (a.toFun p.2)))),
            M.add_assoc _ (M.neg (a.toFun (g.bracket p.2 q.2))), M.add_left_neg, M.add_zero]
          rfl
        rw [M.add_assoc (M.sub (M.act p.2 q.1) (M.act q.2 p.1)), hw',
          M.act_add_right, M.act_add_right]
        unfold AbGrp.sub
        rw [ab_neg_add M.toAbGrp, ← M.add_assoc]
        apply congrArg (fun z => M.add z (w2.toFun p.2 q.2))
        rw [M.add_assoc (M.act p.2 q.1), ← M.add_assoc (M.neg (M.act q.2 p.1)),
          M.add_comm (M.neg (M.act q.2 p.1)), M.add_assoc (M.act p.2 (a.toFun q.2)), ← M.add_assoc])
        rfl⟩)
  refine ⟨{
    toFun := toH2
    invFun := toExt
    left_inv := Quot.ind (fun E => by
      change Quot.mk _ (cocycleToLieExt (lieExtToCocycle E)) = Quot.mk _ E
      apply congrArg (Quot.mk _)
      cases E with
      | mk br h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        dsimp [cocycleToLieExt]
        congr 1
        funext ⟨m1, x1⟩ ⟨m2, x2⟩
        exact (lieExt_bracket_formula ⟨br, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ m1 m2 x1 x2).symm)
    right_inv := Quot.ind (fun w => by
      change Quot.mk _ (lieExtToCocycle (cocycleToLieExt w)) = Quot.mk _ w
      apply congrArg (Quot.mk _)
      cases w with
      | mk f h1 h2 h3 h4 h5 h6 =>
        dsimp [lieExtToCocycle]
        congr 1
        funext x y
        change M.add (M.sub (M.act x M.zero) (M.act y M.zero)) (f x y) = f x y
        rw [lieMod_act_zero_right, lieMod_act_zero_right, ab_sub_self, M.zero_add])
  }, fun E => ⟨lieExtToCocycle E, rfl, rfl⟩⟩

/-! ### Part 4: Classification of Group Extensions by H^2(G, M) -/

private theorem grpMod_act_zero {G : Grp} (M : GrpMod G) (g : G.Carrier) :
    M.act g M.zero = M.zero :=
  ab_hom_zero (M.act g) (M.act_add g)

private def grpExtToCocycle {G : Grp} {M : GrpMod G} (E : GrpExt G M) : GrpCocycle2 G M where
  toFun := grpExtToCocycleFun E
  norm_left := fun g => congrArg Prod.fst (E.one_mul (M.zero, g))
  norm_right := fun g => congrArg Prod.fst (E.mul_one (M.zero, g))
  cocycle := fun x y z => by
    have ha := congrArg Prod.fst (E.mul_assoc (M.zero, x) (M.zero, y) (M.zero, z))
    rw [E.normal_mul M.zero M.zero x y, E.normal_mul M.zero M.zero y z,
      grpMod_act_zero, grpMod_act_zero, M.zero_add, M.zero_add, M.zero_add,
      E.normal_mul (E.mul (M.zero, x) (M.zero, y)).1 M.zero (G.mul x y) z,
      E.normal_mul M.zero (E.mul (M.zero, y) (M.zero, z)).1 x (G.mul y z),
      grpMod_act_zero, M.add_zero, M.zero_add] at ha
    exact ha.symm

private def cocycleToGrpExt {G : Grp} {M : GrpMod G} (w : GrpCocycle2 G M) : GrpExt G M where
  mul := fun p q => (M.add (M.add p.1 (M.act p.2 q.1)) (w.toFun p.2 q.2), G.mul p.2 q.2)
  mul_assoc := fun p q r => Prod.ext (by
    change M.add (M.add (M.add (M.add p.1 (M.act p.2 q.1)) (w.toFun p.2 q.2))
        (M.act (G.mul p.2 q.2) r.1)) (w.toFun (G.mul p.2 q.2) r.2) =
      M.add (M.add p.1 (M.act p.2 (M.add (M.add q.1 (M.act q.2 r.1)) (w.toFun q.2 r.2))))
        (w.toFun p.2 (G.mul q.2 r.2))
    rw [M.mul_act, M.act_add, M.act_add,
      M.add_assoc (M.add p.1 (M.act p.2 q.1)) (w.toFun p.2 q.2),
      M.add_comm (w.toFun p.2 q.2) (M.act p.2 (M.act q.2 r.1)),
      ← M.add_assoc (M.add p.1 (M.act p.2 q.1)),
      M.add_assoc (M.add (M.add p.1 (M.act p.2 q.1)) (M.act p.2 (M.act q.2 r.1))),
      ← w.cocycle p.2 q.2 r.2]
    repeat rw [M.add_assoc])
    (G.mul_assoc p.2 q.2 r.2)
  one_mul := fun p => Prod.ext (by
    change M.add (M.add M.zero (M.act G.one p.1)) (w.toFun G.one p.2) = p.1
    rw [M.zero_add, M.one_act, w.norm_left, M.add_zero]) (G.one_mul p.2)
  mul_one := fun p => Prod.ext (by
    change M.add (M.add p.1 (M.act p.2 M.zero)) (w.toFun p.2 G.one) = p.1
    rw [grpMod_act_zero, M.add_zero, w.norm_right, M.add_zero]) (G.mul_one p.2)
  proj_mul := fun _ _ => rfl
  normal_mul := fun m1 m2 g1 g2 => Prod.ext (by
    change M.add (M.add m1 (M.act g1 m2)) (w.toFun g1 g2) =
      M.add (M.add m1 (M.act g1 m2)) (M.add (M.add M.zero (M.act g1 M.zero)) (w.toFun g1 g2))
    rw [grpMod_act_zero, M.zero_add, M.zero_add]) rfl

private theorem part4 (G : Grp) (M : GrpMod G) :
    ∃ e : GrpExtClass G M ≃ GrpH2 G M,
      ∀ E : GrpExt G M, ∃ w : GrpCocycle2 G M,
        w.toFun = grpExtToCocycleFun E ∧ e (Quot.mk _ E) = Quot.mk _ w := by
  let toH2 : GrpExtClass G M → GrpH2 G M :=
    Quot.lift (fun E => Quot.mk _ (grpExtToCocycle E))
      (fun E1 E2 ⟨a, ha⟩ => Quot.sound ⟨a, fun x y => by
        have h := congrArg Prod.fst (ha (M.zero, x) (M.zero, y))
        change M.add (grpExtToCocycleFun E1 x y) (a.toFun (E1.mul (M.zero, x) (M.zero, y)).2) =
          (E2.mul (M.add M.zero (a.toFun x), x) (M.add M.zero (a.toFun y), y)).1 at h
        rw [E1.proj_mul, M.zero_add, M.zero_add,
          E2.normal_mul (a.toFun x) (a.toFun y) x y] at h
        change M.add (grpExtToCocycleFun E1 x y) (a.toFun (G.mul x y)) =
          M.add (M.add (a.toFun x) (M.act x (a.toFun y))) (grpExtToCocycleFun E2 x y) at h
        have h1 := congrArg (fun z => M.add (M.neg (grpExtToCocycleFun E2 x y))
            (M.add z (M.neg (a.toFun (G.mul x y))))) h
        unfold AbGrp.sub
        change M.add (grpExtToCocycleFun E1 x y) (M.neg (grpExtToCocycleFun E2 x y)) = _
        rw [M.add_assoc (grpExtToCocycleFun E1 x y), ab_add_right_neg, M.add_zero,
          M.add_comm (M.neg (grpExtToCocycleFun E2 x y))] at h1
        rw [h1, M.add_comm (a.toFun x) (M.act x (a.toFun y)),
          M.add_comm (M.add (M.act x (a.toFun y)) (a.toFun x)),
          M.add_assoc (grpExtToCocycleFun E2 x y), ← M.add_assoc (M.neg (grpExtToCocycleFun E2 x y)),
          M.add_left_neg, M.zero_add]⟩)
  let toExt : GrpH2 G M → GrpExtClass G M :=
    Quot.lift (fun w => Quot.mk _ (cocycleToGrpExt w))
      (fun w1 w2 ⟨a, ha⟩ => Quot.sound ⟨a, fun p q => Prod.ext (by
        change M.add (M.add (M.add p.1 (M.act p.2 q.1)) (w1.toFun p.2 q.2)) (a.toFun (G.mul p.2 q.2)) =
          M.add (M.add (M.add p.1 (a.toFun p.2)) (M.act p.2 (M.add q.1 (a.toFun q.2))))
            (w2.toFun p.2 q.2)
        have hw := ha p.2 q.2
        have hw' : M.add (w1.toFun p.2 q.2) (a.toFun (G.mul p.2 q.2)) =
            M.add (M.add (M.act p.2 (a.toFun q.2)) (a.toFun p.2)) (w2.toFun p.2 q.2) := by
          have h1 := congrArg (fun z => M.add (M.add z (w2.toFun p.2 q.2)) (a.toFun (G.mul p.2 q.2))) hw
          unfold AbGrp.sub at h1
          rw [M.add_assoc (w1.toFun p.2 q.2), M.add_left_neg, M.add_zero] at h1
          rw [h1, M.add_assoc (M.add (M.act p.2 (a.toFun q.2)) (a.toFun p.2)),
            M.add_comm (M.neg (a.toFun (G.mul p.2 q.2))) (w2.toFun p.2 q.2),
            ← M.add_assoc (M.add (M.act p.2 (a.toFun q.2)) (a.toFun p.2)),
            M.add_assoc _ (M.neg (a.toFun (G.mul p.2 q.2))), M.add_left_neg, M.add_zero]
        rw [M.add_assoc (M.add p.1 (M.act p.2 q.1)), hw', M.act_add, ← M.add_assoc]
        apply congrArg (fun z => M.add z (w2.toFun p.2 q.2))
        rw [M.add_comm (M.act p.2 (a.toFun q.2)) (a.toFun p.2),
          M.add_assoc p.1 (M.act p.2 q.1), ← M.add_assoc (M.act p.2 q.1),
          M.add_comm (M.act p.2 q.1) (a.toFun p.2), M.add_assoc (a.toFun p.2), ← M.add_assoc])
        rfl⟩)
  refine ⟨{
    toFun := toH2
    invFun := toExt
    left_inv := Quot.ind (fun E => by
      change Quot.mk _ (cocycleToGrpExt (grpExtToCocycle E)) = Quot.mk _ E
      apply congrArg (Quot.mk _)
      cases E with
      | mk m h1 h2 h3 h4 h5 =>
        dsimp [cocycleToGrpExt]
        congr 1
        funext ⟨m1, g1⟩ ⟨m2, g2⟩
        exact (h5 m1 m2 g1 g2).symm)
    right_inv := Quot.ind (fun w => by
      change Quot.mk _ (grpExtToCocycle (cocycleToGrpExt w)) = Quot.mk _ w
      apply congrArg (Quot.mk _)
      cases w with
      | mk f h1 h2 h3 =>
        dsimp [grpExtToCocycle]
        congr 1
        funext x y
        change M.add (M.add M.zero (M.act x M.zero)) (f x y) = f x y
        rw [grpMod_act_zero, M.zero_add, M.zero_add])
  }, fun E => ⟨grpExtToCocycle E, rfl, rfl⟩⟩

/-! ### Parts 5 & 6: Non-Degenerate Positive and Negative Witnesses -/

private theorem part5_6 :
    Quot.mk (@LieCohom2 intCRing abelianZ2Lie trivialZLieMod) heisenbergCocycle ≠
      Quot.mk (@LieCohom2 intCRing abelianZ2Lie trivialZLieMod) zeroLieCocycle ∧
    Quot.mk (@GrpCohom2 z2Grp trivialZ2Mod) z4GrpCocycle ≠
      Quot.mk (@GrpCohom2 z2Grp trivialZ2Mod) zeroGrpCocycle ∧
    ¬ ImageIsIdeal z1ToAff1 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Heisenberg 2-cocycle is nonzero in H^2_CE(Z^2, Z)
    let evalHeis : LieH2 abelianZ2Lie trivialZLieMod → Int :=
      Quot.lift (fun w => w.toFun (1, 0) (0, 1)) (fun w1 w2 ⟨a, ha⟩ => by
        have h := ha (1, 0) (0, 1)
        have ha0 : a.toFun (0, 0) = 0 := ab_hom_zero a.toFun a.map_add
        change w1.toFun (1, 0) (0, 1) + -(w2.toFun (1, 0) (0, 1)) =
          (0 + -0) + -(a.toFun (0, 0)) at h
        rw [ha0] at h
        exact ab_eq_of_sub_eq_zero intCRing.toAbGrp h)
    intro heq
    have h1 := congrArg evalHeis heq
    change (1 : Int) * 1 + -(0 * 0) = 0 at h1
    contradiction
  · -- Z/4Z carry 2-cocycle is nonzero in H^2(Z/2Z, Z/2Z)
    let evalZ4 : GrpH2 z2Grp trivialZ2Mod → Bool :=
      Quot.lift (fun w => w.toFun true true) (fun w1 w2 ⟨a, ha⟩ => by
        have h := ha true true
        have ha0 : a.toFun false = false := a.map_one
        change xor (w1.toFun true true) (w2.toFun true true) =
          xor (xor (a.toFun true) (a.toFun true)) (a.toFun false) at h
        rw [ha0] at h
        cases h1 : w1.toFun true true <;> cases h2 : w2.toFun true true <;> cases ha1 : a.toFun true <;>
          simp_all)
    intro heq
    have h1 := congrArg evalZ4 heq
    change (true && true) = false at h1
    contradiction
  · -- Image of Z -> aff_1 is not an ideal
    intro hid
    obtain ⟨z, hz⟩ := hid 1 (0, 1)
    have h2 := congrArg Prod.snd hz
    change (0 : Int) = 1 * 1 + -(0 * 0) at h2
    contradiction

end OMA.P_mo_262658

theorem OMA.solution : type_of% @OMA.S_mo_262658.main :=
  ⟨OMA.P_mo_262658.part1_lie,
   OMA.P_mo_262658.part1_grp,
   OMA.P_mo_262658.part2,
   OMA.P_mo_262658.part3,
   OMA.P_mo_262658.part4,
   OMA.P_mo_262658.part5_6⟩
