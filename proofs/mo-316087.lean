import OMAStatements.S_mo_316087

namespace OMA.P_mo_316087

open OMA.S_mo_316087

/-! ### Reusable Ring, Module, and A-Infinity Lemmas -/

private theorem rmod_add_right_neg {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem rmod_add_left_cancel {R : CRing} (M : RMod R) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
  exact h1

private theorem rmod_add_self_eq_self {R : CRing} (M : RMod R) {x : M.Carrier}
    (h : M.add x x = x) : x = M.zero := by
  have h' : M.add x x = M.add x M.zero := by
    rw [M.add_zero]
    exact h
  exact rmod_add_left_cancel M h'

private theorem rmod_sub_self {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.sub x x = M.zero := by
  exact rmod_add_right_neg M x

private theorem rmod_neg_zero {R : CRing} (M : RMod R) :
    M.neg M.zero = M.zero := by
  rw [← M.add_zero (M.neg M.zero), M.add_left_neg]

private theorem rmod_add_four {R : CRing} (M : RMod R) (u v s t : M.Carrier) :
    M.add (M.add u v) (M.add s t) = M.add (M.add u s) (M.add v t) := by
  rw [M.add_assoc u v, ← M.add_assoc v s, M.add_comm v s, M.add_assoc s v, ← M.add_assoc u s]

private theorem rmod_zero_smul {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  have h0 := M.add_smul R.zero R.zero x
  rw [R.zero_add] at h0
  exact rmod_add_self_eq_self M h0.symm

private theorem rmod_smul_zero {R : CRing} (M : RMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h0 := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h0
  exact rmod_add_self_eq_self M h0.symm

private theorem cring_mul_zero (R : CRing) (r : R.Carrier) :
    R.mul r R.zero = R.zero := by
  have h0 := R.left_distrib r R.zero R.zero
  rw [R.zero_add] at h0
  have h1 := congrArg (R.add (R.neg (R.mul r R.zero))) h0
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
  exact h1.symm

private theorem ainf_m2_zero_left {R : CRing} (A : AInfAlg R) (y : A.Carrier) :
    A.m2 A.zero y = A.zero := by
  have h0 := A.m2_add_left A.zero A.zero y
  rw [A.zero_add] at h0
  exact rmod_add_self_eq_self A.toRMod h0.symm

private theorem ainf_m2_zero_right {R : CRing} (A : AInfAlg R) (x : A.Carrier) :
    A.m2 x A.zero = A.zero := by
  have h0 := A.m2_add_right x A.zero A.zero
  rw [A.zero_add] at h0
  exact rmod_add_self_eq_self A.toRMod h0.symm

private theorem ainf_m3_zero_1 {R : CRing} (A : AInfAlg R) (b c : A.Carrier) :
    A.m3 A.zero b c = A.zero := by
  have h0 := A.m3_add_1 A.zero A.zero b c
  rw [A.zero_add] at h0
  exact rmod_add_self_eq_self A.toRMod h0.symm

private theorem ainf_m3_zero_2 {R : CRing} (A : AInfAlg R) (a c : A.Carrier) :
    A.m3 a A.zero c = A.zero := by
  have h0 := A.m3_add_2 a A.zero A.zero c
  rw [A.zero_add] at h0
  exact rmod_add_self_eq_self A.toRMod h0.symm

private theorem ainf_m3_zero_3 {R : CRing} (A : AInfAlg R) (a b : A.Carrier) :
    A.m3 a b A.zero = A.zero := by
  have h0 := A.m3_add_3 a b A.zero A.zero
  rw [A.zero_add] at h0
  exact rmod_add_self_eq_self A.toRMod h0.symm

private theorem ainf_m3_neg_1 {R : CRing} (A : AInfAlg R) (a b c : A.Carrier) :
    A.m3 (A.neg a) b c = A.neg (A.m3 a b c) := by
  have h0 : A.add (A.m3 a b c) (A.m3 (A.neg a) b c) = A.add (A.m3 a b c) (A.neg (A.m3 a b c)) := by
    rw [← A.m3_add_1, rmod_add_right_neg A.toRMod, ainf_m3_zero_1, rmod_add_right_neg A.toRMod]
  exact rmod_add_left_cancel A.toRMod h0

private theorem ainf_m3_neg_2 {R : CRing} (A : AInfAlg R) (a b c : A.Carrier) :
    A.m3 a (A.neg b) c = A.neg (A.m3 a b c) := by
  have h0 : A.add (A.m3 a b c) (A.m3 a (A.neg b) c) = A.add (A.m3 a b c) (A.neg (A.m3 a b c)) := by
    rw [← A.m3_add_2, rmod_add_right_neg A.toRMod, ainf_m3_zero_2, rmod_add_right_neg A.toRMod]
  exact rmod_add_left_cancel A.toRMod h0

private theorem ainf_m3_neg_3 {R : CRing} (A : AInfAlg R) (a b c : A.Carrier) :
    A.m3 a b (A.neg c) = A.neg (A.m3 a b c) := by
  have h0 : A.add (A.m3 a b c) (A.m3 a b (A.neg c)) = A.add (A.m3 a b c) (A.neg (A.m3 a b c)) := by
    rw [← A.m3_add_3, rmod_add_right_neg A.toRMod, ainf_m3_zero_3, rmod_add_right_neg A.toRMod]
  exact rmod_add_left_cancel A.toRMod h0

private theorem ainfHom_map_zero {R : CRing} {A B : AInfAlg R} (g : AInfHom A B) :
    g.toFun A.zero = B.zero := by
  have h0 := g.map_add A.zero A.zero
  rw [A.zero_add] at h0
  exact rmod_add_self_eq_self B.toRMod h0.symm

private theorem ainfHom_ext {R : CRing} {A B : AInfAlg R} {f g : AInfHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  have hfun : _ = _ := funext h
  subst hfun
  rfl

private theorem augStrictUnitalAInfHom_ext {R : CRing} {A B : AugStrictUnitalAInf R}
    {f g : AugStrictUnitalAInfHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f0 _ _ =>
    cases g with
    | mk g0 _ _ =>
      have h0 : f0 = g0 := ainfHom_ext h
      subst h0
      rfl

/-! ### Part 1: Automatic Uniqueness of m_2-Units and m_1(e) = 0 -/

private theorem part1a :
    ∀ (R : CRing) (A : AInfAlg R) (e1 e2 : A.Carrier),
      IsM2Unit A e1 → IsM2Unit A e2 → e1 = e2 := by
  intro R A e1 e2 he1 he2
  calc e1 = A.m2 e1 e2 := (he2.2 e1).symm
       _ = e2 := he1.1 e2

private theorem part1b :
    ∀ (R : CRing) (A : AInfAlg R) (e : A.Carrier),
      IsM2Unit A e → A.m1 e = A.zero := by
  intro R A e he
  have h := A.stasheff2 e e
  rw [he.1 e, he.2 (A.m1 e), he.1 (A.m1 e)] at h
  exact rmod_add_self_eq_self A.toRMod h.symm

/-! ### Part 2: Stasheff n = 4 Rigidity -/

private theorem part2a :
    ∀ (R : CRing) (A : AInfAlg R) (e : A.Carrier),
      IsM2Unit A e → A.m3 e e e = A.zero := by
  intro R A e he
  have h := A.stasheff4 e e e e
  rw [he.2 (A.m3 e e e), he.1 (A.m3 e e e), he.1 e, rmod_sub_self A.toRMod, A.zero_add] at h
  exact rmod_add_self_eq_self A.toRMod h

private theorem part2b :
    ∀ (R : CRing) (A : AInfAlg R) (e : A.Carrier),
      IsM2Unit A e →
      (∀ x, A.m3 e e x = A.zero) → (∀ x, A.m3 x e e = A.zero) →
      IsStrictHigherUnit A e := by
  intro R A e he hleft hright
  have h1 : ∀ a b, A.m3 e a b = A.zero := by
    intro a b
    have hs := A.stasheff4 e e a b
    rw [hleft a, ainf_m2_zero_left A b, A.zero_add, he.1 (A.m3 e a b),
      he.1 e, he.1 a, rmod_sub_self A.toRMod, hleft (A.m2 a b), A.zero_add] at hs
    exact hs
  have h3 : ∀ a b, A.m3 a b e = A.zero := by
    intro a b
    have hs := A.stasheff4 a b e e
    rw [he.2 (A.m3 a b e), hright b, ainf_m2_zero_right A a, A.add_zero,
      hright (A.m2 a b), he.2 b, he.1 e] at hs
    dsimp only [RMod.sub] at hs
    rw [A.zero_add, A.add_left_neg] at hs
    exact hs
  have h2 : ∀ a b, A.m3 a e b = A.zero := by
    intro a b
    have hs := A.stasheff4 a e e b
    rw [hright a, ainf_m2_zero_left A b, hleft b, ainf_m2_zero_right A a, A.zero_add,
      he.2 a, he.1 e, he.1 b, rmod_sub_self A.toRMod, A.zero_add] at hs
    exact hs.symm
  exact ⟨h1, h2, h3⟩

/-! ### Part 3: Universal Unitalization Adjunction -/

private def extendFromIdeal {R : CRing} (A : AInfAlg R) (B : AugStrictUnitalAInf R)
    (g : AInfHom A (augIdealAInf B)) : AugStrictUnitalAInfHom (unitalize A) B where
  toFun := fun p => B.add (B.smul p.1 B.unit) (g.toFun p.2).1
  map_add := fun p q => by
    dsimp only
    rw [B.add_smul, g.map_add]
    exact rmod_add_four B.toRMod (B.smul p.1 B.unit) (B.smul q.1 B.unit)
      (g.toFun p.2).1 (g.toFun q.2).1
  map_smul := fun r p => by
    dsimp only
    rw [B.mul_smul, g.map_smul, B.smul_add]
  map_m1 := fun p => by
    dsimp only
    rw [rmod_zero_smul B.toRMod, B.zero_add, B.m1_add, B.m1_smul, B.m1_unit,
      rmod_smul_zero B.toRMod, B.zero_add]
    exact congrArg Subtype.val (g.map_m1 p.2)
  map_m2 := fun p q => by
    dsimp only
    rw [g.map_add, g.map_add, g.map_smul, g.map_smul, g.map_m2]
    dsimp only
    rw [B.m2_add_left, B.m2_add_right, B.m2_add_right,
      B.m2_smul_left, B.m2_smul_left, B.m2_smul_right, B.m2_smul_right,
      B.m2_unit_left, B.m2_unit_left, B.m2_unit_right,
      ← B.mul_smul, B.add_assoc (B.smul (R.mul p.1 q.1) B.unit),
      ← B.add_assoc (B.smul p.1 (g.toFun q.2).1)]
  map_m3 := fun p q s => by
    dsimp only
    rw [rmod_zero_smul B.toRMod, B.zero_add, g.map_m3]
    dsimp only
    rw [B.m3_add_1, B.m3_smul_1, B.m3_unit_1, rmod_smul_zero B.toRMod, B.zero_add,
      B.m3_add_2, B.m3_smul_2, B.m3_unit_2, rmod_smul_zero B.toRMod, B.zero_add,
      B.m3_add_3, B.m3_smul_3, B.m3_unit_3, rmod_smul_zero B.toRMod, B.zero_add]
  map_unit := by
    dsimp only
    have hg0 : (g.toFun A.zero).1 = B.zero := congrArg Subtype.val (ainfHom_map_zero g)
    rw [B.one_smul, hg0, B.add_zero]
  map_eps := fun p => by
    dsimp only
    rw [B.eps_add, B.eps_smul, B.eps_unit, R.mul_one, (g.toFun p.2).2, R.add_zero]

private theorem part3 :
    ∀ (R : CRing) (A : AInfAlg R) (B : AugStrictUnitalAInf R),
      ∃ e : AugStrictUnitalAInfHom (unitalize A) B ≃ AInfHom A (augIdealAInf B),
        ∀ f, e f = restrictToIdeal A B f := by
  intro R A B
  refine ⟨{
    toFun := restrictToIdeal A B
    invFun := extendFromIdeal A B
    left_inv := fun f => augStrictUnitalAInfHom_ext (fun p => by
      have hp : p = (unitalize A).add ((unitalize A).smul p.1 (unitalize A).unit) (R.zero, p.2) := by
        apply Prod.ext
        · dsimp only
          rw [R.mul_one, R.add_zero]
        · dsimp only
          rw [rmod_smul_zero A.toRMod, A.zero_add]
      have hfp := congrArg f.toFun hp
      rw [f.map_add, f.map_smul, f.map_unit] at hfp
      exact hfp.symm)
    right_inv := fun g => ainfHom_ext (fun a => Subtype.ext (by
      dsimp only [restrictToIdeal, extendFromIdeal]
      rw [rmod_zero_smul B.toRMod, B.zero_add]))
  }, fun _ => rfl⟩

/-! ### Part 4: Normalized-Bar Descent Characterization -/

private theorem part4 :
    ∀ (R : CRing) (A : AInfAlg R) (e : A.Carrier) (eps : A.Carrier → R.Carrier),
      eps e = R.one →
      ((∀ a b c, A.m3 (redProj A e eps a) (redProj A e eps b) (redProj A e eps c) = A.m3 a b c) ↔
        IsStrictHigherUnit A e) := by
  intro R A e eps heps
  have hred_e : redProj A e eps e = A.zero := by
    dsimp only [redProj]
    rw [heps, A.one_smul, rmod_sub_self A.toRMod]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      rw [← h e a b, hred_e, ainf_m3_zero_1]
    · intro a b
      rw [← h a e b, hred_e, ainf_m3_zero_2]
    · intro a b
      rw [← h a b e, hred_e, ainf_m3_zero_3]
  · intro hu a b c
    have hs1 : ∀ x y z, A.m3 (redProj A e eps x) y z = A.m3 x y z := by
      intro x y z
      dsimp only [redProj, RMod.sub]
      rw [A.m3_add_1, ainf_m3_neg_1, A.m3_smul_1, hu.1 y z,
        rmod_smul_zero A.toRMod, rmod_neg_zero A.toRMod, A.add_zero]
    have hs2 : ∀ x y z, A.m3 x (redProj A e eps y) z = A.m3 x y z := by
      intro x y z
      dsimp only [redProj, RMod.sub]
      rw [A.m3_add_2, ainf_m3_neg_2, A.m3_smul_2, hu.2.1 x z,
        rmod_smul_zero A.toRMod, rmod_neg_zero A.toRMod, A.add_zero]
    have hs3 : ∀ x y z, A.m3 x y (redProj A e eps z) = A.m3 x y z := by
      intro x y z
      dsimp only [redProj, RMod.sub]
      rw [A.m3_add_3, ainf_m3_neg_3, A.m3_smul_3, hu.2.2 x y,
        rmod_smul_zero A.toRMod, rmod_neg_zero A.toRMod, A.add_zero]
    rw [hs1, hs2, hs3]

/-! ### Part 5: Positive and Negative Witnesses over Z -/

private theorem part5 :
    (((unitalize nonTrivialAInf).m3 ((0 : Int), ((1 : Int), (0 : Int)))
        ((0 : Int), ((1 : Int), (0 : Int))) ((0 : Int), ((1 : Int), (0 : Int))) ≠
      (unitalize nonTrivialAInf).zero ∧
      IsStrictHigherUnit (unitalize nonTrivialAInf).toAInfAlg (unitalize nonTrivialAInf).unit) ∧
     (¬ (∀ a b c d : Int,
          (a * b * c) * d + a * (b * c * d) =
            ((a * b) * c * d - a * (b * c) * d) + a * b * (c * d)))) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have h2 := congrArg (fun p => p.2.2) h
    change (1 : Int) * 1 * 1 = 0 at h2
    omega
  · exact ⟨(unitalize nonTrivialAInf).m3_unit_1,
      (unitalize nonTrivialAInf).m3_unit_2,
      (unitalize nonTrivialAInf).m3_unit_3⟩
  · intro h
    have h1 := h 1 1 1 1
    omega

end OMA.P_mo_316087

theorem OMA.solution : type_of% @OMA.S_mo_316087.main :=
  ⟨OMA.P_mo_316087.part1a,
   OMA.P_mo_316087.part1b,
   OMA.P_mo_316087.part2a,
   OMA.P_mo_316087.part2b,
   OMA.P_mo_316087.part3,
   OMA.P_mo_316087.part4,
   OMA.P_mo_316087.part5⟩
