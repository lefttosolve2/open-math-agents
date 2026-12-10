import OMAStatements.S_mo_316087
import Mathlib

-- Problem: mo-316087
-- Upstream: https://mathoverflow.net/questions/316087
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_316087

open OMA.S_mo_316087

abbrev groupOf {R : CRing} (M : RMod R) : AddCommGroup M.Carrier :=
  letI : Add M.Carrier := ⟨M.add⟩
  letI : Zero M.Carrier := ⟨M.zero⟩
  letI : Neg M.Carrier := ⟨M.neg⟩
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with
    add_comm := M.add_comm }

theorem idemp_zero {R : CRing} (M : RMod R) (x : M.Carrier)
    (h : x = M.add x x) : x = M.zero := by
  let := groupOf M
  change x = x + x at h
  change x = 0
  exact left_eq_add.mp h

theorem zsmul_aux {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  apply idemp_zero M
  simpa only [R.zero_add] using M.add_smul R.zero R.zero x

theorem smulz_aux {R : CRing} (M : RMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  apply idemp_zero M
  simpa only [M.zero_add] using M.smul_add r M.zero M.zero

theorem m2z1 {R : CRing} (A : AInfAlg R) (x : A.Carrier) :
    A.m2 A.zero x = A.zero := by
  apply idemp_zero A.toRMod
  simpa only [A.zero_add] using A.m2_add_left A.zero A.zero x

theorem m2z2 {R : CRing} (A : AInfAlg R) (x : A.Carrier) :
    A.m2 x A.zero = A.zero := by
  apply idemp_zero A.toRMod
  simpa only [A.zero_add] using A.m2_add_right x A.zero A.zero

theorem m3z1 {R : CRing} (A : AInfAlg R) (x y : A.Carrier) :
    A.m3 A.zero x y = A.zero := by
  apply idemp_zero A.toRMod
  simpa only [A.zero_add] using A.m3_add_1 A.zero A.zero x y

theorem m3z2 {R : CRing} (A : AInfAlg R) (x y : A.Carrier) :
    A.m3 x A.zero y = A.zero := by
  apply idemp_zero A.toRMod
  simpa only [A.zero_add] using A.m3_add_2 x A.zero A.zero y

theorem m3z3 {R : CRing} (A : AInfAlg R) (x y : A.Carrier) :
    A.m3 x y A.zero = A.zero := by
  apply idemp_zero A.toRMod
  simpa only [A.zero_add] using A.m3_add_3 x y A.zero A.zero

theorem sub_self_aux {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.sub x x = M.zero := by
  unfold RMod.sub
  rw [M.add_comm, M.add_left_neg]

theorem rigidity {R : CRing} (A : AInfAlg R) (e : A.Carrier)
    (hu : IsM2Unit A e) (h1 : ∀ x, A.m3 e e x = A.zero)
    (h2 : ∀ x, A.m3 x e e = A.zero) : IsStrictHigherUnit A e := by
  obtain ⟨hl, hr⟩ := hu
  have first : ∀ a b, A.m3 e a b = A.zero := by
    intro a b
    have h := A.stasheff4 e e a b
    simpa only [hl, h1, m2z1, sub_self_aux, A.zero_add, A.add_zero] using h
  have third : ∀ a b, A.m3 a b e = A.zero := by
    intro a b
    have h := A.stasheff4 a b e e
    simp only [hr, h2, m2z2, A.add_zero] at h
    have hh : A.toRMod.sub A.zero (A.m3 a b e) = A.neg (A.m3 a b e) := by
      simp only [RMod.sub, A.zero_add]
    rw [hh, A.add_left_neg] at h
    exact h
  refine ⟨first, ?_, third⟩
  intro a b
  have h := A.stasheff4 a e e b
  simpa only [hr, hl, h1, h2, m2z1, m2z2, sub_self_aux, A.zero_add] using h.symm

theorem normdescent {R : CRing} (A : AInfAlg R) (e : A.Carrier)
    (eps : A.Carrier → R.Carrier) (he : eps e = R.one) :
    (∀ a b c, A.m3 (redProj A e eps a) (redProj A e eps b) (redProj A e eps c) =
      A.m3 a b c) ↔ IsStrictHigherUnit A e := by
  have hz : redProj A e eps e = A.zero := by
    rw [redProj, he, A.one_smul, sub_self_aux]
  constructor
  · intro h
    exact ⟨fun a b => by simpa only [hz, m3z1] using (h e a b).symm,
      fun a b => by simpa only [hz, m3z2] using (h a e b).symm,
      fun a b => by simpa only [hz, m3z3] using (h a b e).symm⟩
  · rintro ⟨h1, h2, h3⟩
    have decomp : ∀ a, a = A.add (redProj A e eps a) (A.smul (eps a) e) := by
      intro a
      unfold redProj RMod.sub
      rw [A.add_assoc, A.add_left_neg, A.add_zero]
    have q1 : ∀ a b c, A.m3 a b c = A.m3 (redProj A e eps a) b c := by
      intro a b c
      conv_lhs => rw [decomp a]
      rw [A.m3_add_1, A.m3_smul_1, h1, smulz_aux, A.add_zero]
    have q2 : ∀ a b c, A.m3 a b c = A.m3 a (redProj A e eps b) c := by
      intro a b c
      conv_lhs => rw [decomp b]
      rw [A.m3_add_2, A.m3_smul_2, h2, smulz_aux, A.add_zero]
    have q3 : ∀ a b c, A.m3 a b c = A.m3 a b (redProj A e eps c) := by
      intro a b c
      conv_lhs => rw [decomp c]
      rw [A.m3_add_3, A.m3_smul_3, h3, smulz_aux, A.add_zero]
    intro a b c
    exact ((q1 a b c).trans ((q2 _ _ _).trans (q3 _ _ _))).symm

theorem hom_ext {R : CRing} {A B : AInfAlg R} (f g : AInfHom A B)
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f
  cases g
  congr
  funext a
  exact h a

theorem aughom_ext {R : CRing} {A B : AugStrictUnitalAInf R}
    (f g : AugStrictUnitalAInfHom A B)
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f with
  | mk f hf hf' =>
    cases g with
    | mk g hg hg' =>
      congr
      exact hom_ext f g h

def extendHom {R : CRing} (A : AInfAlg R) (B : AugStrictUnitalAInf R)
    (f : AInfHom A (augIdealAInf B)) :
    AugStrictUnitalAInfHom (unitalize A) B where
  toFun p := B.add (B.smul p.1 B.unit) (f.toFun p.2).1
  map_add := by
    intro p q
    change B.add (B.smul (R.add p.1 q.1) B.unit) (f.toFun (A.add p.2 q.2)).1 =
      B.add (B.add (B.smul p.1 B.unit) (f.toFun p.2).1)
        (B.add (B.smul q.1 B.unit) (f.toFun q.2).1)
    rw [B.add_smul, f.map_add]
    change B.add (B.add (B.smul p.1 B.unit) (B.smul q.1 B.unit))
      (B.add (f.toFun p.2).1 (f.toFun q.2).1) = _
    let := groupOf B.toRMod
    change (B.smul p.1 B.unit + B.smul q.1 B.unit) +
      ((f.toFun p.2).1 + (f.toFun q.2).1) =
      (B.smul p.1 B.unit + (f.toFun p.2).1) +
        (B.smul q.1 B.unit + (f.toFun q.2).1)
    abel
  map_smul := by
    intro r p
    change B.add (B.smul (R.mul r p.1) B.unit) (f.toFun (A.smul r p.2)).1 =
      B.smul r (B.add (B.smul p.1 B.unit) (f.toFun p.2).1)
    rw [B.mul_smul, f.map_smul, B.smul_add]
  map_m1 := by
    intro p
    change B.add (B.smul R.zero B.unit) (f.toFun (A.m1 p.2)).1 =
      B.m1 (B.add (B.smul p.1 B.unit) (f.toFun p.2).1)
    rw [zsmul_aux B.toRMod, B.zero_add, B.m1_add, B.m1_smul, B.m1_unit,
      smulz_aux B.toRMod, B.zero_add, f.map_m1]
  map_m2 := by
    intro p q
    change B.add (B.smul (R.mul p.1 q.1) B.unit)
      (f.toFun (A.add (A.add (A.smul p.1 q.2) (A.smul q.1 p.2)) (A.m2 p.2 q.2))).1 =
      B.m2 (B.add (B.smul p.1 B.unit) (f.toFun p.2).1)
        (B.add (B.smul q.1 B.unit) (f.toFun q.2).1)
    rw [f.map_add, f.map_add, f.map_smul, f.map_smul, f.map_m2]
    change B.add (B.smul (R.mul p.1 q.1) B.unit)
      (B.add (B.add (B.smul p.1 (f.toFun q.2).1) (B.smul q.1 (f.toFun p.2).1))
        (B.m2 (f.toFun p.2).1 (f.toFun q.2).1)) = _
    simp only [B.m2_add_left, B.m2_add_right, B.m2_smul_left, B.m2_smul_right,
      B.m2_unit_left, B.m2_unit_right, ← B.mul_smul, B.add_assoc]
  map_m3 := by
    intro p q s
    change B.add (B.smul R.zero B.unit) (f.toFun (A.m3 p.2 q.2 s.2)).1 =
      B.m3 (B.add (B.smul p.1 B.unit) (f.toFun p.2).1)
        (B.add (B.smul q.1 B.unit) (f.toFun q.2).1)
        (B.add (B.smul s.1 B.unit) (f.toFun s.2).1)
    simp only [zsmul_aux B.toRMod, B.zero_add, f.map_m3, B.m3_add_1,
      B.m3_add_2, B.m3_add_3, B.m3_smul_1, B.m3_smul_2, B.m3_smul_3,
      B.m3_unit_1, B.m3_unit_2, B.m3_unit_3, smulz_aux B.toRMod]
  map_unit := by
    change B.add (B.smul R.one B.unit) (f.toFun A.zero).1 = B.unit
    have hf : (f.toFun A.zero).1 = B.zero := by
      apply idemp_zero B.toRMod
      have h := congrArg Subtype.val (f.map_add A.zero A.zero)
      change (f.toFun (A.add A.zero A.zero)).1 =
        B.add (f.toFun A.zero).1 (f.toFun A.zero).1 at h
      simpa only [A.zero_add] using h
    rw [B.one_smul, hf, B.add_zero]
  map_eps := by
    intro p
    change B.eps (B.add (B.smul p.1 B.unit) (f.toFun p.2).1) = p.1
    rw [B.eps_add, B.eps_smul, B.eps_unit, (f.toFun p.2).2, R.mul_one, R.add_zero]

theorem adjunction (R : CRing) (A : AInfAlg R) (B : AugStrictUnitalAInf R) :
    ∃ e : AugStrictUnitalAInfHom (unitalize A) B ≃ AInfHom A (augIdealAInf B),
      ∀ f, e f = restrictToIdeal A B f := by
  refine ⟨⟨restrictToIdeal A B, extendHom A B, ?_, ?_⟩, fun _ => rfl⟩
  · intro f
    apply aughom_ext
    intro p
    change B.add (B.smul p.1 B.unit) (f.toFun (R.zero, p.2)) = f.toFun p
    have h := f.map_smul p.1 (unitalize A).unit
    rw [f.map_unit] at h
    change f.toFun (R.mul p.1 R.one, A.smul p.1 A.zero) = _ at h
    rw [R.mul_one, smulz_aux A.toRMod] at h
    rw [← h, ← f.map_add]
    change f.toFun (R.add p.1 R.zero, A.add A.zero p.2) = _
    rw [R.add_zero, A.zero_add]
  · intro f
    apply hom_ext
    intro a
    apply Subtype.ext
    change B.add (B.smul R.zero B.unit) (f.toFun a).1 = (f.toFun a).1
    rw [zsmul_aux B.toRMod, B.zero_add]

end OMA.Aux_mo_316087

open OMA.S_mo_316087 OMA.Aux_mo_316087 in
theorem OMA.solution : type_of% @OMA.S_mo_316087.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro R A e1 e2 h1 h2
    exact (h2.2 e1).symm.trans (h1.1 e2)
  · intro R A e hu
    apply idemp_zero A.toRMod
    simpa only [hu.1, hu.2] using A.stasheff2 e e
  · intro R A e hu
    apply idemp_zero A.toRMod
    have h := A.stasheff4 e e e e
    simpa only [hu.1, hu.2, sub_self_aux, A.zero_add] using h.symm
  · exact fun R A e => rigidity A e
  · exact adjunction
  · exact fun R A e eps => normdescent A e eps
  · decide
  · exact ⟨(unitalize nonTrivialAInf).m3_unit_1,
      (unitalize nonTrivialAInf).m3_unit_2, (unitalize nonTrivialAInf).m3_unit_3⟩
  · intro h
    have hh := h 1 1 1 1
    norm_num at hh
