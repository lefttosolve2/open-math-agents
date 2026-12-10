import OMAStatements.S_mo_470289
import Mathlib

-- Problem: mo-470289
-- Upstream: https://mathoverflow.net/questions/470289
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_470289
open OMA.S_mo_470289

abbrev grpOf {G : Type} (R : GroupData G) : Group G where
  mul := R.mul
  one := R.one
  inv := R.inv
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  inv_mul_cancel := R.mul_left_inv

abbrev cgrpOf {A : Type} (R : AbGroupData A) : CommGroup A :=
  { grpOf R.toGroupData with mul_comm := R.mul_comm }

theorem core1 {D : Type} [Group D] (c1 c2 c3 c4 c5 P Q R S W V u1 u2 u3 u4 T : D)
    (z2 : ∀ x, c2 * x = x * c2) (z4 : ∀ x, c4 * x = x * c4) (z5 : ∀ x, c5 * x = x * c5)
    (E1 : P * Q = c1 * R * S) (E2 : S * W = c2 * V * u3) (E3 : R * V = c3 * u1 * u2)
    (E4 : P = u1 * T * u1⁻¹) (E5 : Q * W = c4 * u1 * u4) (E6 : T * u4 = c5 * u2 * u3) :
    c1 * c2 * c3 = c4 * c5 := by
  have A : P * Q * W = c1 * c2 * c3 * (u1 * u2 * u3) := by
    calc P * Q * W = c1 * R * S * W := by rw [E1]
      _ = c1 * R * (S * W) := by group
      _ = c1 * R * (c2 * V * u3) := by rw [E2]
      _ = c1 * (R * c2) * V * u3 := by group
      _ = c1 * (c2 * R) * V * u3 := by rw [← z2 R]
      _ = c1 * c2 * (R * V) * u3 := by group
      _ = c1 * c2 * (c3 * u1 * u2) * u3 := by rw [E3]
      _ = c1 * c2 * c3 * (u1 * u2 * u3) := by group
  have B : P * Q * W = c4 * c5 * (u1 * u2 * u3) := by
    calc P * Q * W = u1 * T * u1⁻¹ * (Q * W) := by rw [E4]; group
      _ = u1 * T * u1⁻¹ * (c4 * u1 * u4) := by rw [E5]
      _ = u1 * T * (u1⁻¹ * c4) * u1 * u4 := by group
      _ = u1 * T * (c4 * u1⁻¹) * u1 * u4 := by rw [← z4 u1⁻¹]
      _ = u1 * (T * c4) * u4 := by group
      _ = u1 * (c4 * T) * u4 := by rw [← z4 T]
      _ = (u1 * c4) * (T * u4) := by group
      _ = (c4 * u1) * (c5 * u2 * u3) := by rw [← z4 u1, E6]
      _ = c4 * (u1 * c5) * u2 * u3 := by group
      _ = c4 * (c5 * u1) * u2 * u3 := by rw [← z5 u1]
      _ = c4 * c5 * (u1 * u2 * u3) := by group
  exact mul_right_cancel (A.symm.trans B)

theorem core2 {D : Type} [Group D] (a b t c d t' Rr V u1 u2 : D)
    (zb : ∀ x, b * x = x * b) (zd : ∀ x, d * x = x * d)
    (H : (a * Rr) * (b * V) = (t' * (c * u1)) * (d * u2)) (E3 : Rr * V = t * u1 * u2) :
    a * b * t = t' * c * d := by
  apply mul_right_cancel (b := u1 * u2)
  calc a * b * t * (u1 * u2) = a * b * (t * u1 * u2) := by group
    _ = a * b * (Rr * V) := by rw [E3]
    _ = a * (b * Rr) * V := by group
    _ = a * (Rr * b) * V := by rw [zb Rr]
    _ = (a * Rr) * (b * V) := by group
    _ = (t' * (c * u1)) * (d * u2) := H
    _ = t' * c * (u1 * d) * u2 := by group
    _ = t' * c * (d * u1) * u2 := by rw [← zd u1]
    _ = t' * c * d * (u1 * u2) := by group

theorem core3 {D : Type} [Group D] (a b t c d Rr V u1 u2 : D)
    (zb : ∀ x, b * x = x * b) (zd : ∀ x, d * x = x * d)
    (E3 : Rr * V = t * u1 * u2) (H : a * b * t = c * d) :
    (a * Rr) * (b * V) = (c * u1) * (d * u2) := by
  calc (a * Rr) * (b * V) = a * (Rr * b) * V := by group
    _ = a * (b * Rr) * V := by rw [← zb Rr]
    _ = a * b * (Rr * V) := by group
    _ = a * b * (t * u1 * u2) := by rw [E3]
    _ = (a * b * t) * u1 * u2 := by group
    _ = (c * d) * u1 * u2 := by rw [H]
    _ = c * (d * u1) * u2 := by group
    _ = c * (u1 * d) * u2 := by rw [zd u1]
    _ = (c * u1) * (d * u2) := by group

theorem comm1 {A : Type} [CommGroup A] (a1 t2 t3 t4 t5 : A) (H : a1 * t2 * t3 = t4 * t5) :
    a1 * t5⁻¹ * (t2 * t4⁻¹) * t3 = 1 := by
  have e : a1 * t5⁻¹ * (t2 * t4⁻¹) * t3 = (a1 * t2 * t3) * (t4 * t5)⁻¹ := by
    rw [mul_inv_rev]; ac_rfl
  rw [e, H, mul_inv_cancel]

theorem comm2 {A : Type} [CommGroup A] (a b t t' c d : A) (H : a * b * t = t' * c * d) :
    t' = t * (a * d⁻¹ * (b * c⁻¹)) := by
  have e : t * (a * d⁻¹ * (b * c⁻¹)) = (a * b * t) * (c⁻¹ * d⁻¹) := by ac_rfl
  rw [e, H]
  have e2 : t' * c * d * (c⁻¹ * d⁻¹) = t' * (c * c⁻¹) * (d * d⁻¹) := by ac_rfl
  rw [e2]; simp

theorem comm3 {A : Type} [CommGroup A] (a b c d t : A) (H : t = 1 * (a * d⁻¹ * (b * c⁻¹))) :
    a⁻¹ * b⁻¹ * t = c⁻¹ * d⁻¹ := by
  rw [H, one_mul]
  have e : a⁻¹ * b⁻¹ * (a * d⁻¹ * (b * c⁻¹)) = (a⁻¹ * a) * (b⁻¹ * b) * (c⁻¹ * d⁻¹) := by ac_rfl
  rw [e]; simp

theorem comm4 {A : Type} [CommGroup A] (a b c d t : A) (H : 1 = t * (a * d⁻¹ * (b * c⁻¹))) :
    t = 1 * (a⁻¹ * (d⁻¹)⁻¹ * (b⁻¹ * (c⁻¹)⁻¹)) := by
  have ht : t = (a * d⁻¹ * (b * c⁻¹))⁻¹ := eq_inv_of_mul_eq_one_left H.symm
  rw [ht]
  simp only [mul_inv_rev, inv_inv, one_mul]
  ac_rfl

theorem g_idem {D : Type} [Group D] (x : D) (h : x = x * x) : x = 1 := by
  have := congrArg (fun y => x⁻¹ * y) h
  simpa using this.symm

theorem g_inv {D : Type} [Group D] (y z : D) (h : 1 = y * z) : z = y⁻¹ :=
  (inv_eq_of_mul_eq_one_right h.symm).symm

theorem iota_one {G A D : Type} {RG : GroupData G} {RA : AbGroupData A} {RD : GroupData D}
    {M : GModuleData RG RA} (TD : TeichmullerData RG RA RD M) : TD.iota RA.one = RD.one := by
  have h := TD.iota_mul RA.one RA.one
  rw [RA.one_mul] at h
  exact @g_idem D (grpOf RD) _ h

theorem act_inv {G A : Type} {RG : GroupData G} {RA : AbGroupData A}
    (M : GModuleData RG RA) (g : G) (x : A) : M.act g (RA.inv x) = RA.inv (M.act g x) := by
  have h1 : M.act g RA.one = RA.one := by
    have h := M.act_prod g RA.one RA.one
    rw [RA.one_mul] at h
    exact @g_idem A (grpOf RA.toGroupData) _ h
  have h := M.act_prod g x (RA.inv x)
  rw [RA.mul_right_inv, h1] at h
  exact @g_inv A (grpOf RA.toGroupData) _ _ h

theorem p1a {G A D : Type} {RG : GroupData G} {RA : AbGroupData A} {RD : GroupData D}
    {M : GModuleData RG RA} (TD : TeichmullerData RG RA RD M) : IsCocycle3 M TD.t := by
  intro g h k l
  have E1 := congrArg (TD.phi g) (TD.t_spec h k l)
  rw [TD.phi_mul, TD.phi_mul, TD.phi_mul, TD.phi_iota] at E1
  have E2 := TD.t_spec g (RG.mul h k) l
  rw [RG.mul_assoc h k l, ← RG.mul_assoc g h k] at E2
  have res : RD.mul (RD.mul (TD.iota (M.act g (TD.t h k l))) (TD.iota (TD.t g (RG.mul h k) l)))
      (TD.iota (TD.t g h k)) =
      RD.mul (TD.iota (TD.t g h (RG.mul k l))) (TD.iota (TD.t (RG.mul g h) k l)) :=
    @core1 D (grpOf RD) (TD.iota (M.act g (TD.t h k l))) (TD.iota (TD.t g (RG.mul h k) l))
      (TD.iota (TD.t g h k)) (TD.iota (TD.t g h (RG.mul k l))) (TD.iota (TD.t (RG.mul g h) k l))
      (TD.phi g (TD.phi h (TD.u k l))) (TD.phi g (TD.u h (RG.mul k l)))
      (TD.phi g (TD.u h k)) (TD.phi g (TD.u (RG.mul h k) l))
      (TD.u g (RG.mul h (RG.mul k l))) (TD.u g (RG.mul h k)) (TD.u g h) (TD.u (RG.mul g h) k)
      (TD.u (RG.mul (RG.mul g h) k) l) (TD.u (RG.mul g h) (RG.mul k l))
      (TD.phi (RG.mul g h) (TD.u k l))
      (TD.iota_central _) (TD.iota_central _) (TD.iota_central _)
      E1 E2 (TD.t_spec g h k) (TD.phi_comp g h (TD.u k l)) (TD.t_spec g h (RG.mul k l))
      (TD.t_spec (RG.mul g h) k l)
  rw [← TD.iota_mul, ← TD.iota_mul, ← TD.iota_mul] at res
  exact @comm1 A (cgrpOf RA) _ _ _ _ _ (TD.iota_inj _ _ res)

theorem p1b {G A D : Type} {RG : GroupData G} {RA : AbGroupData A} {RD : GroupData D}
    {M : GModuleData RG RA} (TD : TeichmullerData RG RA RD M)
    (c : G -> G -> A) (t' : G -> G -> G -> A)
    (hyp : forall g h k,
          RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
                 (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
          RD.mul (RD.mul (TD.iota (t' g h k))
                         (RD.mul (TD.iota (c g h)) (TD.u g h)))
                 (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))) :
    forall g h k, t' g h k = RA.mul (TD.t g h k) (d2 M c g h k) := by
  intro g h k
  have h0 := hyp g h k
  rw [TD.phi_mul, TD.phi_iota] at h0
  have res : RD.mul (RD.mul (TD.iota (M.act g (c h k))) (TD.iota (c g (RG.mul h k))))
      (TD.iota (TD.t g h k)) =
      RD.mul (RD.mul (TD.iota (t' g h k)) (TD.iota (c g h))) (TD.iota (c (RG.mul g h) k)) :=
    @core2 D (grpOf RD) (TD.iota (M.act g (c h k))) (TD.iota (c g (RG.mul h k)))
      (TD.iota (TD.t g h k)) (TD.iota (c g h)) (TD.iota (c (RG.mul g h) k)) (TD.iota (t' g h k))
      (TD.phi g (TD.u h k)) (TD.u g (RG.mul h k)) (TD.u g h) (TD.u (RG.mul g h) k)
      (TD.iota_central _) (TD.iota_central _) h0 (TD.t_spec g h k)
  rw [← TD.iota_mul, ← TD.iota_mul, ← TD.iota_mul, ← TD.iota_mul] at res
  exact @comm2 A (cgrpOf RA) _ _ _ _ _ _ (TD.iota_inj _ _ res)

end OMA.Aux_mo_470289

open OMA.S_mo_470289 OMA.Aux_mo_470289 in
theorem OMA.solution : type_of% @OMA.S_mo_470289.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G A D RG RA RD M TD
    refine ⟨p1a TD, fun c t' hyp => p1b TD c t' hyp, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      refine ⟨fun g h => RA.inv (c g h), fun g h k => ?_⟩
      rw [TD.phi_mul, TD.phi_iota]
      have H : RD.mul (RD.mul (TD.iota (M.act g (RA.inv (c h k))))
          (TD.iota (RA.inv (c g (RG.mul h k))))) (TD.iota (TD.t g h k)) =
          RD.mul (TD.iota (RA.inv (c g h))) (TD.iota (RA.inv (c (RG.mul g h) k))) := by
        rw [← TD.iota_mul, ← TD.iota_mul, ← TD.iota_mul, act_inv]
        exact congrArg TD.iota (@comm3 A (cgrpOf RA) _ _ _ _ _ (hc g h k))
      exact @core3 D (grpOf RD) (TD.iota (M.act g (RA.inv (c h k))))
        (TD.iota (RA.inv (c g (RG.mul h k)))) (TD.iota (TD.t g h k))
        (TD.iota (RA.inv (c g h))) (TD.iota (RA.inv (c (RG.mul g h) k)))
        (TD.phi g (TD.u h k)) (TD.u g (RG.mul h k)) (TD.u g h) (TD.u (RG.mul g h) k)
        (TD.iota_central _) (TD.iota_central _) (TD.t_spec g h k) H
    · rintro ⟨c, hc⟩
      have h1 := p1b TD c (fun _ _ _ => RA.one) (fun g h k => by
        rw [iota_one, RD.one_mul]; exact hc g h k)
      refine ⟨fun g h => RA.inv (c g h), fun g h k => ?_⟩
      simp only [d2]
      rw [act_inv]
      exact @comm4 A (cgrpOf RA) _ _ _ _ _ (h1 g h k)
  · intro G Q A RG RQ RA pi M
    refine ⟨fun f hf g h k l => ?_, ?_⟩
    · have := hf (pi.toFun g) (pi.toFun h) (pi.toFun k) (pi.toFun l)
      simp only [d3, inf3, pullbackMod, pi.map_mul] at this ⊢
      exact this
    · rintro f1 f2 ⟨c, hc⟩
      refine ⟨fun g h => c (pi.toFun g) (pi.toFun h), fun g h k => ?_⟩
      have := hc (pi.toFun g) (pi.toFun h) (pi.toFun k)
      simp only [d2, inf3, pullbackMod, pi.map_mul] at this ⊢
      exact this
  · intro g h k l
    cases g <;> cases h <;> cases k <;> cases l <;> rfl
  · rintro ⟨c, hc⟩
    have h1 := hc true true true
    have h2 := hc false false true
    have h3 := hc true false false
    simp only [d2, trivialZ2Mod, z2Group, z2GenCocycle3] at h1 h2 h3
    cases h00 : c false false <;> cases h01 : c false true <;> cases h10 : c true false <;>
      cases h11 : c true true <;> simp_all
  · refine ⟨fun a b => decide (2 ≤ a.val) && (b.val % 2 == 1), ?_⟩
    decide
