import OMAStatements.S_mo_291280
import Mathlib
-- Credit: @pankajarm

namespace X187w1A
open OMA.S_mo_291280

theorem r_add_neg (R : CommRingData) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm]; exact R.add_left_neg a

theorem r_right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem r_cancel (R : CommRingData) {x : R.Carrier} (h : R.add x x = x) : x = R.zero := by
  have h2 : R.add (R.add x x) (R.neg x) = R.add x (R.neg x) := by rw [h]
  rw [R.add_assoc, r_add_neg, R.add_zero] at h2
  exact h2

theorem r_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero :=
  r_cancel R (by rw [← R.left_distrib, R.zero_add])

theorem r_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm]; exact r_mul_zero R a

instance zeroR (R : CommRingData) : Zero R.Carrier := ⟨R.zero⟩
instance oneR (R : CommRingData) : One R.Carrier := ⟨R.one⟩
instance addR (R : CommRingData) : Add R.Carrier := ⟨R.add⟩
instance negR (R : CommRingData) : Neg R.Carrier := ⟨R.neg⟩
instance mulR (R : CommRingData) : Mul R.Carrier := ⟨R.mul⟩

instance commRingInst (R : CommRingData) : CommRing R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := r_right_distrib R
  zero_mul := r_zero_mul R
  mul_zero := r_mul_zero R
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem v_add_neg {R : CommRingData} (V : RingModule R) (a : V.Vec) : V.add a (V.neg a) = V.zero := by
  rw [V.add_comm]; exact V.add_left_neg a

theorem v_cancel {R : CommRingData} (V : RingModule R) {x : V.Vec} (h : V.add x x = x) :
    x = V.zero := by
  have h2 : V.add (V.add x x) (V.neg x) = V.add x (V.neg x) := by rw [h]
  rw [V.add_assoc, v_add_neg, V.add_zero] at h2
  exact h2

theorem v_smul_zero {R : CommRingData} (V : RingModule R) (a : R.Carrier) :
    V.smul a V.zero = V.zero :=
  v_cancel V (by rw [← V.smul_add, V.zero_add])

theorem v_zero_smul {R : CommRingData} (V : RingModule R) (u : V.Vec) :
    V.smul R.zero u = V.zero :=
  v_cancel V (by rw [← V.add_smul, R.zero_add])

instance zeroV {R : CommRingData} (V : RingModule R) : Zero V.Vec := ⟨V.zero⟩
instance addV {R : CommRingData} (V : RingModule R) : Add V.Vec := ⟨V.add⟩
instance negV {R : CommRingData} (V : RingModule R) : Neg V.Vec := ⟨V.neg⟩
instance smulV {R : CommRingData} (V : RingModule R) : SMul R.Carrier V.Vec := ⟨V.smul⟩

instance addCommGroupInst {R : CommRingData} (V : RingModule R) : AddCommGroup V.Vec where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := V.add_zero
  add_comm := V.add_comm
  neg_add_cancel := V.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance moduleInst {R : CommRingData} (V : RingModule R) : Module R.Carrier V.Vec where
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_add := V.smul_add
  add_smul := V.add_smul
  smul_zero := v_smul_zero V
  zero_smul := v_zero_smul V

theorem rA (R : CommRingData) (a b : R.Carrier) : R.add a b = a + b := rfl
theorem rM (R : CommRingData) (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem rN (R : CommRingData) (a : R.Carrier) : R.neg a = -a := rfl
theorem r0 (R : CommRingData) : R.zero = 0 := rfl
theorem r1 (R : CommRingData) : R.one = 1 := rfl
theorem vA {R : CommRingData} (V : RingModule R) (a b : V.Vec) : V.add a b = a + b := rfl
theorem vS {R : CommRingData} (V : RingModule R) (a : R.Carrier) (b : V.Vec) :
    V.smul a b = a • b := rfl
theorem vN {R : CommRingData} (V : RingModule R) (a : V.Vec) : V.neg a = -a := rfl
theorem v0 {R : CommRingData} (V : RingModule R) : V.zero = 0 := rfl

theorem sq1 {R : CommRingData} (c : CutoffPair R) : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
theorem do1 {R : CommRingData} (c : CutoffPair R) : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 :=
  c.deriv_orth

theorem part1 (R : CommRingData) (c : CutoffPair R) :
    (∀ (V : RingModule R) (p : V.Vec × V.Vec),
        totalGluingAdj V c (totalGluing V c p) = p ∧
        totalGluing V c (totalGluingAdj V c p) = p) ∧
      (∀ x y : R.Carrier × R.Carrier,
        pairInner R (totalGluing (selfModule R) c x) (totalGluing (selfModule R) c y) =
          pairInner R x y) := by
  have h := sq1 c
  refine ⟨fun V p => ?_, fun x y => ?_⟩
  · obtain ⟨a, b⟩ := p
    simp only [totalGluingAdj, totalGluing, vA, vS, rN]
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · show _ = a
      calc _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • a := by module
        _ = a := by rw [h, one_smul]
    · show _ = b
      calc _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • b := by module
        _ = b := by rw [h, one_smul]
    · show _ = a
      calc _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • a := by module
        _ = a := by rw [h, one_smul]
    · show _ = b
      calc _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • b := by module
        _ = b := by rw [h, one_smul]
  · obtain ⟨a, b⟩ := x
    obtain ⟨d, e⟩ := y
    simp only [pairInner, totalGluing, selfModule, rA, rM, rN]
    linear_combination (a * d + b * e) * h

theorem part2 (R : CommRingData) (c : CutoffPair R) :
      (∀ (V : RingModule R) (D : FirstOrderOp V c) (p : V.Vec × V.Vec),
        let q := totalGluing V c p
        let r := totalGluingAdj V c (D.apply q.1, D.apply q.2)
        let k := gluingPerturb V c p
        r = (V.add (D.apply p.1) k.1, V.add (D.apply p.2) k.2)) ∧
      (R.mul (cutoffOmega c) (cutoffOmega c) =
        R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂)) ∧
      (∀ x : R.Carrier × R.Carrier,
        pairInner R (gluingPerturb (selfModule R) c x) (gluingPerturb (selfModule R) c x) =
          R.mul (R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂)) (pairInner R x x)) ∧
      (c.dφ₁ = R.zero → c.dφ₂ = R.zero →
        ∀ (V : RingModule R) (p : V.Vec × V.Vec),
          gluingPerturb V c p = (V.zero, V.zero)) := by
  have h := sq1 c
  have h' := do1 c
  have lag : cutoffOmega c * cutoffOmega c = c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂ := by
    simp only [cutoffOmega, rA, rM, rN]
    linear_combination (c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂) * h - (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) * h'
  refine ⟨fun V D p => ?_, lag, fun x => ?_, fun h1 h2 V p => ?_⟩
  · obtain ⟨a, b⟩ := p
    simp only [totalGluingAdj, totalGluing, gluingPerturb]
    rw [D.map_add, D.map_add, D.leibniz_φ₁, D.leibniz_φ₂, D.leibniz_neg_φ₂, D.leibniz_φ₁]
    simp only [cutoffOmega, vA, vS, rN, rA, rM]
    refine Prod.ext ?_ ?_
    · show _ = D.apply a + _
      calc _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • D.apply a + (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) • a
            + (c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁)) • b := by module
        _ = _ := by rw [h, h', one_smul, zero_smul, add_zero]
    · show _ = D.apply b + _
      calc _ = (c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂) • D.apply b + (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) • b
            + (-(c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁))) • a := by module
        _ = _ := by rw [h, h', one_smul, zero_smul, add_zero]
  · obtain ⟨a, b⟩ := x
    simp only [pairInner, gluingPerturb, selfModule, rA, rM, rN]
    linear_combination (a * a + b * b) * lag
  · obtain ⟨a, b⟩ := p
    have hw : cutoffOmega c = 0 := by
      simp only [cutoffOmega, rA, rM, rN, h1, h2, r0]; ring
    simp only [gluingPerturb, hw, vS, v0, rN, neg_zero, zero_smul]

theorem part3 : ∀ (F : FredholmSystem) (D₁ D₂ D_sharp D_tube : F.Op),
      F.IsFredholm D₁ → F.IsFredholm D₂ → F.IsFredholm D_sharp → F.IsInvertible D_tube →
      F.conjugate (F.oplus D_sharp D_tube) = F.perturb (F.oplus D₁ D₂) →
      fredIndex F D_sharp = fredIndex F D₁ + fredIndex F D₂ ∧
      (F.IsSurjective D₁ → F.IsSurjective D₂ →
        F.IsSurjective (F.perturb (F.oplus D₁ D₂)) →
        F.IsSurjective D_sharp ∧ F.kerDim D_sharp = F.kerDim D₁ + F.kerDim D₂) := by
  intro F D₁ D₂ Ds Dt h1 h2 hs ht he
  have e1 := F.conj_index _ (F.oplus_fred _ _ hs (F.inv_fred _ ht))
  have e2 := F.perturb_index _ (F.oplus_fred _ _ h1 h2)
  rw [he, e2, F.oplus_ker, F.oplus_coker, F.oplus_ker, F.oplus_coker,
    F.inv_ker_zero _ ht, F.inv_coker_zero _ ht] at e1
  have idx : fredIndex F Ds = fredIndex F D₁ + fredIndex F D₂ := by
    unfold fredIndex; push_cast at e1; omega
  refine ⟨idx, fun s1 s2 sp => ?_⟩
  rw [← he] at sp
  have so := (F.surj_iff_coker_zero _).1 (F.conj_surj _ sp)
  rw [F.oplus_coker] at so
  have c0 : F.cokerDim Ds = 0 := by omega
  have c1 := (F.surj_iff_coker_zero _).1 s1
  have c2 := (F.surj_iff_coker_zero _).1 s2
  refine ⟨(F.surj_iff_coker_zero _).2 c0, ?_⟩
  unfold fredIndex at idx
  rw [c0, c1, c2] at idx
  omega

end X187w1A

theorem OMA.solution : type_of% @OMA.S_mo_291280.main :=
  ⟨fun R c => X187w1A.part1 R c, fun R c => X187w1A.part2 R c, X187w1A.part3⟩
