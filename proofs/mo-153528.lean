import OMAStatements.S_mo_153528

namespace OMA.P_mo_153528

open OMA.S_mo_153528

private def scalarMap {R : Type 0} [Ring R] (M : LeftModule R) (m : M.carrier) :
    (regularMod R).carrier →ₗ[R] M.carrier where
  toFun r := r • m
  map_add' r₁ r₂ := add_smul r₁ r₂ m
  map_smul' r₁ r₂ := mul_smul r₁ r₂ m

private def rightMul (R : Type 0) [Ring R] (r : R) :
    (regularMod R).carrier →ₗ[R] (regularMod R).carrier where
  toFun x := x * r
  map_add' x₁ x₂ := add_mul x₁ x₂ r
  map_smul' a x := mul_assoc a x r

private lemma linearMap_eq_rightMul {R : Type 0} [Ring R]
    (g : (regularMod R).carrier →ₗ[R] (regularMod R).carrier) :
    g = rightMul R (g (1 : R)) := by
  apply LinearMap.ext
  intro x
  have h := map_smul g x (1 : R)
  change g (x * 1) = x * g 1 at h
  rw [mul_one] at h
  exact h

/-! ### Part 1: `End(Id_{R-Mod}) ≅ Z(R)` and commutative reconstruction -/

private def centerToEndId (R : Type 0) [Ring R] (z : RingCenter R) : EndId R where
  app M := {
    toFun := fun m => z.val • m
    map_add' := fun x y => smul_add z.val x y
    map_smul' := fun r m => by
      change z.val • (r • m) = r • (z.val • m)
      rw [smul_smul, z.comm r, ← smul_smul]
  }
  naturality f m := by
    change z.val • f m = f (z.val • m)
    exact (map_smul f z.val m).symm

private lemma endIdToCenter_left_inv (R : Type 0) [Ring R] (η : EndId R) :
    centerToEndId R (endIdToCenter R η) = η := by
  cases η with
  | mk appH natH =>
    change EndId.mk _ _ = EndId.mk _ _
    congr 1
    funext M
    apply LinearMap.ext
    intro m
    have hnat := natH (M := regularMod R) (N := M) (scalarMap M m) (1 : R)
    change appH M ((1 : R) • m) = appH (regularMod R) (1 : R) • m at hnat
    rw [one_smul] at hnat
    exact hnat.symm

private lemma endIdToCenter_right_inv (R : Type 0) [Ring R] (z : RingCenter R) :
    endIdToCenter R (centerToEndId R z) = z := by
  cases z with
  | mk v hcomm =>
    change RingCenter.mk (v * 1) _ = RingCenter.mk v hcomm
    congr 1
    exact mul_one v

private lemma endIdToCenter_bijective (R : Type 0) [Ring R] :
    Function.Bijective (endIdToCenter R) := by
  refine ⟨fun η₁ η₂ h => ?_, fun z => ⟨centerToEndId R z, endIdToCenter_right_inv R z⟩⟩
  rw [← endIdToCenter_left_inv R η₁, ← endIdToCenter_left_inv R η₂, h]

private def endIdEquivCenter (R : Type 0) [Ring R] : EndId R ≃+* RingCenter R where
  toFun := endIdToCenter R
  invFun := centerToEndId R
  left_inv := endIdToCenter_left_inv R
  right_inv := endIdToCenter_right_inv R
  map_mul' := (endIdToCenter R).map_mul
  map_add' := (endIdToCenter R).map_add

private def commRingEquivCenter (R : Type 0) [CommRing R] : R ≃+* RingCenter R where
  toFun r := ⟨r, fun x => mul_comm r x⟩
  invFun z := z.val
  left_inv _ := rfl
  right_inv z := by cases z; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def endIdTransport {R S : Type 0} [Ring R] [Ring S] (E : ModEquiv R S)
    (η : EndId R) : EndId S where
  app N := (E.counit N).toFun.comp ((E.map (η.app (E.invFun N))).comp (E.counit N).invFun)
  naturality {M N} g m := by
    change (E.counit N).toFun (E.map (η.app (E.invFun N)) ((E.counit N).invFun (g m))) =
      g ((E.counit M).toFun (E.map (η.app (E.invFun M)) ((E.counit M).invFun m)))
    have h1 : (E.counit N).invFun (g m) = E.map (E.invMap g) ((E.counit M).invFun m) := by
      have hc := E.counit_nat g ((E.counit M).invFun m)
      rw [(E.counit M).right_inv] at hc
      rw [← hc, (E.counit N).left_inv]
    rw [h1, ← E.map_comp]
    have hcomp : (η.app (E.invFun N)).comp (E.invMap g) =
        (E.invMap g).comp (η.app (E.invFun M)) := by
      apply LinearMap.ext
      intro x
      exact η.naturality (E.invMap g) x
    rw [hcomp, E.map_comp, E.counit_nat]

private def endIdTransportInv {R S : Type 0} [Ring R] [Ring S] (E : ModEquiv R S)
    (θ : EndId S) : EndId R where
  app M := (E.unit M).toFun.comp ((E.invMap (θ.app (E.toFun M))).comp (E.unit M).invFun)
  naturality {M N} f m := by
    change (E.unit N).toFun (E.invMap (θ.app (E.toFun N)) ((E.unit N).invFun (f m))) =
      f ((E.unit M).toFun (E.invMap (θ.app (E.toFun M)) ((E.unit M).invFun m)))
    have h1 : (E.unit N).invFun (f m) = E.invMap (E.map f) ((E.unit M).invFun m) := by
      have hu := E.unit_nat f ((E.unit M).invFun m)
      rw [(E.unit M).right_inv] at hu
      rw [← hu, (E.unit N).left_inv]
    rw [h1, ← E.invMap_comp]
    have hcomp : (θ.app (E.toFun N)).comp (E.map f) =
        (E.map f).comp (θ.app (E.toFun M)) := by
      apply LinearMap.ext
      intro x
      exact θ.naturality (E.map f) x
    rw [hcomp, E.invMap_comp, E.unit_nat]

private lemma endIdTransport_app_toFun {R S : Type 0} [Ring R] [Ring S]
    (E : ModEquiv R S) (η : EndId R) (M : LeftModule R) :
    (endIdTransport E η).app (E.toFun M) = E.map (η.app M) := by
  apply LinearMap.ext
  intro y
  let g : (E.toFun M).carrier →ₗ[S] (E.toFun M).carrier :=
    (E.map (E.unit M).toFun).comp (E.counit (E.toFun M)).invFun
  let x : (E.toFun M).carrier :=
    (E.counit (E.toFun M)).toFun (E.map (E.unit M).invFun y)
  have hgx : g x = y := by
    change E.map (E.unit M).toFun ((E.counit (E.toFun M)).invFun
      ((E.counit (E.toFun M)).toFun (E.map (E.unit M).invFun y))) = y
    rw [(E.counit (E.toFun M)).left_inv, ← E.map_comp]
    have hid : (E.unit M).toFun.comp (E.unit M).invFun = LinearMap.id := by
      apply LinearMap.ext; intro z; exact (E.unit M).right_inv z
    rw [hid, E.map_id]
  calc (endIdTransport E η).app (E.toFun M) y
      = (endIdTransport E η).app (E.toFun M) (g x) := by rw [hgx]
    _ = g ((endIdTransport E η).app (E.toFun M) x) := (endIdTransport E η).naturality g x
    _ = E.map (E.unit M).toFun
          (E.map (η.app (E.invFun (E.toFun M))) (E.map (E.unit M).invFun y)) := by
        change E.map (E.unit M).toFun ((E.counit (E.toFun M)).invFun
          ((E.counit (E.toFun M)).toFun (E.map (η.app (E.invFun (E.toFun M)))
            ((E.counit (E.toFun M)).invFun
              ((E.counit (E.toFun M)).toFun (E.map (E.unit M).invFun y)))))) = _
        rw [(E.counit (E.toFun M)).left_inv, (E.counit (E.toFun M)).left_inv]
    _ = E.map ((E.unit M).toFun.comp ((η.app (E.invFun (E.toFun M))).comp (E.unit M).invFun)) y := by
        rw [E.map_comp, E.map_comp]
    _ = E.map (η.app M) y := by
        have hEq : (E.unit M).toFun.comp ((η.app (E.invFun (E.toFun M))).comp (E.unit M).invFun) =
            η.app M := by
          apply LinearMap.ext
          intro z
          change (E.unit M).toFun (η.app (E.invFun (E.toFun M)) ((E.unit M).invFun z)) = η.app M z
          rw [← η.naturality (E.unit M).toFun, (E.unit M).right_inv]
        rw [hEq]

private lemma endIdTransportInv_app_invFun {R S : Type 0} [Ring R] [Ring S]
    (E : ModEquiv R S) (θ : EndId S) (N : LeftModule S) :
    (endIdTransportInv E θ).app (E.invFun N) = E.invMap (θ.app N) := by
  apply LinearMap.ext
  intro y
  let g : (E.invFun N).carrier →ₗ[R] (E.invFun N).carrier :=
    (E.invMap (E.counit N).toFun).comp (E.unit (E.invFun N)).invFun
  let x : (E.invFun N).carrier :=
    (E.unit (E.invFun N)).toFun (E.invMap (E.counit N).invFun y)
  have hgx : g x = y := by
    change E.invMap (E.counit N).toFun ((E.unit (E.invFun N)).invFun
      ((E.unit (E.invFun N)).toFun (E.invMap (E.counit N).invFun y))) = y
    rw [(E.unit (E.invFun N)).left_inv, ← E.invMap_comp]
    have hid : (E.counit N).toFun.comp (E.counit N).invFun = LinearMap.id := by
      apply LinearMap.ext; intro z; exact (E.counit N).right_inv z
    rw [hid, E.invMap_id]
  calc (endIdTransportInv E θ).app (E.invFun N) y
      = (endIdTransportInv E θ).app (E.invFun N) (g x) := by rw [hgx]
    _ = g ((endIdTransportInv E θ).app (E.invFun N) x) :=
        (endIdTransportInv E θ).naturality g x
    _ = E.invMap (E.counit N).toFun
          (E.invMap (θ.app (E.toFun (E.invFun N))) (E.invMap (E.counit N).invFun y)) := by
        change E.invMap (E.counit N).toFun ((E.unit (E.invFun N)).invFun
          ((E.unit (E.invFun N)).toFun (E.invMap (θ.app (E.toFun (E.invFun N)))
            ((E.unit (E.invFun N)).invFun
              ((E.unit (E.invFun N)).toFun (E.invMap (E.counit N).invFun y)))))) = _
        rw [(E.unit (E.invFun N)).left_inv, (E.unit (E.invFun N)).left_inv]
    _ = E.invMap ((E.counit N).toFun.comp
          ((θ.app (E.toFun (E.invFun N))).comp (E.counit N).invFun)) y := by
        rw [E.invMap_comp, E.invMap_comp]
    _ = E.invMap (θ.app N) y := by
        have hEq : (E.counit N).toFun.comp
            ((θ.app (E.toFun (E.invFun N))).comp (E.counit N).invFun) = θ.app N := by
          apply LinearMap.ext
          intro z
          change (E.counit N).toFun (θ.app (E.toFun (E.invFun N)) ((E.counit N).invFun z)) =
            θ.app N z
          rw [← θ.naturality (E.counit N).toFun, (E.counit N).right_inv]
        rw [hEq]

private def endIdEquivOfModEquiv {R S : Type 0} [Ring R] [Ring S] (E : ModEquiv R S) :
    EndId R ≃+* EndId S where
  toFun := endIdTransport E
  invFun := endIdTransportInv E
  left_inv η := by
    cases η with
    | mk appH natH =>
      change EndId.mk _ _ = EndId.mk _ _
      congr 1
      funext M
      apply LinearMap.ext
      intro m
      change (E.unit M).toFun (E.invMap ((endIdTransport E ⟨appH, natH⟩).app (E.toFun M))
        ((E.unit M).invFun m)) = appH M m
      rw [endIdTransport_app_toFun, E.unit_nat, (E.unit M).right_inv]
  right_inv θ := by
    cases θ with
    | mk appH natH =>
      change EndId.mk _ _ = EndId.mk _ _
      congr 1
      funext N
      apply LinearMap.ext
      intro n
      change (E.counit N).toFun (E.map ((endIdTransportInv E ⟨appH, natH⟩).app (E.invFun N))
        ((E.counit N).invFun n)) = appH N n
      rw [endIdTransportInv_app_invFun, E.counit_nat, (E.counit N).right_inv]
  map_mul' η₁ η₂ := by
    change EndId.mk _ _ = EndId.mk _ _
    congr 1
    funext N
    apply LinearMap.ext
    intro n
    change (E.counit N).toFun (E.map ((η₁.app (E.invFun N)).comp (η₂.app (E.invFun N)))
        ((E.counit N).invFun n)) =
      (E.counit N).toFun (E.map (η₁.app (E.invFun N)) ((E.counit N).invFun
        ((E.counit N).toFun (E.map (η₂.app (E.invFun N)) ((E.counit N).invFun n)))))
    rw [(E.counit N).left_inv, E.map_comp]
  map_add' η₁ η₂ := by
    change EndId.mk _ _ = EndId.mk _ _
    congr 1
    funext N
    apply LinearMap.ext
    intro n
    change (E.counit N).toFun (E.map (η₁.app (E.invFun N) + η₂.app (E.invFun N))
        ((E.counit N).invFun n)) =
      (E.counit N).toFun (E.map (η₁.app (E.invFun N)) ((E.counit N).invFun n)) +
      (E.counit N).toFun (E.map (η₂.app (E.invFun N)) ((E.counit N).invFun n))
    rw [map_add, LinearMap.add_apply, map_add]

private lemma comm_reconstruction (R S : Type 0) [CommRing R] [CommRing S] :
    Nonempty (ModEquiv R S) → Nonempty (R ≃+* S) := by
  rintro ⟨E⟩
  exact ⟨(((commRingEquivCenter R).trans (endIdEquivCenter R).symm).trans
    (endIdEquivOfModEquiv E)).trans ((endIdEquivCenter S).trans (commRingEquivCenter S).symm)⟩

/-! ### Part 2: Morita equivalence `R-Mod ≃ M_2(R)-Mod` and non-uniqueness `R ≇ M_2(R)` -/

private def e11 (R : Type 0) [Ring R] : Mat2 R := ⟨1, 0, 0, 0⟩
private def e12 (R : Type 0) [Ring R] : Mat2 R := ⟨0, 1, 0, 0⟩
private def e21 (R : Type 0) [Ring R] : Mat2 R := ⟨0, 0, 1, 0⟩
private def diag1 {R : Type 0} [Ring R] (r : R) : Mat2 R := ⟨r, 0, 0, 0⟩

private lemma e11_mul_e11 (R : Type 0) [Ring R] : e11 R * e11 R = e11 R := by
  change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
  congr 1
  · change 1 * 1 + 0 * 0 = (1 : R); rw [one_mul, zero_mul, add_zero]
  · change 1 * 0 + 0 * 0 = (0 : R); rw [mul_zero, zero_mul, add_zero]
  · change 0 * 1 + 0 * 0 = (0 : R); rw [zero_mul, zero_mul, add_zero]
  · change 0 * 0 + 0 * 0 = (0 : R); rw [zero_mul, add_zero]

private lemma e11_mul_e12 (R : Type 0) [Ring R] : e11 R * e12 R = e12 R := by
  change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
  congr 1
  · change 1 * 0 + 0 * 0 = (0 : R); rw [mul_zero, zero_mul, add_zero]
  · change 1 * 1 + 0 * 0 = (1 : R); rw [one_mul, zero_mul, add_zero]
  · change 0 * 0 + 0 * 0 = (0 : R); rw [zero_mul, add_zero]
  · change 0 * 1 + 0 * 0 = (0 : R); rw [zero_mul, zero_mul, add_zero]

private lemma e12_mul_e11 (R : Type 0) [Ring R] : e12 R * e11 R = 0 := by
  change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
  congr 1
  · change 0 * 1 + 1 * 0 = (0 : R); rw [zero_mul, mul_zero, add_zero]
  · change 0 * 0 + 1 * 0 = (0 : R); rw [zero_mul, mul_zero, add_zero]
  · change 0 * 1 + 0 * 0 = (0 : R); rw [zero_mul, zero_mul, add_zero]
  · change 0 * 0 + 0 * 0 = (0 : R); rw [zero_mul, add_zero]

private lemma e11_mul_e21 (R : Type 0) [Ring R] : e11 R * e21 R = 0 := by
  change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
  congr 1
  · change 1 * 0 + 0 * 1 = (0 : R); rw [mul_zero, zero_mul, add_zero]
  · change 1 * 0 + 0 * 0 = (0 : R); rw [mul_zero, zero_mul, add_zero]
  · change 0 * 0 + 0 * 1 = (0 : R); rw [zero_mul, zero_mul, add_zero]
  · change 0 * 0 + 0 * 0 = (0 : R); rw [zero_mul, add_zero]

private lemma e12_mul_e21 (R : Type 0) [Ring R] : e12 R * e21 R = e11 R := by
  change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
  congr 1
  · change 0 * 0 + 1 * 1 = (1 : R); rw [zero_mul, one_mul, zero_add]
  · change 0 * 0 + 1 * 0 = (0 : R); rw [zero_mul, mul_zero, add_zero]
  · change 0 * 0 + 0 * 1 = (0 : R); rw [zero_mul, zero_mul, add_zero]
  · change 0 * 0 + 0 * 0 = (0 : R); rw [zero_mul, add_zero]

private lemma e11_add_e21_mul_e12 (R : Type 0) [Ring R] :
    e11 R + e21 R * e12 R = 1 := by
  change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
  congr 1
  · change 1 + (0 * 0 + 0 * 0) = (1 : R); rw [zero_mul, add_zero, add_zero]
  · change 0 + (0 * 1 + 0 * 0) = (0 : R); rw [zero_mul, zero_mul, add_zero, add_zero]
  · change 0 + (1 * 0 + 0 * 0) = (0 : R); rw [mul_zero, zero_mul, add_zero, add_zero]
  · change 0 + (1 * 1 + 0 * 0) = (1 : R); rw [one_mul, zero_mul, add_zero, zero_add]

private lemma e11_mul_diag1 {R : Type 0} [Ring R] (r : R) :
    e11 R * diag1 r = diag1 r := by
  change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
  congr 1
  · change 1 * r + 0 * 0 = r; rw [one_mul, zero_mul, add_zero]
  · change 1 * 0 + 0 * 0 = (0 : R); rw [mul_zero, zero_mul, add_zero]
  · change 0 * r + 0 * 0 = (0 : R); rw [zero_mul, zero_mul, add_zero]
  · change 0 * 0 + 0 * 0 = (0 : R); rw [zero_mul, add_zero]

private lemma diag1_mul_diag1 {R : Type 0} [Ring R] (r s : R) :
    diag1 r * diag1 s = diag1 (r * s) := by
  change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
  congr 1
  · change r * s + 0 * 0 = r * s; rw [zero_mul, add_zero]
  · change r * 0 + 0 * 0 = (0 : R); rw [mul_zero, zero_mul, add_zero]
  · change 0 * s + 0 * 0 = (0 : R); rw [zero_mul, zero_mul, add_zero]
  · change 0 * 0 + 0 * 0 = (0 : R); rw [zero_mul, add_zero]

private lemma mul_e11_decomp {R : Type 0} [Ring R] (A : Mat2 R) :
    A * e11 R = diag1 A.a11 + e21 R * diag1 A.a21 := by
  cases A with
  | mk a11 a12 a21 a22 =>
    change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1
    · change a11 * 1 + a12 * 0 = a11 + (0 * a21 + 0 * 0)
      simp only [mul_one, mul_zero, zero_mul, add_zero]
    · change a11 * 0 + a12 * 0 = 0 + (0 * 0 + 0 * 0)
      simp only [mul_zero, add_zero]
    · change a21 * 1 + a22 * 0 = 0 + (1 * a21 + 0 * 0)
      simp only [mul_one, mul_zero, one_mul, add_zero, zero_add]
    · change a21 * 0 + a22 * 0 = 0 + (1 * 0 + 0 * 0)
      simp only [mul_zero, add_zero]

private lemma mul_e21_decomp {R : Type 0} [Ring R] (A : Mat2 R) :
    A * e21 R = diag1 A.a12 + e21 R * diag1 A.a22 := by
  cases A with
  | mk a11 a12 a21 a22 =>
    change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1
    · change a11 * 0 + a12 * 1 = a12 + (0 * a22 + 0 * 0)
      simp only [mul_zero, mul_one, zero_mul, zero_add, add_zero]
    · change a11 * 0 + a12 * 0 = 0 + (0 * 0 + 0 * 0)
      simp only [mul_zero, add_zero]
    · change a21 * 0 + a22 * 1 = 0 + (1 * a22 + 0 * 0)
      simp only [mul_zero, mul_one, one_mul, zero_add, add_zero]
    · change a21 * 0 + a22 * 0 = 0 + (1 * 0 + 0 * 0)
      simp only [mul_zero, add_zero]

private structure Pair (A : Type 0) where
  fst : A
  snd : A

private lemma Pair.ext {A : Type 0} {p q : Pair A} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) :
    p = q := by
  cases p; cases q; cases h1; cases h2; rfl

private instance {A : Type 0} [AddCommGroup A] : AddCommGroup (Pair A) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.fst + q.fst, p.snd + q.snd⟩
  neg p := ⟨-p.fst, -p.snd⟩
  sub p q := ⟨p.fst + -q.fst, p.snd + -q.snd⟩
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  zsmul n p := ⟨n • p.fst, n • p.snd⟩
  sub_eq_add_neg _ _ := rfl
  add_assoc p q r := Pair.ext (add_assoc p.fst q.fst r.fst) (add_assoc p.snd q.snd r.snd)
  zero_add p := Pair.ext (zero_add p.fst) (zero_add p.snd)
  add_zero p := Pair.ext (add_zero p.fst) (add_zero p.snd)
  nsmul_zero p := Pair.ext (zero_nsmul p.fst) (zero_nsmul p.snd)
  nsmul_succ n p := Pair.ext (succ_nsmul p.fst n) (succ_nsmul p.snd n)
  zsmul_zero' p := Pair.ext (zero_zsmul p.fst) (zero_zsmul p.snd)
  zsmul_succ' n p := Pair.ext (SubNegMonoid.zsmul_succ' n p.fst) (SubNegMonoid.zsmul_succ' n p.snd)
  zsmul_neg' n p := Pair.ext (SubNegMonoid.zsmul_neg' n p.fst) (SubNegMonoid.zsmul_neg' n p.snd)
  neg_add_cancel p := Pair.ext (neg_add_cancel p.fst) (neg_add_cancel p.snd)
  add_comm p q := Pair.ext (add_comm p.fst q.fst) (add_comm p.snd q.snd)

private instance {R : Type 0} [Ring R] {M : Type 0} [AddCommGroup M] [Module R M] : Module (Mat2 R) (Pair M) where
  smul A p := ⟨A.a11 • p.fst + A.a12 • p.snd, A.a21 • p.fst + A.a22 • p.snd⟩
  one_smul p := by
    cases p with
    | mk x y =>
      apply Pair.ext
      · change (1 : R) • x + (0 : R) • y = x; rw [one_smul, zero_smul, add_zero]
      · change (0 : R) • x + (1 : R) • y = y; rw [zero_smul, one_smul, zero_add]
  mul_smul A B p := by
    cases A with
    | mk a11 a12 a21 a22 =>
      cases B with
      | mk b11 b12 b21 b22 =>
        cases p with
        | mk x y =>
          apply Pair.ext
          · change (a11 * b11 + a12 * b21) • x + (a11 * b12 + a12 * b22) • y =
              a11 • (b11 • x + b12 • y) + a12 • (b21 • x + b22 • y)
            simp only [add_smul, smul_add, mul_smul, add_assoc]
            exact congrArg (a11 • b11 • x + ·) (add_left_comm _ _ _)
          · change (a21 * b11 + a22 * b21) • x + (a21 * b12 + a22 * b22) • y =
              a21 • (b11 • x + b12 • y) + a22 • (b21 • x + b22 • y)
            simp only [add_smul, smul_add, mul_smul, add_assoc]
            exact congrArg (a21 • b11 • x + ·) (add_left_comm _ _ _)
  smul_zero A := by
    apply Pair.ext
    · change A.a11 • (0 : M) + A.a12 • (0 : M) = 0
      rw [smul_zero, smul_zero, add_zero]
    · change A.a21 • (0 : M) + A.a22 • (0 : M) = 0
      rw [smul_zero, smul_zero, add_zero]
  smul_add A p q := by
    cases p with
    | mk x₁ y₁ =>
      cases q with
      | mk x₂ y₂ =>
        apply Pair.ext
        · change A.a11 • (x₁ + x₂) + A.a12 • (y₁ + y₂) =
            (A.a11 • x₁ + A.a12 • y₁) + (A.a11 • x₂ + A.a12 • y₂)
          simp only [smul_add, add_assoc]
          exact congrArg (A.a11 • x₁ + ·) (add_left_comm _ _ _)
        · change A.a21 • (x₁ + x₂) + A.a22 • (y₁ + y₂) =
            (A.a21 • x₁ + A.a22 • y₁) + (A.a21 • x₂ + A.a22 • y₂)
          simp only [smul_add, add_assoc]
          exact congrArg (A.a21 • x₁ + ·) (add_left_comm _ _ _)
  add_smul A B p := by
    cases p with
    | mk x y =>
      apply Pair.ext
      · change (A.a11 + B.a11) • x + (A.a12 + B.a12) • y =
          (A.a11 • x + A.a12 • y) + (B.a11 • x + B.a12 • y)
        simp only [add_smul, add_assoc]
        exact congrArg (A.a11 • x + ·) (add_left_comm _ _ _)
      · change (A.a21 + B.a21) • x + (A.a22 + B.a22) • y =
          (A.a21 • x + A.a22 • y) + (B.a21 • x + B.a22 • y)
        simp only [add_smul, add_assoc]
        exact congrArg (A.a21 • x + ·) (add_left_comm _ _ _)
  zero_smul p := by
    cases p with
    | mk x y =>
      apply Pair.ext
      · change (0 : R) • x + (0 : R) • y = 0; rw [zero_smul, zero_smul, add_zero]
      · change (0 : R) • x + (0 : R) • y = 0; rw [zero_smul, zero_smul, add_zero]

private abbrev moritaToFun {R : Type 0} [Ring R] (M : LeftModule R) : LeftModule (Mat2 R) where
  carrier := Pair M.carrier
  add := inferInstance
  mod := inferInstance

private structure InvSub {R : Type 0} [Ring R] (N : LeftModule (Mat2 R)) where
  val : N.carrier
  prop : e11 R • val = val

private lemma InvSub.ext {R : Type 0} [Ring R] {N : LeftModule (Mat2 R)} {x y : InvSub N}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance {R : Type 0} [Ring R] (N : LeftModule (Mat2 R)) : AddCommGroup (InvSub N) where
  zero := ⟨0, smul_zero (e11 R)⟩
  add x y := ⟨x.val + y.val, by rw [smul_add, x.prop, y.prop]⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.prop]⟩
  sub x y := ⟨x.val + -y.val, by rw [smul_add, smul_neg, x.prop, y.prop]⟩
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  sub_eq_add_neg _ _ := rfl
  add_assoc a b c := InvSub.ext (add_assoc a.val b.val c.val)
  zero_add a := InvSub.ext (zero_add a.val)
  add_zero a := InvSub.ext (add_zero a.val)
  nsmul_zero a := InvSub.ext (zero_nsmul a.val)
  nsmul_succ n a := InvSub.ext (succ_nsmul a.val n)
  zsmul_zero' a := InvSub.ext (zero_zsmul a.val)
  zsmul_succ' n a := InvSub.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := InvSub.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := InvSub.ext (neg_add_cancel a.val)
  add_comm a b := InvSub.ext (add_comm a.val b.val)

private instance {R : Type 0} [Ring R] (N : LeftModule (Mat2 R)) : Module R (InvSub N) where
  smul r x := ⟨diag1 r • x.val, by rw [← mul_smul, e11_mul_diag1]⟩
  one_smul x := InvSub.ext x.prop
  mul_smul r s x := InvSub.ext (by
    change diag1 (r * s) • x.val = diag1 r • (diag1 s • x.val)
    rw [← mul_smul, diag1_mul_diag1])
  smul_zero r := InvSub.ext (smul_zero (diag1 r))
  smul_add r x y := InvSub.ext (smul_add (diag1 r) x.val y.val)
  add_smul r s x := InvSub.ext (by
    change diag1 (r + s) • x.val = diag1 r • x.val + diag1 s • x.val
    have hd : diag1 (r + s) = diag1 r + diag1 s := by
      change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
      congr 1 <;> exact (add_zero 0).symm
    rw [hd, add_smul])
  zero_smul x := InvSub.ext (by
    change (0 : Mat2 R) • x.val = 0
    exact zero_smul (Mat2 R) x.val)

private abbrev moritaInvFun {R : Type 0} [Ring R] (N : LeftModule (Mat2 R)) : LeftModule R where
  carrier := InvSub N
  add := inferInstance
  mod := inferInstance

private def moritaMap {R : Type 0} [Ring R] {M N : LeftModule R} :
    (M.carrier →ₗ[R] N.carrier) →+
      ((moritaToFun M).carrier →ₗ[Mat2 R] (moritaToFun N).carrier) where
  toFun f := {
    toFun := fun p => ⟨f p.fst, f p.snd⟩
    map_add' := fun p q => Pair.ext (map_add f p.fst q.fst) (map_add f p.snd q.snd)
    map_smul' := fun A p => Pair.ext
      (by
        change f (A.a11 • p.fst + A.a12 • p.snd) = A.a11 • f p.fst + A.a12 • f p.snd
        rw [map_add, map_smul, map_smul])
      (by
        change f (A.a21 • p.fst + A.a22 • p.snd) = A.a21 • f p.fst + A.a22 • f p.snd
        rw [map_add, map_smul, map_smul])
  }
  map_zero' := rfl
  map_add' _ _ := rfl

private def moritaInvMap {R : Type 0} [Ring R] {M N : LeftModule (Mat2 R)} :
    (M.carrier →ₗ[Mat2 R] N.carrier) →+
      ((moritaInvFun M).carrier →ₗ[R] (moritaInvFun N).carrier) where
  toFun g := {
    toFun := fun x => ⟨g x.val, by rw [← map_smul, x.prop]⟩
    map_add' := fun x y => InvSub.ext (map_add g x.val y.val)
    map_smul' := fun r x => InvSub.ext (map_smul g (diag1 r) x.val)
  }
  map_zero' := by apply LinearMap.ext; intro x; exact InvSub.ext rfl
  map_add' g₁ g₂ := by apply LinearMap.ext; intro x; exact InvSub.ext rfl

private def moritaUnit {R : Type 0} [Ring R] (M : LeftModule R) :
    ModIso (moritaInvFun (moritaToFun M)) M where
  toFun := {
    toFun := fun x => x.val.fst
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => by
      change r • x.val.fst + (0 : R) • x.val.snd = r • x.val.fst
      rw [zero_smul, add_zero]
  }
  invFun := {
    toFun := fun m => ⟨⟨m, 0⟩, Pair.ext
      (by change (1 : R) • m + (0 : R) • (0 : M.carrier) = m; rw [one_smul, zero_smul, add_zero])
      (by change (0 : R) • m + (0 : R) • (0 : M.carrier) = 0; rw [zero_smul, zero_smul, add_zero])⟩
    map_add' := fun _ _ => InvSub.ext (Pair.ext rfl (add_zero (0 : M.carrier)).symm)
    map_smul' := fun r m => InvSub.ext (Pair.ext
      (by change r • m = r • m + (0 : R) • (0 : M.carrier); rw [zero_smul, add_zero])
      (by change (0 : M.carrier) = (0 : R) • m + (0 : R) • (0 : M.carrier); rw [zero_smul, zero_smul, add_zero]))
  }
  left_inv x := by
    apply InvSub.ext
    have hx := x.prop
    apply Pair.ext
    · rfl
    · have h2 := congrArg Pair.snd hx
      change (0 : R) • x.val.fst + (0 : R) • x.val.snd = x.val.snd at h2
      rw [zero_smul, zero_smul, add_zero] at h2
      exact h2
  right_inv _ := rfl

private def moritaCounit {R : Type 0} [Ring R] (N : LeftModule (Mat2 R)) :
    ModIso (moritaToFun (moritaInvFun N)) N where
  toFun := {
    toFun := fun p => p.fst.val + e21 R • p.snd.val
    map_add' := fun p q => by
      change (p.fst.val + q.fst.val) + e21 R • (p.snd.val + q.snd.val) =
        (p.fst.val + e21 R • p.snd.val) + (q.fst.val + e21 R • q.snd.val)
      rw [smul_add, add_assoc, add_assoc]
      exact congrArg (p.fst.val + ·) (add_left_comm _ _ _)
    map_smul' := fun A p => by
      change (diag1 A.a11 • p.fst.val + diag1 A.a12 • p.snd.val) +
          e21 R • (diag1 A.a21 • p.fst.val + diag1 A.a22 • p.snd.val) =
        A • (p.fst.val + e21 R • p.snd.val)
      have h1 : A • p.fst.val = diag1 A.a11 • p.fst.val + e21 R • (diag1 A.a21 • p.fst.val) := by
        calc A • p.fst.val = A • (e11 R • p.fst.val) := by rw [p.fst.prop]
          _ = (A * e11 R) • p.fst.val := by rw [mul_smul]
          _ = (diag1 A.a11 + e21 R * diag1 A.a21) • p.fst.val := by rw [mul_e11_decomp]
          _ = diag1 A.a11 • p.fst.val + e21 R • (diag1 A.a21 • p.fst.val) := by rw [add_smul, mul_smul]
      have h2 : A • (e21 R • p.snd.val) =
          diag1 A.a12 • p.snd.val + e21 R • (diag1 A.a22 • p.snd.val) := by
        calc A • (e21 R • p.snd.val) = (A * e21 R) • p.snd.val := by rw [mul_smul]
          _ = (diag1 A.a12 + e21 R * diag1 A.a22) • p.snd.val := by rw [mul_e21_decomp]
          _ = diag1 A.a12 • p.snd.val + e21 R • (diag1 A.a22 • p.snd.val) := by rw [add_smul, mul_smul]
      rw [smul_add, smul_add, h1, h2, add_assoc, add_assoc]
      exact congrArg (diag1 A.a11 • p.fst.val + ·) (add_left_comm _ _ _)
  }
  invFun := {
    toFun := fun n =>
      ⟨⟨e11 R • n, by rw [← mul_smul, e11_mul_e11]⟩,
       ⟨e12 R • n, by rw [← mul_smul, e11_mul_e12]⟩⟩
    map_add' := fun n₁ n₂ => Pair.ext
      (InvSub.ext (smul_add (e11 R) n₁ n₂))
      (InvSub.ext (smul_add (e12 R) n₁ n₂))
    map_smul' := fun A n => by
      refine Pair.ext (InvSub.ext ?_) (InvSub.ext ?_)
      · change e11 R • (A • n) = diag1 A.a11 • (e11 R • n) + diag1 A.a12 • (e12 R • n)
        rw [← mul_smul, ← mul_smul, ← mul_smul, ← add_smul]
        congr 1
        cases A with
        | mk a11 a12 a21 a22 =>
          change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
          congr 1
          · change 1 * a11 + 0 * a21 = (a11 * 1 + 0 * 0) + (a12 * 0 + 0 * 0)
            simp only [one_mul, zero_mul, mul_one, mul_zero, add_zero]
          · change 1 * a12 + 0 * a22 = (a11 * 0 + 0 * 0) + (a12 * 1 + 0 * 0)
            simp only [one_mul, zero_mul, mul_zero, mul_one, add_zero, zero_add]
          · change 0 * a11 + 0 * a21 = (0 * 1 + 0 * 0) + (0 * 0 + 0 * 0)
            simp only [zero_mul, add_zero]
          · change 0 * a12 + 0 * a22 = (0 * 0 + 0 * 0) + (0 * 1 + 0 * 0)
            simp only [zero_mul, add_zero]
      · change e12 R • (A • n) = diag1 A.a21 • (e11 R • n) + diag1 A.a22 • (e12 R • n)
        rw [← mul_smul, ← mul_smul, ← mul_smul, ← add_smul]
        congr 1
        cases A with
        | mk a11 a12 a21 a22 =>
          change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
          congr 1
          · change 0 * a11 + 1 * a21 = (a21 * 1 + 0 * 0) + (a22 * 0 + 0 * 0)
            simp only [zero_mul, one_mul, mul_one, mul_zero, zero_add, add_zero]
          · change 0 * a12 + 1 * a22 = (a21 * 0 + 0 * 0) + (a22 * 1 + 0 * 0)
            simp only [zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero]
          · change 0 * a11 + 0 * a21 = (0 * 1 + 0 * 0) + (0 * 0 + 0 * 0)
            simp only [zero_mul, add_zero]
          · change 0 * a12 + 0 * a22 = (0 * 0 + 0 * 0) + (0 * 1 + 0 * 0)
            simp only [zero_mul, add_zero]
  }
  left_inv p := by
    cases p with
    | mk x y =>
      refine Pair.ext (InvSub.ext ?_) (InvSub.ext ?_)
      · change e11 R • (x.val + e21 R • y.val) = x.val
        rw [smul_add, x.prop, ← mul_smul, e11_mul_e21, zero_smul, add_zero]
      · change e12 R • (x.val + e21 R • y.val) = y.val
        rw [smul_add, ← x.prop, ← mul_smul, e12_mul_e11, zero_smul, zero_add,
          ← mul_smul, e12_mul_e21, y.prop]
  right_inv n := by
    change e11 R • n + e21 R • (e12 R • n) = n
    rw [← mul_smul, ← add_smul, e11_add_e21_mul_e12, one_smul]

private def moritaEquiv (R : Type 0) [Ring R] : ModEquiv R (Mat2 R) where
  toFun := moritaToFun
  invFun := moritaInvFun
  map := moritaMap
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  invMap := moritaInvMap
  invMap_id _ _ := rfl
  invMap_comp _ _ _ := rfl
  unit := moritaUnit
  unit_nat _ _ := rfl
  counit := moritaCounit
  counit_nat g p := by
    change g p.fst.val + e21 R • g p.snd.val = g (p.fst.val + e21 R • p.snd.val)
    rw [map_add, map_smul]

private lemma commRing_not_iso_mat2 (R : Type 0) [CommRing R] [Nontrivial R] :
    IsEmpty (R ≃+* Mat2 R) := by
  refine ⟨fun e => ?_⟩
  have hcomm : e11 R * e12 R = e12 R * e11 R := by
    have h1 : e (e.symm (e11 R) * e.symm (e12 R)) = e11 R * e12 R := by
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
    have h2 : e (e.symm (e12 R) * e.symm (e11 R)) = e12 R * e11 R := by
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
    rw [← h1, ← h2, mul_comm]
  rw [e11_mul_e12, e12_mul_e11] at hcomm
  have h10 : (1 : R) = 0 := congrArg Mat2.a12 hcomm
  exact one_ne_zero h10

/-! ### Part 3: Pointed reconstruction from `(R-Mod, R)` -/

private lemma invMap_injective {R S : Type 0} [Ring R] [Ring S] (E : ModEquiv R S)
    {M N : LeftModule S} {g₁ g₂ : M.carrier →ₗ[S] N.carrier}
    (h : E.invMap g₁ = E.invMap g₂) : g₁ = g₂ := by
  apply LinearMap.ext
  intro x
  have h1 := E.counit_nat g₁ ((E.counit M).invFun x)
  have h2 := E.counit_nat g₂ ((E.counit M).invFun x)
  rw [(E.counit M).right_inv] at h1 h2
  rw [← h1, ← h2, h]

private def pointedRingEquiv {R S : Type 0} [Ring R] [Ring S] (E : ModEquiv R S)
    (φ : ModIso (E.toFun (regularMod R)) (regularMod S)) : R ≃+* S where
  toFun r := φ.toFun (E.map (rightMul R r) (φ.invFun (1 : S)))
  invFun s := (E.unit (regularMod R)).toFun
    (E.invMap (φ.invFun.comp ((rightMul S s).comp φ.toFun))
      ((E.unit (regularMod R)).invFun (1 : R)))
  left_inv r := by
    let g : (regularMod S).carrier →ₗ[S] (regularMod S).carrier :=
      φ.toFun.comp ((E.map (rightMul R r)).comp φ.invFun)
    have hg : g = rightMul S (g (1 : S)) := linearMap_eq_rightMul g
    have hk : φ.invFun.comp ((rightMul S (g (1 : S))).comp φ.toFun) = E.map (rightMul R r) := by
      rw [← hg]
      apply LinearMap.ext
      intro x
      change φ.invFun (φ.toFun (E.map (rightMul R r) (φ.invFun (φ.toFun x)))) =
        E.map (rightMul R r) x
      rw [φ.left_inv, φ.left_inv]
    change (E.unit (regularMod R)).toFun
      (E.invMap (φ.invFun.comp ((rightMul S (g (1 : S))).comp φ.toFun))
        ((E.unit (regularMod R)).invFun (1 : R))) = r
    rw [hk, E.unit_nat, (E.unit (regularMod R)).right_inv]
    exact one_mul r
  right_inv s := by
    let k : (E.toFun (regularMod R)).carrier →ₗ[S] (E.toFun (regularMod R)).carrier :=
      φ.invFun.comp ((rightMul S s).comp φ.toFun)
    let h : (regularMod R).carrier →ₗ[R] (regularMod R).carrier :=
      (E.unit (regularMod R)).toFun.comp ((E.invMap k).comp (E.unit (regularMod R)).invFun)
    have hh : h = rightMul R (h (1 : R)) := linearMap_eq_rightMul h
    have hEq : E.map h = k := by
      apply invMap_injective E
      apply LinearMap.ext
      intro x
      have hu := E.unit_nat h x
      have hu' : E.invMap (E.map h) x =
          (E.unit (regularMod R)).invFun (h ((E.unit (regularMod R)).toFun x)) := by
        rw [← hu, (E.unit (regularMod R)).left_inv]
      rw [hu']
      change (E.unit (regularMod R)).invFun ((E.unit (regularMod R)).toFun
        (E.invMap k ((E.unit (regularMod R)).invFun ((E.unit (regularMod R)).toFun x)))) =
        E.invMap k x
      rw [(E.unit (regularMod R)).left_inv, (E.unit (regularMod R)).left_inv]
    change φ.toFun (E.map (rightMul R (h (1 : R))) (φ.invFun (1 : S))) = s
    rw [← hh, hEq]
    change φ.toFun (φ.invFun (φ.toFun (φ.invFun (1 : S)) * s)) = s
    rw [φ.right_inv, φ.right_inv, one_mul]
  map_mul' r₁ r₂ := by
    have hcomp : rightMul R (r₁ * r₂) = (rightMul R r₂).comp (rightMul R r₁) := by
      apply LinearMap.ext
      intro x
      exact (mul_assoc x r₁ r₂).symm
    let g₂ : (regularMod S).carrier →ₗ[S] (regularMod S).carrier :=
      φ.toFun.comp ((E.map (rightMul R r₂)).comp φ.invFun)
    have hg₂ := linearMap_eq_rightMul g₂
    have hval := congrArg (fun f : (regularMod S).carrier →ₗ[S] (regularMod S).carrier =>
      f (φ.toFun (E.map (rightMul R r₁) (φ.invFun (1 : S))))) hg₂
    change φ.toFun (E.map (rightMul R r₂) (φ.invFun
        (φ.toFun (E.map (rightMul R r₁) (φ.invFun (1 : S)))))) =
      φ.toFun (E.map (rightMul R r₁) (φ.invFun (1 : S))) *
      φ.toFun (E.map (rightMul R r₂) (φ.invFun (1 : S))) at hval
    rw [φ.left_inv, ← E.map_comp, ← hcomp] at hval
    exact hval
  map_add' r₁ r₂ := by
    have hadd : rightMul R (r₁ + r₂) = rightMul R r₁ + rightMul R r₂ := by
      apply LinearMap.ext
      intro x
      exact mul_add x r₁ r₂
    rw [hadd, map_add, LinearMap.add_apply, map_add]

/-! ### Part 4: `End(U_R) ≅ R` and forgetful-functor reconstruction -/

private def ringToEndForget (R : Type 0) [Ring R] (r : R) : EndForget R where
  app _ := {
    toFun := fun m => r • m
    map_zero' := smul_zero r
    map_add' := fun x y => smul_add r x y
  }
  naturality f m := (map_smul f r m).symm

private lemma endForgetToRing_left_inv (R : Type 0) [Ring R] (η : EndForget R) :
    ringToEndForget R (endForgetToRing R η) = η := by
  cases η with
  | mk appH natH =>
    change EndForget.mk _ _ = EndForget.mk _ _
    congr 1
    funext M
    apply AddMonoidHom.ext
    intro m
    have hnat := natH (M := regularMod R) (N := M) (scalarMap M m) (1 : R)
    change appH M ((1 : R) • m) = appH (regularMod R) (1 : R) • m at hnat
    rw [one_smul] at hnat
    exact hnat.symm

private lemma endForgetToRing_right_inv (R : Type 0) [Ring R] (r : R) :
    endForgetToRing R (ringToEndForget R r) = r :=
  mul_one r

private lemma endForgetToRing_bijective (R : Type 0) [Ring R] :
    Function.Bijective (endForgetToRing R) := by
  refine ⟨fun η₁ η₂ h => ?_, fun r => ⟨ringToEndForget R r, endForgetToRing_right_inv R r⟩⟩
  rw [← endForgetToRing_left_inv R η₁, ← endForgetToRing_left_inv R η₂, h]

private def endForgetEquivRing (R : Type 0) [Ring R] : EndForget R ≃+* R where
  toFun := endForgetToRing R
  invFun := ringToEndForget R
  left_inv := endForgetToRing_left_inv R
  right_inv := endForgetToRing_right_inv R
  map_mul' := (endForgetToRing R).map_mul
  map_add' := (endForgetToRing R).map_add

private def forgetInvIso {R S : Type 0} [Ring R] [Ring S] (F : ForgetEquiv R S)
    (N : LeftModule S) : (F.toEquiv.invFun N).carrier ≃+ N.carrier where
  toFun x := (F.toEquiv.counit N).toFun ((F.iso (F.toEquiv.invFun N)).symm x)
  invFun y := F.iso (F.toEquiv.invFun N) ((F.toEquiv.counit N).invFun y)
  left_inv x := by
    dsimp only
    rw [(F.toEquiv.counit N).left_inv, (F.iso (F.toEquiv.invFun N)).apply_symm_apply]
  right_inv y := by
    dsimp only
    rw [(F.iso (F.toEquiv.invFun N)).symm_apply_apply, (F.toEquiv.counit N).right_inv]
  map_add' x₁ x₂ := by rw [map_add, map_add]

private lemma forgetInvIso_nat {R S : Type 0} [Ring R] [Ring S] (F : ForgetEquiv R S)
    {M N : LeftModule S} (g : M.carrier →ₗ[S] N.carrier) (x : (F.toEquiv.invFun M).carrier) :
    forgetInvIso F N (F.toEquiv.invMap g x) = g (forgetInvIso F M x) := by
  change (F.toEquiv.counit N).toFun ((F.iso (F.toEquiv.invFun N)).symm (F.toEquiv.invMap g x)) =
    g ((F.toEquiv.counit M).toFun ((F.iso (F.toEquiv.invFun M)).symm x))
  have h1 : (F.iso (F.toEquiv.invFun N)).symm (F.toEquiv.invMap g x) =
      F.toEquiv.map (F.toEquiv.invMap g) ((F.iso (F.toEquiv.invFun M)).symm x) := by
    have hiso := F.iso_nat (F.toEquiv.invMap g) ((F.iso (F.toEquiv.invFun M)).symm x)
    rw [(F.iso (F.toEquiv.invFun M)).apply_symm_apply] at hiso
    rw [← hiso, (F.iso (F.toEquiv.invFun N)).symm_apply_apply]
  rw [h1, F.toEquiv.counit_nat]

private def endForgetTransport {R S : Type 0} [Ring R] [Ring S] (F : ForgetEquiv R S)
    (η : EndForget R) : EndForget S where
  app N := (forgetInvIso F N).toAddMonoidHom.comp
    ((η.app (F.toEquiv.invFun N)).comp (forgetInvIso F N).symm.toAddMonoidHom)
  naturality {M N} g m := by
    change forgetInvIso F N (η.app (F.toEquiv.invFun N) ((forgetInvIso F N).symm (g m))) =
      g (forgetInvIso F M (η.app (F.toEquiv.invFun M) ((forgetInvIso F M).symm m)))
    have h1 : (forgetInvIso F N).symm (g m) =
        F.toEquiv.invMap g ((forgetInvIso F M).symm m) := by
      have hnat := forgetInvIso_nat F g ((forgetInvIso F M).symm m)
      rw [(forgetInvIso F M).apply_symm_apply] at hnat
      rw [← hnat, (forgetInvIso F N).symm_apply_apply]
    rw [h1, η.naturality (F.toEquiv.invMap g), forgetInvIso_nat]

private def endForgetTransportInv {R S : Type 0} [Ring R] [Ring S] (F : ForgetEquiv R S)
    (θ : EndForget S) : EndForget R where
  app M := (F.iso M).toAddMonoidHom.comp
    ((θ.app (F.toEquiv.toFun M)).comp (F.iso M).symm.toAddMonoidHom)
  naturality {M N} f m := by
    change F.iso N (θ.app (F.toEquiv.toFun N) ((F.iso N).symm (f m))) =
      f (F.iso M (θ.app (F.toEquiv.toFun M) ((F.iso M).symm m)))
    have h1 : (F.iso N).symm (f m) = F.toEquiv.map f ((F.iso M).symm m) := by
      have hiso := F.iso_nat f ((F.iso M).symm m)
      rw [(F.iso M).apply_symm_apply] at hiso
      rw [← hiso, (F.iso N).symm_apply_apply]
    rw [h1, θ.naturality (F.toEquiv.map f), F.iso_nat]

private def endForgetEquivOfForgetEquiv {R S : Type 0} [Ring R] [Ring S] (F : ForgetEquiv R S) :
    EndForget R ≃+* EndForget S where
  toFun := endForgetTransport F
  invFun := endForgetTransportInv F
  left_inv η := by
    cases η with
    | mk appH natH =>
      change EndForget.mk _ _ = EndForget.mk _ _
      congr 1
      funext M
      apply AddMonoidHom.ext
      intro m
      let E := F.toEquiv
      let y : (E.toFun M).carrier := (F.iso M).symm m
      let g : (E.toFun M).carrier →ₗ[S] (E.toFun M).carrier :=
        (E.map (E.unit M).toFun).comp (E.counit (E.toFun M)).invFun
      let x : (E.toFun M).carrier :=
        (E.counit (E.toFun M)).toFun (E.map (E.unit M).invFun y)
      have hgx : g x = y := by
        change E.map (E.unit M).toFun ((E.counit (E.toFun M)).invFun
          ((E.counit (E.toFun M)).toFun (E.map (E.unit M).invFun y))) = y
        rw [(E.counit (E.toFun M)).left_inv, ← E.map_comp]
        have hid : (E.unit M).toFun.comp (E.unit M).invFun = LinearMap.id := by
          apply LinearMap.ext; intro z; exact (E.unit M).right_inv z
        rw [hid, E.map_id]
      have hstep : (endForgetTransport F ⟨appH, natH⟩).app (E.toFun M) y =
          E.map (E.unit M).toFun ((F.iso (E.invFun (E.toFun M))).symm
            (appH (E.invFun (E.toFun M))
              (F.iso (E.invFun (E.toFun M)) (E.map (E.unit M).invFun y)))) := by
        calc (endForgetTransport F ⟨appH, natH⟩).app (E.toFun M) y
            = (endForgetTransport F ⟨appH, natH⟩).app (E.toFun M) (g x) := by rw [hgx]
          _ = g ((endForgetTransport F ⟨appH, natH⟩).app (E.toFun M) x) :=
              (endForgetTransport F ⟨appH, natH⟩).naturality g x
          _ = E.map (E.unit M).toFun ((F.iso (E.invFun (E.toFun M))).symm
                (appH (E.invFun (E.toFun M))
                  (F.iso (E.invFun (E.toFun M)) (E.map (E.unit M).invFun y)))) := by
              change E.map (E.unit M).toFun ((E.counit (E.toFun M)).invFun
                ((E.counit (E.toFun M)).toFun ((F.iso (E.invFun (E.toFun M))).symm
                  (appH (E.invFun (E.toFun M)) (F.iso (E.invFun (E.toFun M))
                    ((E.counit (E.toFun M)).invFun
                      ((E.counit (E.toFun M)).toFun (E.map (E.unit M).invFun y)))))))) = _
              rw [(E.counit (E.toFun M)).left_inv, (E.counit (E.toFun M)).left_inv]
      change F.iso M ((endForgetTransport F ⟨appH, natH⟩).app (E.toFun M) y) = appH M m
      rw [hstep, F.iso_nat, (F.iso (E.invFun (E.toFun M))).apply_symm_apply,
        F.iso_nat, ← natH (E.unit M).toFun, (E.unit M).right_inv, (F.iso M).apply_symm_apply]
  right_inv θ := by
    cases θ with
    | mk appH natH =>
      change EndForget.mk _ _ = EndForget.mk _ _
      congr 1
      funext N
      apply AddMonoidHom.ext
      intro n
      change (F.toEquiv.counit N).toFun ((F.iso (F.toEquiv.invFun N)).symm
        (F.iso (F.toEquiv.invFun N) (appH (F.toEquiv.toFun (F.toEquiv.invFun N))
          ((F.iso (F.toEquiv.invFun N)).symm (F.iso (F.toEquiv.invFun N)
            ((F.toEquiv.counit N).invFun n)))))) = appH N n
      rw [(F.iso (F.toEquiv.invFun N)).symm_apply_apply,
        (F.iso (F.toEquiv.invFun N)).symm_apply_apply,
        ← natH (F.toEquiv.counit N).toFun, (F.toEquiv.counit N).right_inv]
  map_mul' η₁ η₂ := by
    change EndForget.mk _ _ = EndForget.mk _ _
    congr 1
    funext N
    apply AddMonoidHom.ext
    intro n
    change forgetInvIso F N (η₁.app (F.toEquiv.invFun N)
        (η₂.app (F.toEquiv.invFun N) ((forgetInvIso F N).symm n))) =
      forgetInvIso F N (η₁.app (F.toEquiv.invFun N) ((forgetInvIso F N).symm
        (forgetInvIso F N (η₂.app (F.toEquiv.invFun N) ((forgetInvIso F N).symm n)))))
    rw [(forgetInvIso F N).symm_apply_apply]
  map_add' η₁ η₂ := by
    change EndForget.mk _ _ = EndForget.mk _ _
    congr 1
    funext N
    apply AddMonoidHom.ext
    intro n
    change forgetInvIso F N (η₁.app (F.toEquiv.invFun N) ((forgetInvIso F N).symm n) +
        η₂.app (F.toEquiv.invFun N) ((forgetInvIso F N).symm n)) =
      forgetInvIso F N (η₁.app (F.toEquiv.invFun N) ((forgetInvIso F N).symm n)) +
      forgetInvIso F N (η₂.app (F.toEquiv.invFun N) ((forgetInvIso F N).symm n))
    rw [map_add]

private lemma forget_reconstruction (R S : Type 0) [Ring R] [Ring S] :
    Nonempty (ForgetEquiv R S) → Nonempty (R ≃+* S) := by
  rintro ⟨F⟩
  exact ⟨((endForgetEquivRing R).symm.trans (endForgetEquivOfForgetEquiv F)).trans
    (endForgetEquivRing S)⟩

end OMA.P_mo_153528

theorem OMA.solution : type_of% @OMA.S_mo_153528.main :=
  ⟨OMA.P_mo_153528.endIdToCenter_bijective,
   OMA.P_mo_153528.comm_reconstruction,
   fun R _ => ⟨OMA.P_mo_153528.moritaEquiv R⟩,
   OMA.P_mo_153528.commRing_not_iso_mat2,
   fun _ _ _ _ E ⟨φ⟩ => ⟨OMA.P_mo_153528.pointedRingEquiv E φ⟩,
   OMA.P_mo_153528.endForgetToRing_bijective,
   OMA.P_mo_153528.forget_reconstruction⟩
