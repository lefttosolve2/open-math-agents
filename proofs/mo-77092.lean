import OMAStatements.S_mo_77092

open OMA.S_mo_77092
open scoped TensorProduct

section Proof

private lemma coeff_one_mul (a b : DeformRing) :
    PowerSeries.coeff 1 (a * b) =
      PowerSeries.constantCoeff a * PowerSeries.coeff 1 b +
        PowerSeries.coeff 1 a * PowerSeries.constantCoeff b := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  rw [show Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} by decide]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private lemma constantCoeff_unit_inv (u : DeformRingˣ)
    (h0 : PowerSeries.constantCoeff (u : DeformRing) = 1) :
    PowerSeries.constantCoeff ((u⁻¹ : DeformRingˣ) : DeformRing) = 1 := by
  have h := congrArg PowerSeries.constantCoeff u.mul_inv
  simp only [map_mul, map_one, h0, one_mul] at h
  exact h

private lemma coeff_one_unit_inv (u : DeformRingˣ)
    (h0 : PowerSeries.constantCoeff (u : DeformRing) = 1) :
    PowerSeries.coeff 1 ((u⁻¹ : DeformRingˣ) : DeformRing) =
      -PowerSeries.coeff 1 (u : DeformRing) := by
  have h := congrArg (PowerSeries.coeff 1) u.mul_inv
  rw [coeff_one_mul, h0, constantCoeff_unit_inv u h0, PowerSeries.coeff_one] at h
  simp only [one_ne_zero, ↓reduceIte, one_mul, mul_one] at h
  linarith

private lemma coeff_one_sq (u : DeformRingˣ)
    (h0 : PowerSeries.constantCoeff (u : DeformRing) = 1) :
    PowerSeries.coeff 1 ((u : DeformRing) ^ 2) = 2 * PowerSeries.coeff 1 (u : DeformRing) := by
  rw [sq, coeff_one_mul, h0]
  ring

private lemma coeff_one_inv_sq (u : DeformRingˣ)
    (h0 : PowerSeries.constantCoeff (u : DeformRing) = 1) :
    PowerSeries.coeff 1 (((u⁻¹ : DeformRingˣ) : DeformRing) ^ 2) =
      -(2 * PowerSeries.coeff 1 (u : DeformRing)) := by
  have hi0 := constantCoeff_unit_inv u h0
  rw [sq, coeff_one_mul, hi0, coeff_one_unit_inv u h0]
  ring

/-! ### 1. Classical relations and existence of `ψ : UAffSl2 →ₐ[ℚ] UAffSl2` -/

private lemma clRel_eq {x y : FreeAlgebra ℚ AffGen} (h : ClRel x y) :
    RingQuot.mkAlgHom ℚ ClRel x = RingQuot.mkAlgHom ℚ ClRel y :=
  RingQuot.mkAlgHom_rel ℚ h

private lemma cl_ef (k m : ℤ) :
    clGen (.loop k 0) * clGen (.loop m 1) - clGen (.loop m 1) * clGen (.loop k 0) =
      clGen (.loop (k + m) 2) + if k + m = 0 then (k : ℚ) • clGen .central else 0 := by
  have h := clRel_eq (ClRel.ef k m)
  simp only [algComm, map_sub, map_mul, map_add] at h
  change clGen (.loop k 0) * clGen (.loop m 1) - clGen (.loop m 1) * clGen (.loop k 0) =
    clGen (.loop (k + m) 2) + _ at h
  rw [h]
  split_ifs with hkm
  · simp [clGen]
  · simp

private lemma cl_he (k m : ℤ) :
    clGen (.loop k 2) * clGen (.loop m 0) - clGen (.loop m 0) * clGen (.loop k 2) =
      (2 : ℚ) • clGen (.loop (k + m) 0) := by
  have h := clRel_eq (ClRel.he k m)
  simp only [algComm, map_sub, map_mul, map_smul] at h
  exact h

private lemma cl_hf (k m : ℤ) :
    clGen (.loop k 2) * clGen (.loop m 1) - clGen (.loop m 1) * clGen (.loop k 2) =
      (-2 : ℚ) • clGen (.loop (k + m) 1) := by
  have h := clRel_eq (ClRel.hf k m)
  simp only [algComm, map_sub, map_mul, map_smul] at h
  exact h

private lemma cl_hh (k m : ℤ) :
    clGen (.loop k 2) * clGen (.loop m 2) - clGen (.loop m 2) * clGen (.loop k 2) =
      if k + m = 0 then (2 * k : ℚ) • clGen .central else 0 := by
  have h := clRel_eq (ClRel.hh k m)
  simp only [algComm, map_sub, map_mul] at h
  change clGen (.loop k 2) * clGen (.loop m 2) - clGen (.loop m 2) * clGen (.loop k 2) = _ at h
  rw [h]
  split_ifs with hkm
  · simp [clGen]
  · simp

private lemma cl_ee (k m : ℤ) :
    clGen (.loop k 0) * clGen (.loop m 0) - clGen (.loop m 0) * clGen (.loop k 0) = 0 := by
  have h := clRel_eq (ClRel.ee k m)
  simp only [algComm, map_sub, map_mul, map_zero] at h
  exact h

private lemma cl_ff (k m : ℤ) :
    clGen (.loop k 1) * clGen (.loop m 1) - clGen (.loop m 1) * clGen (.loop k 1) = 0 := by
  have h := clRel_eq (ClRel.ff k m)
  simp only [algComm, map_sub, map_mul, map_zero] at h
  exact h

private lemma cl_central_comm (g : AffGen) :
    clGen .central * clGen g = clGen g * clGen .central := by
  have h := clRel_eq (ClRel.central_comm g)
  simp only [algComm, map_sub, map_mul, map_zero] at h
  exact sub_eq_zero.mp h

private lemma cl_neg_smul (r : ℚ) (x : UAffSl2) : (-r) • x = -(r • x) := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ ClRel x
  rw [← map_smul, neg_smul, map_neg, map_smul]

private lemma cl_smul_sub (r : ℚ) (x y : UAffSl2) : r • (x - y) = r • x - r • y := by
  obtain ⟨wx, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ ClRel x
  obtain ⟨wy, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ ClRel y
  rw [← map_sub, ← map_smul, smul_sub, map_sub, map_smul, map_smul]

private lemma cl_smul_zero (r : ℚ) : r • (0 : UAffSl2) = 0 := by
  rw [← map_zero (RingQuot.mkAlgHom ℚ ClRel), ← map_smul, smul_zero, map_zero]

private lemma cl_mul_neg (x y : UAffSl2) : x * (-y) = -(x * y) := by
  obtain ⟨wx, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ ClRel x
  obtain ⟨wy, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ ClRel y
  rw [← map_neg, ← map_mul, mul_neg, map_neg, map_mul]

private lemma cl_neg_mul (x y : UAffSl2) : (-x) * y = -(x * y) := by
  obtain ⟨wx, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ ClRel x
  obtain ⟨wy, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ ClRel y
  rw [← map_neg, ← map_mul, neg_mul, map_neg, map_mul]

private def mkPhiMap (l : ℕ) (hl : 1 ≤ l) : UAffSl2 →ₐ[ℚ] UAffSl2 :=
  RingQuot.liftAlgHom ℚ
    ⟨FreeAlgebra.lift ℚ (phiGen l), by
      intro x y h
      have hlz : (l : ℤ) ≠ 0 := by omega
      cases h with
      | ef k m =>
        simp only [algComm, map_sub, map_mul, map_add, FreeAlgebra.lift_ι_apply, phiGen]
        rw [cl_ef (k * (l : ℤ)) (m * (l : ℤ))]
        have hkm : k * (l : ℤ) + m * (l : ℤ) = (k + m) * (l : ℤ) := by ring
        rw [hkm]
        by_cases h0 : k + m = 0
        · have h0' : (k + m) * (l : ℤ) = 0 := by rw [h0, zero_mul]
          rw [if_pos h0', if_pos h0]
          simp only [map_smul, FreeAlgebra.lift_ι_apply, phiGen, smul_smul]
          rw [show ((k * (l : ℤ) : ℤ) : ℚ) = (k : ℚ) * (l : ℚ) by push_cast; ring]
        · have h0' : (k + m) * (l : ℤ) ≠ 0 := mul_ne_zero h0 hlz
          rw [if_neg h0', if_neg h0, map_zero]
      | he k m =>
        simp only [algComm, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, phiGen]
        rw [cl_he (k * (l : ℤ)) (m * (l : ℤ))]
        have hkm : k * (l : ℤ) + m * (l : ℤ) = (k + m) * (l : ℤ) := by ring
        rw [hkm]
      | hf k m =>
        simp only [algComm, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, phiGen]
        rw [cl_hf (k * (l : ℤ)) (m * (l : ℤ))]
        have hkm : k * (l : ℤ) + m * (l : ℤ) = (k + m) * (l : ℤ) := by ring
        rw [hkm]
      | hh k m =>
        simp only [algComm, map_sub, map_mul, FreeAlgebra.lift_ι_apply, phiGen]
        rw [cl_hh (k * (l : ℤ)) (m * (l : ℤ))]
        have hkm : k * (l : ℤ) + m * (l : ℤ) = (k + m) * (l : ℤ) := by ring
        rw [hkm]
        by_cases h0 : k + m = 0
        · have h0' : (k + m) * (l : ℤ) = 0 := by rw [h0, zero_mul]
          rw [if_pos h0', if_pos h0]
          simp only [map_smul, FreeAlgebra.lift_ι_apply, phiGen, smul_smul]
          rw [show (2 * ((k * (l : ℤ) : ℤ) : ℚ)) = (2 * (k : ℚ)) * (l : ℚ) by push_cast; ring]
        · have h0' : (k + m) * (l : ℤ) ≠ 0 := mul_ne_zero h0 hlz
          rw [if_neg h0', if_neg h0, map_zero]
      | ee k m =>
        simp only [algComm, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply, phiGen]
        exact cl_ee (k * (l : ℤ)) (m * (l : ℤ))
      | ff k m =>
        simp only [algComm, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply, phiGen]
        exact cl_ff (k * (l : ℤ)) (m * (l : ℤ))
      | central_comm g =>
        simp only [algComm, map_sub, map_mul, map_zero, FreeAlgebra.lift_ι_apply, phiGen]
        cases g with
        | loop k b =>
          simp only [smul_mul_assoc, mul_smul_comm]
          rw [cl_central_comm (.loop (k * (l : ℤ)) b), sub_self]
        | central =>
          simp only [smul_mul_assoc, mul_smul_comm, sub_self]⟩

private lemma mkPhiMap_isPhiMap (l : ℕ) (hl : 1 ≤ l) : IsPhiMap l (mkPhiMap l hl) := by
  intro g
  simp [mkPhiMap, clGen]

/-! ### 2. Existence of `s : UqAffSl2 q →ₐ[ℚ] UAffSl2` with `IsSpec q s` -/

private def SpecWrap : Type := UAffSl2

private instance : Ring SpecWrap := inferInstanceAs (Ring UAffSl2)

private def toSpecWrap : UAffSl2 →+* SpecWrap := RingHom.id UAffSl2

private def fromSpecWrap : SpecWrap →+* UAffSl2 := RingHom.id UAffSl2

private noncomputable instance : Algebra DeformRing SpecWrap where
  algebraMap :=
    { toFun := fun r => toSpecWrap ((PowerSeries.constantCoeff r) • (1 : UAffSl2))
      map_one' := by
        show toSpecWrap ((PowerSeries.constantCoeff (1 : DeformRing)) • (1 : UAffSl2)) =
          toSpecWrap 1
        simp
      map_mul' := fun r s => by
        change (PowerSeries.constantCoeff (r * s)) • (1 : UAffSl2) =
          ((PowerSeries.constantCoeff r) • (1 : UAffSl2)) *
            ((PowerSeries.constantCoeff s) • (1 : UAffSl2))
        rw [map_mul, mul_smul, smul_mul_assoc, one_mul]
      map_zero' := by
        show toSpecWrap ((PowerSeries.constantCoeff (0 : DeformRing)) • (1 : UAffSl2)) =
          toSpecWrap 0
        simp
      map_add' := fun r s => by
        change (PowerSeries.constantCoeff (r + s)) • (1 : UAffSl2) =
          (PowerSeries.constantCoeff r) • (1 : UAffSl2) +
            (PowerSeries.constantCoeff s) • (1 : UAffSl2)
        rw [map_add, add_smul] }
  smul r x := toSpecWrap ((PowerSeries.constantCoeff r) • fromSpecWrap x)
  commutes' r x := by
    change ((PowerSeries.constantCoeff r) • (1 : UAffSl2)) * fromSpecWrap x =
      fromSpecWrap x * ((PowerSeries.constantCoeff r) • (1 : UAffSl2))
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  smul_def' r x := by
    change (PowerSeries.constantCoeff r) • fromSpecWrap x =
      ((PowerSeries.constantCoeff r) • (1 : UAffSl2)) * fromSpecWrap x
    rw [smul_mul_assoc, one_mul]

private lemma serre_three_eq_ad3 {A : Type*} [Ring A] [Algebra ℚ A] (a b : A) :
    serreExpr (3 : ℚ) a b =
      algComm (R := ℚ) a (algComm (R := ℚ) a (algComm (R := ℚ) a b)) := by
  simp only [serreExpr, algComm]
  have h3 : ∀ x : A, (3 : ℚ) • x = x + x + x := by
    intro x
    rw [show (3 : ℚ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [h3, h3]
  noncomm_ring

private noncomputable def mkSpecAlg (q : DeformRingˣ)
    (hq0 : PowerSeries.constantCoeff (q : DeformRing) = 1) :
    UqAffSl2 q →ₐ[DeformRing] SpecWrap :=
  let f : FreeAlgebra DeformRing QGen →ₐ[DeformRing] SpecWrap :=
    FreeAlgebra.lift DeformRing (fun g => toSpecWrap (specGen g))
  RingQuot.liftAlgHom DeformRing
    ⟨f, by
      have hi0 : PowerSeries.constantCoeff ((q⁻¹ : DeformRingˣ) : DeformRing) = 1 :=
        constantCoeff_unit_inv q hq0
      have hsmul : ∀ (r : DeformRing) (x : SpecWrap),
          fromSpecWrap (r • x) = (PowerSeries.constantCoeff r) • fromSpecWrap x :=
        fun _ _ => rfl
      have hmul : ∀ (x y : SpecWrap),
          fromSpecWrap (x * y) = fromSpecWrap x * fromSpecWrap y := fun _ _ => rfl
      have hadd : ∀ (x y : SpecWrap),
          fromSpecWrap (x + y) = fromSpecWrap x + fromSpecWrap y := fun _ _ => rfl
      have hsub : ∀ (x y : SpecWrap),
          fromSpecWrap (x - y) = fromSpecWrap x - fromSpecWrap y := fun _ _ => rfl
      have hone : fromSpecWrap (1 : SpecWrap) = 1 := rfl
      have hzero : fromSpecWrap (0 : SpecWrap) = 0 := rfl
      have htf : ∀ u : UAffSl2, fromSpecWrap (toSpecWrap u) = u := fun _ => rfl
      intro x y h
      change fromSpecWrap (f x) = fromSpecWrap (f y)
      cases h with
      | k0_mul_inv | k0inv_mul | k1_mul_inv | k1inv_mul | k0_k1 | k0_l0 | k0_l1 | k1_l0 | k1_l1 =>
        simp [f, specGen, hone, htf]
      | l0_l1 =>
        simp only [f, map_mul, FreeAlgebra.lift_ι_apply, hmul, htf, specGen]
        rw [sub_mul, mul_sub, cl_central_comm]
      | k0_def | k1_def =>
        simp [f, specGen, hsub, hsmul, htf, hq0]
      | k0_e0 | k0_e1 | k1_e0 | k1_e1 | k0_f0 | k0_f1 | k1_f0 | k1_f1 =>
        simp [f, specGen, hsmul, htf, hq0, hi0]
      | l0_e0 =>
        simp only [f, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hsmul, htf, specGen, map_pow, map_add, map_one, hq0, one_pow, one_smul]
        rw [show (1 + 1 : ℚ) = 2 by norm_num, sub_mul, mul_sub, cl_central_comm]
        have hhf := cl_hf 0 1
        simp only [zero_add] at hhf
        have hneg : -(clGen (.loop 0 2) * clGen (.loop 1 1) -
            clGen (.loop 1 1) * clGen (.loop 0 2)) = (2 : ℚ) • clGen (.loop 1 1) := by
          rw [hhf, ← cl_neg_smul]; norm_num
        rw [← hneg]; abel
      | l0_e1 =>
        simp only [f, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hsmul, htf, specGen, map_neg, map_add, map_pow, hi0, one_pow, one_smul]
        rw [show -(1 + 1 : ℚ) = -2 by norm_num, sub_mul, mul_sub, cl_central_comm]
        have hhe := cl_he 0 0
        simp only [zero_add] at hhe
        have hneg : -(clGen (.loop 0 2) * clGen (.loop 0 0) -
            clGen (.loop 0 0) * clGen (.loop 0 2)) = (-2 : ℚ) • clGen (.loop 0 0) := by
          rw [hhe, ← cl_neg_smul]
        rw [← hneg]; abel
      | l1_e0 =>
        simp only [f, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hsmul, htf, specGen, map_neg, map_add, map_pow, hi0, one_pow, one_smul]
        rw [show -(1 + 1 : ℚ) = -2 by norm_num]
        simpa using cl_hf 0 1
      | l1_e1 =>
        simp only [f, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hsmul, htf, specGen, map_add, map_one, map_pow, hq0, one_pow, one_smul]
        rw [show (1 + 1 : ℚ) = 2 by norm_num]
        simpa using cl_he 0 0
      | l0_f0 =>
        simp only [f, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hsmul, htf, specGen, map_neg, map_add, map_pow, hi0, one_pow, one_smul]
        rw [show -(1 + 1 : ℚ) = -2 by norm_num, sub_mul, mul_sub, cl_central_comm]
        have hhe := cl_he 0 (-1)
        simp only [zero_add] at hhe
        have hneg : -(clGen (.loop 0 2) * clGen (.loop (-1) 0) -
            clGen (.loop (-1) 0) * clGen (.loop 0 2)) = (-2 : ℚ) • clGen (.loop (-1) 0) := by
          rw [hhe, ← cl_neg_smul]
        rw [← hneg]; abel
      | l0_f1 =>
        simp only [f, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hsmul, htf, specGen, map_add, map_one, map_pow, hq0, one_pow, one_smul]
        rw [show (1 + 1 : ℚ) = 2 by norm_num, sub_mul, mul_sub, cl_central_comm]
        have hhf := cl_hf 0 0
        simp only [zero_add] at hhf
        have hneg : -(clGen (.loop 0 2) * clGen (.loop 0 1) -
            clGen (.loop 0 1) * clGen (.loop 0 2)) = (2 : ℚ) • clGen (.loop 0 1) := by
          rw [hhf, ← cl_neg_smul]; norm_num
        rw [← hneg]; abel
      | l1_f0 =>
        simp only [f, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hsmul, htf, specGen, map_add, map_one, map_pow, hq0, one_pow, one_smul]
        rw [show (1 + 1 : ℚ) = 2 by norm_num]
        simpa using cl_he 0 (-1)
      | l1_f1 =>
        simp only [f, map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hsmul, htf, specGen, map_neg, map_add, map_pow, hi0, one_pow, one_smul]
        rw [show -(1 + 1 : ℚ) = -2 by norm_num]
        simpa using cl_hf 0 0
      | e0_f0 =>
        simp only [f, map_sub, map_mul, map_add, map_one, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hadd, hsmul, hone, htf, specGen, hi0]
        have hef := cl_ef (-1) 1
        simp only [neg_add_cancel, ↓reduceIte, Int.cast_neg, Int.cast_one, cl_neg_smul,
          one_smul] at hef
        have hcomm : clGen (.loop 1 1) * clGen (.loop (-1) 0) -
            clGen (.loop (-1) 0) * clGen (.loop 1 1) =
            clGen .central - clGen (.loop 0 2) := by
          rw [show clGen (.loop 1 1) * clGen (.loop (-1) 0) -
              clGen (.loop (-1) 0) * clGen (.loop 1 1) =
              -(clGen (.loop (-1) 0) * clGen (.loop 1 1) -
                clGen (.loop 1 1) * clGen (.loop (-1) 0)) by abel, hef]
          abel
        rw [hcomm, one_mul, add_mul, one_mul, add_smul, one_smul]
      | e1_f1 =>
        simp only [f, map_sub, map_mul, map_add, map_one, map_smul, FreeAlgebra.lift_ι_apply,
          hsub, hmul, hadd, hsmul, hone, htf, specGen, hi0]
        have hef := cl_ef 0 0
        simp only [add_zero, ↓reduceIte, Int.cast_zero, zero_smul] at hef
        rw [hef, one_mul, add_mul, one_mul, add_smul, one_smul]
      | e0_f1 =>
        simp only [f, map_mul, FreeAlgebra.lift_ι_apply, hmul, htf, specGen]
        exact sub_eq_zero.mp (cl_ff 1 0)
      | e1_f0 =>
        simp only [f, map_mul, FreeAlgebra.lift_ι_apply, hmul, htf, specGen]
        exact sub_eq_zero.mp (cl_ee 0 (-1))
      | serre_e1_e0 =>
        simp only [f, serreExpr, map_sub, map_add, map_mul, map_smul, map_zero,
          FreeAlgebra.lift_ι_apply, hsub, hadd, hmul, hsmul, hzero, htf, specGen,
          map_pow, map_one, hq0, hi0, one_pow]
        change serreExpr (1 + 1 + 1 : ℚ) (clGen (.loop 0 0)) (clGen (.loop 1 1)) = 0
        rw [show (1 + 1 + 1 : ℚ) = 3 by norm_num, serre_three_eq_ad3]
        have h1 : algComm (R := ℚ) (clGen (.loop 0 0)) (clGen (.loop 1 1)) =
            clGen (.loop 1 2) := by
          have := cl_ef 0 1; simpa [algComm] using this
        have h2 : algComm (R := ℚ) (clGen (.loop 0 0)) (clGen (.loop 1 2)) =
            (-2 : ℚ) • clGen (.loop 1 0) := by
          have := cl_he 1 0
          simp only [add_zero] at this
          rw [show algComm (R := ℚ) (clGen (.loop 0 0)) (clGen (.loop 1 2)) =
            -(clGen (.loop 1 2) * clGen (.loop 0 0) - clGen (.loop 0 0) * clGen (.loop 1 2))
            by simp [algComm], this, ← cl_neg_smul]
        rw [h1, h2]
        simp only [algComm, mul_smul_comm, smul_mul_assoc, ← cl_smul_sub, cl_ee 0 1, cl_smul_zero]
      | serre_e0_e1 =>
        simp only [f, serreExpr, map_sub, map_add, map_mul, map_smul, map_zero,
          FreeAlgebra.lift_ι_apply, hsub, hadd, hmul, hsmul, hzero, htf, specGen,
          map_pow, map_one, hq0, hi0, one_pow]
        change serreExpr (1 + 1 + 1 : ℚ) (clGen (.loop 1 1)) (clGen (.loop 0 0)) = 0
        rw [show (1 + 1 + 1 : ℚ) = 3 by norm_num, serre_three_eq_ad3]
        have h1 : algComm (R := ℚ) (clGen (.loop 1 1)) (clGen (.loop 0 0)) =
            -clGen (.loop 1 2) := by
          have := cl_ef 0 1
          simp only [zero_add, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, add_zero] at this
          rw [show algComm (R := ℚ) (clGen (.loop 1 1)) (clGen (.loop 0 0)) =
            -(clGen (.loop 0 0) * clGen (.loop 1 1) - clGen (.loop 1 1) * clGen (.loop 0 0))
            by simp [algComm], this]
        have h2 : algComm (R := ℚ) (clGen (.loop 1 1)) (-clGen (.loop 1 2)) =
            (-2 : ℚ) • clGen (.loop 2 1) := by
          have := cl_hf 1 1
          norm_num at this
          rw [show algComm (R := ℚ) (clGen (.loop 1 1)) (-clGen (.loop 1 2)) =
            clGen (.loop 1 2) * clGen (.loop 1 1) - clGen (.loop 1 1) * clGen (.loop 1 2)
            by simp only [algComm, cl_mul_neg, cl_neg_mul]; abel, this]
        rw [h1, h2]
        simp only [algComm, mul_smul_comm, smul_mul_assoc, ← cl_smul_sub, cl_ff 1 2, cl_smul_zero]
      | serre_f1_f0 =>
        simp only [f, serreExpr, map_sub, map_add, map_mul, map_smul, map_zero,
          FreeAlgebra.lift_ι_apply, hsub, hadd, hmul, hsmul, hzero, htf, specGen,
          map_pow, map_one, hq0, hi0, one_pow]
        change serreExpr (1 + 1 + 1 : ℚ) (clGen (.loop 0 1)) (clGen (.loop (-1) 0)) = 0
        rw [show (1 + 1 + 1 : ℚ) = 3 by norm_num, serre_three_eq_ad3]
        have h1 : algComm (R := ℚ) (clGen (.loop 0 1)) (clGen (.loop (-1) 0)) =
            -clGen (.loop (-1) 2) := by
          have := cl_ef (-1) 0
          simp only [add_zero, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at this
          rw [show algComm (R := ℚ) (clGen (.loop 0 1)) (clGen (.loop (-1) 0)) =
            -(clGen (.loop (-1) 0) * clGen (.loop 0 1) - clGen (.loop 0 1) * clGen (.loop (-1) 0))
            by simp [algComm], this]
        have h2 : algComm (R := ℚ) (clGen (.loop 0 1)) (-clGen (.loop (-1) 2)) =
            (-2 : ℚ) • clGen (.loop (-1) 1) := by
          have := cl_hf (-1) 0
          simp only [add_zero] at this
          rw [show algComm (R := ℚ) (clGen (.loop 0 1)) (-clGen (.loop (-1) 2)) =
            clGen (.loop (-1) 2) * clGen (.loop 0 1) - clGen (.loop 0 1) * clGen (.loop (-1) 2)
            by simp only [algComm, cl_mul_neg, cl_neg_mul]; abel, this]
        rw [h1, h2]
        simp only [algComm, mul_smul_comm, smul_mul_assoc, ← cl_smul_sub, cl_ff 0 (-1),
          cl_smul_zero]
      | serre_f0_f1 =>
        simp only [f, serreExpr, map_sub, map_add, map_mul, map_smul, map_zero,
          FreeAlgebra.lift_ι_apply, hsub, hadd, hmul, hsmul, hzero, htf, specGen,
          map_pow, map_one, hq0, hi0, one_pow]
        change serreExpr (1 + 1 + 1 : ℚ) (clGen (.loop (-1) 0)) (clGen (.loop 0 1)) = 0
        rw [show (1 + 1 + 1 : ℚ) = 3 by norm_num, serre_three_eq_ad3]
        have h1 : algComm (R := ℚ) (clGen (.loop (-1) 0)) (clGen (.loop 0 1)) =
            clGen (.loop (-1) 2) := by
          have := cl_ef (-1) 0
          simpa [algComm] using this
        have h2 : algComm (R := ℚ) (clGen (.loop (-1) 0)) (clGen (.loop (-1) 2)) =
            (-2 : ℚ) • clGen (.loop (-2) 0) := by
          have := cl_he (-1) (-1)
          norm_num at this
          rw [show algComm (R := ℚ) (clGen (.loop (-1) 0)) (clGen (.loop (-1) 2)) =
            -(clGen (.loop (-1) 2) * clGen (.loop (-1) 0) -
              clGen (.loop (-1) 0) * clGen (.loop (-1) 2))
            by simp [algComm], this, ← cl_neg_smul]
        rw [h1, h2]
        simp only [algComm, mul_smul_comm, smul_mul_assoc, ← cl_smul_sub, cl_ee (-1) (-2),
          cl_smul_zero]⟩

private noncomputable def mkSpec (q : DeformRingˣ)
    (hq0 : PowerSeries.constantCoeff (q : DeformRing) = 1) :
    UqAffSl2 q →ₐ[ℚ] UAffSl2 where
  toRingHom := fromSpecWrap.comp (mkSpecAlg q hq0).toRingHom
  commutes' r := by
    change fromSpecWrap ((mkSpecAlg q hq0) (algebraMap ℚ (UqAffSl2 q) r)) =
      algebraMap ℚ UAffSl2 r
    have h1 : algebraMap ℚ (UqAffSl2 q) r =
        algebraMap DeformRing (UqAffSl2 q) (PowerSeries.C r) := rfl
    rw [h1, AlgHom.commutes]
    change (PowerSeries.constantCoeff (PowerSeries.C r)) • (1 : UAffSl2) = algebraMap ℚ UAffSl2 r
    rw [PowerSeries.constantCoeff_C, Algebra.smul_def, mul_one]

private lemma mkSpec_isSpec (q : DeformRingˣ)
    (hq0 : PowerSeries.constantCoeff (q : DeformRing) = 1) :
    IsSpec q (mkSpec q hq0) := by
  constructor
  · intro r
    change fromSpecWrap ((mkSpecAlg q hq0) (algebraMap DeformRing (UqAffSl2 q) r)) = _
    rw [AlgHom.commutes]
    rfl
  · intro g
    change fromSpecWrap ((mkSpecAlg q hq0) (qGen q g)) = specGen g
    simp only [mkSpecAlg, qGen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    rfl

/-! ### 3. Existence of `Δ : UqAffSl2 q →ₐ[DeformRing] UqAffSl2 q ⊗[DeformRing] UqAffSl2 q` -/

private def qComm {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (t : R) (x y : A) : A :=
  x * y - t • (y * x)

private lemma serreExpr_eq_qComm_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u : Rˣ) (a b : A) :
    serreExpr ((u : R) ^ 2 + 1 + ((u⁻¹ : Rˣ) : R) ^ 2) a b =
      qComm ((u : R) ^ 2) a (qComm (1 : R) a (qComm (((u⁻¹ : Rˣ) : R) ^ 2) a b)) := by
  have hu : (u : R) ^ 2 * ((u⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [← mul_pow, u.mul_inv, one_pow]
  simp only [serreExpr, qComm, one_smul, one_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    smul_sub, add_smul, smul_smul, hu, mul_assoc]
  abel

private lemma serreExpr_eq_qComm_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u : Rˣ) (a b : A) :
    serreExpr ((u : R) ^ 2 + 1 + ((u⁻¹ : Rˣ) : R) ^ 2) a b =
      qComm (((u⁻¹ : Rˣ) : R) ^ 2) a (qComm (1 : R) a (qComm ((u : R) ^ 2) a b)) := by
  have hu : ((u⁻¹ : Rˣ) : R) ^ 2 * (u : R) ^ 2 = 1 := by
    rw [← mul_pow, u.inv_mul, one_pow]
  simp only [serreExpr, qComm, one_smul, one_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    smul_sub, add_smul, smul_smul, hu, mul_assoc]
  abel

private lemma serre_add_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u : Rˣ) (a b c : A)
    (hab : a * b = (((u⁻¹ : Rˣ) : R) ^ 2) • (b * a))
    (hcb : c * b = ((u : R) ^ 2) • (b * c))
    (hac : serreExpr ((u : R) ^ 2 + 1 + ((u⁻¹ : Rˣ) : R) ^ 2) a c = 0) :
    serreExpr ((u : R) ^ 2 + 1 + ((u⁻¹ : Rˣ) : R) ^ 2) (a + b) c = 0 := by
  have hu1 : ((u⁻¹ : Rˣ) : R) ^ 2 * (u : R) ^ 2 = 1 := by
    rw [← mul_pow, u.inv_mul, one_pow]
  have hu2 : (u : R) ^ 2 * ((u⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [← mul_pow, u.mul_inv, one_pow]
  rw [serreExpr_eq_qComm_left u (a + b) c]
  have hbc : b * c - (((u⁻¹ : Rˣ) : R) ^ 2) • (c * b) = 0 := by
    rw [hcb, smul_smul, hu1, one_smul, sub_self]
  have hstep1 : qComm (((u⁻¹ : Rˣ) : R) ^ 2) (a + b) c = qComm (((u⁻¹ : Rˣ) : R) ^ 2) a c := by
    simp only [qComm, add_mul, mul_add, smul_add]
    have : a * c + b * c - ((((u⁻¹ : Rˣ) : R) ^ 2) • (c * a) + (((u⁻¹ : Rˣ) : R) ^ 2) • (c * b)) =
        (a * c - (((u⁻¹ : Rˣ) : R) ^ 2) • (c * a)) +
        (b * c - (((u⁻¹ : Rˣ) : R) ^ 2) • (c * b)) := by abel
    rw [this, hbc, add_zero]
  rw [hstep1]
  set t1 := qComm (((u⁻¹ : Rˣ) : R) ^ 2) a c
  have ht1b : t1 * b = b * t1 := by
    simp only [t1, qComm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc a c b, hcb, mul_smul_comm, ← mul_assoc a b c, hab, smul_mul_assoc, smul_smul,
      hu2, one_smul, mul_assoc b a c]
    rw [mul_assoc c a b, hab, mul_smul_comm, ← mul_assoc c b a, hcb, smul_mul_assoc,
      smul_smul, smul_smul, mul_assoc, hu1, mul_one, mul_assoc b c a]
  have hstep2 : qComm (1 : R) (a + b) t1 = qComm (1 : R) a t1 := by
    simp only [qComm, one_smul, add_mul, mul_add]
    rw [ht1b]
    abel
  rw [hstep2]
  set t2 := qComm (1 : R) a t1
  have ht2b : t2 * b = (((u⁻¹ : Rˣ) : R) ^ 2) • (b * t2) := by
    simp only [t2, qComm, one_smul, sub_mul, mul_sub, smul_sub]
    rw [mul_assoc a t1 b, ht1b, ← mul_assoc a b t1, hab, smul_mul_assoc, mul_assoc b a t1]
    rw [mul_assoc t1 a b, hab, mul_smul_comm, ← mul_assoc t1 b a, ht1b, mul_assoc b t1 a]
  have hbt2 : b * t2 - ((u : R) ^ 2) • (t2 * b) = 0 := by
    rw [ht2b, smul_smul, hu2, one_smul, sub_self]
  have hstep3 : qComm ((u : R) ^ 2) (a + b) t2 = qComm ((u : R) ^ 2) a t2 := by
    simp only [qComm, add_mul, mul_add, smul_add]
    have : a * t2 + b * t2 - (((u : R) ^ 2) • (t2 * a) + ((u : R) ^ 2) • (t2 * b)) =
        (a * t2 - ((u : R) ^ 2) • (t2 * a)) + (b * t2 - ((u : R) ^ 2) • (t2 * b)) := by abel
    rw [this, hbt2, add_zero]
  rw [hstep3, ← serreExpr_eq_qComm_left u a c]
  exact hac

private lemma serre_add_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u : Rˣ) (a b d : A)
    (hab : a * b = (((u⁻¹ : Rˣ) : R) ^ 2) • (b * a))
    (had : a * d = ((u : R) ^ 2) • (d * a))
    (hbd : serreExpr ((u : R) ^ 2 + 1 + ((u⁻¹ : Rˣ) : R) ^ 2) b d = 0) :
    serreExpr ((u : R) ^ 2 + 1 + ((u⁻¹ : Rˣ) : R) ^ 2) (a + b) d = 0 := by
  have hu1 : ((u⁻¹ : Rˣ) : R) ^ 2 * (u : R) ^ 2 = 1 := by
    rw [← mul_pow, u.inv_mul, one_pow]
  have hu2 : (u : R) ^ 2 * ((u⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [← mul_pow, u.mul_inv, one_pow]
  rw [serreExpr_eq_qComm_right u (a + b) d]
  have had0 : a * d - ((u : R) ^ 2) • (d * a) = 0 := by rw [had, sub_self]
  have hstep1 : qComm ((u : R) ^ 2) (a + b) d = qComm ((u : R) ^ 2) b d := by
    simp only [qComm, add_mul, mul_add, smul_add]
    have : a * d + b * d - (((u : R) ^ 2) • (d * a) + ((u : R) ^ 2) • (d * b)) =
        (a * d - ((u : R) ^ 2) • (d * a)) + (b * d - ((u : R) ^ 2) • (d * b)) := by abel
    rw [this, had0, zero_add]
  rw [hstep1]
  set t1 := qComm ((u : R) ^ 2) b d
  have hat1 : a * t1 = t1 * a := by
    simp only [t1, qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    rw [← mul_assoc a b d, hab, smul_mul_assoc, mul_assoc b a d, had, mul_smul_comm,
      smul_smul, hu1, one_smul, ← mul_assoc b d a]
    rw [← mul_assoc a d b, had, smul_mul_assoc, mul_assoc d a b, hab, mul_smul_comm,
      smul_smul, smul_smul, mul_assoc ((u : R) ^ 2), hu2, mul_one, ← mul_assoc d b a]
  have hstep2 : qComm (1 : R) (a + b) t1 = qComm (1 : R) b t1 := by
    simp only [qComm, one_smul, add_mul, mul_add]
    rw [hat1]
    abel
  rw [hstep2]
  set t2 := qComm (1 : R) b t1
  have hat2 : a * t2 = (((u⁻¹ : Rˣ) : R) ^ 2) • (t2 * a) := by
    simp only [t2, qComm, one_smul, mul_sub, sub_mul, smul_sub]
    rw [← mul_assoc a b t1, hab, smul_mul_assoc, mul_assoc b a t1, hat1, ← mul_assoc b t1 a]
    rw [← mul_assoc a t1 b, hat1, mul_assoc t1 a b, hab, mul_smul_comm, ← mul_assoc t1 b a]
  have hat20 : a * t2 - (((u⁻¹ : Rˣ) : R) ^ 2) • (t2 * a) = 0 := by rw [hat2, sub_self]
  have hstep3 : qComm (((u⁻¹ : Rˣ) : R) ^ 2) (a + b) t2 = qComm (((u⁻¹ : Rˣ) : R) ^ 2) b t2 := by
    simp only [qComm, add_mul, mul_add, smul_add]
    have : a * t2 + b * t2 -
        ((((u⁻¹ : Rˣ) : R) ^ 2) • (t2 * a) + (((u⁻¹ : Rˣ) : R) ^ 2) • (t2 * b)) =
        (a * t2 - (((u⁻¹ : Rˣ) : R) ^ 2) • (t2 * a)) +
        (b * t2 - (((u⁻¹ : Rˣ) : R) ^ 2) • (t2 * b)) := by abel
    rw [this, hat20, zero_add]
  rw [hstep3, ← serreExpr_eq_qComm_right u b d]
  exact hbd

private lemma serreExpr_add_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (s : R) (x y z : A) :
    serreExpr s x (y + z) = serreExpr s x y + serreExpr s x z := by
  simp only [serreExpr, mul_add, add_mul, smul_add]
  abel

private def UqWrap (q : DeformRingˣ) : Type := UqAffSl2 q

private noncomputable instance (q : DeformRingˣ) : Ring (UqWrap q) :=
  inferInstanceAs (Ring (UqAffSl2 q))

private noncomputable instance (q : DeformRingˣ) : Algebra DeformRing (UqWrap q) where
  algebraMap :=
    { toFun := fun r => algebraMap DeformRing (UqAffSl2 q) r
      map_one' := map_one (algebraMap DeformRing (UqAffSl2 q))
      map_mul' := map_mul (algebraMap DeformRing (UqAffSl2 q))
      map_zero' := map_zero (algebraMap DeformRing (UqAffSl2 q))
      map_add' := map_add (algebraMap DeformRing (UqAffSl2 q)) }
  smul r (x : UqAffSl2 q) := r • x
  commutes' r (x : UqAffSl2 q) := Algebra.commutes r x
  smul_def' r (x : UqAffSl2 q) := Algebra.smul_def r x

private noncomputable def toUqWrap (q : DeformRingˣ) :
    UqAffSl2 q →ₐ[DeformRing] UqWrap q where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def fromUqWrap (q : DeformRingˣ) :
    UqWrap q →ₐ[DeformRing] UqAffSl2 q where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def wMk (q : DeformRingˣ) :
    FreeAlgebra DeformRing QGen →ₐ[DeformRing] UqWrap q :=
  (toUqWrap q).comp (RingQuot.mkAlgHom DeformRing (UqRel q))

private noncomputable def wGen (q : DeformRingˣ) (g : QGen) : UqWrap q :=
  wMk q (FreeAlgebra.ι DeformRing g)

private lemma wRel_eq (q : DeformRingˣ) {x y : FreeAlgebra DeformRing QGen} (h : UqRel q x y) :
    wMk q x = wMk q y :=
  congrArg (toUqWrap q) (RingQuot.mkAlgHom_rel DeformRing h)

private lemma w_k0_inv (q : DeformRingˣ) : wGen q .K0 * wGen q .K0inv = 1 := by
  simpa [wGen] using wRel_eq q UqRel.k0_mul_inv

private lemma w_k0inv_k0 (q : DeformRingˣ) : wGen q .K0inv * wGen q .K0 = 1 := by
  simpa [wGen] using wRel_eq q UqRel.k0inv_mul

private lemma w_k1_inv (q : DeformRingˣ) : wGen q .K1 * wGen q .K1inv = 1 := by
  simpa [wGen] using wRel_eq q UqRel.k1_mul_inv

private lemma w_k1inv_k1 (q : DeformRingˣ) : wGen q .K1inv * wGen q .K1 = 1 := by
  simpa [wGen] using wRel_eq q UqRel.k1inv_mul

private lemma w_k0_k1 (q : DeformRingˣ) : wGen q .K0 * wGen q .K1 = wGen q .K1 * wGen q .K0 := by
  simpa [wGen] using wRel_eq q UqRel.k0_k1

private lemma w_l0_l1 (q : DeformRingˣ) : wGen q .L0 * wGen q .L1 = wGen q .L1 * wGen q .L0 := by
  simpa [wGen] using wRel_eq q UqRel.l0_l1

private lemma w_k0_l0 (q : DeformRingˣ) : wGen q .K0 * wGen q .L0 = wGen q .L0 * wGen q .K0 := by
  simpa [wGen] using wRel_eq q UqRel.k0_l0

private lemma w_k0_l1 (q : DeformRingˣ) : wGen q .K0 * wGen q .L1 = wGen q .L1 * wGen q .K0 := by
  simpa [wGen] using wRel_eq q UqRel.k0_l1

private lemma w_k1_l0 (q : DeformRingˣ) : wGen q .K1 * wGen q .L0 = wGen q .L0 * wGen q .K1 := by
  simpa [wGen] using wRel_eq q UqRel.k1_l0

private lemma w_k1_l1 (q : DeformRingˣ) : wGen q .K1 * wGen q .L1 = wGen q .L1 * wGen q .K1 := by
  simpa [wGen] using wRel_eq q UqRel.k1_l1

private lemma w_k0_def (q : DeformRingˣ) :
    wGen q .K0 - 1 = ((q : DeformRing) - 1) • wGen q .L0 := by
  simpa [wGen] using wRel_eq q UqRel.k0_def

private lemma w_k1_def (q : DeformRingˣ) :
    wGen q .K1 - 1 = ((q : DeformRing) - 1) • wGen q .L1 := by
  simpa [wGen] using wRel_eq q UqRel.k1_def

private lemma w_k0_e0 (q : DeformRingˣ) :
    wGen q .K0 * wGen q .E0 = ((q : DeformRing) ^ 2) • (wGen q .E0 * wGen q .K0) := by
  simpa [wGen] using wRel_eq q UqRel.k0_e0

private lemma w_k0_e1 (q : DeformRingˣ) :
    wGen q .K0 * wGen q .E1 =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .E1 * wGen q .K0) := by
  simpa [wGen] using wRel_eq q UqRel.k0_e1

private lemma w_k1_e0 (q : DeformRingˣ) :
    wGen q .K1 * wGen q .E0 =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .E0 * wGen q .K1) := by
  simpa [wGen] using wRel_eq q UqRel.k1_e0

private lemma w_k1_e1 (q : DeformRingˣ) :
    wGen q .K1 * wGen q .E1 = ((q : DeformRing) ^ 2) • (wGen q .E1 * wGen q .K1) := by
  simpa [wGen] using wRel_eq q UqRel.k1_e1

private lemma w_k0_f0 (q : DeformRingˣ) :
    wGen q .K0 * wGen q .F0 =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .F0 * wGen q .K0) := by
  simpa [wGen] using wRel_eq q UqRel.k0_f0

private lemma w_k0_f1 (q : DeformRingˣ) :
    wGen q .K0 * wGen q .F1 = ((q : DeformRing) ^ 2) • (wGen q .F1 * wGen q .K0) := by
  simpa [wGen] using wRel_eq q UqRel.k0_f1

private lemma w_k1_f0 (q : DeformRingˣ) :
    wGen q .K1 * wGen q .F0 = ((q : DeformRing) ^ 2) • (wGen q .F0 * wGen q .K1) := by
  simpa [wGen] using wRel_eq q UqRel.k1_f0

private lemma w_k1_f1 (q : DeformRingˣ) :
    wGen q .K1 * wGen q .F1 =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .F1 * wGen q .K1) := by
  simpa [wGen] using wRel_eq q UqRel.k1_f1

private lemma q_comm_inv_of_comm {A : Type*} [Ring A] [Algebra DeformRing A]
    {k kinv x : A} {c : DeformRingˣ}
    (hk1 : k * kinv = 1) (hk2 : kinv * k = 1)
    (h : k * x = (c : DeformRing) • (x * k)) :
    kinv * x = ((c⁻¹ : DeformRingˣ) : DeformRing) • (x * kinv) := by
  calc kinv * x = kinv * x * (k * kinv) := by rw [hk1, mul_one]
    _ = kinv * (x * k) * kinv := by simp [mul_assoc]
    _ = ((c⁻¹ : DeformRingˣ) : DeformRing) • (kinv * ((c : DeformRing) • (x * k)) * kinv) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, c.inv_mul, one_smul]
    _ = ((c⁻¹ : DeformRingˣ) : DeformRing) • (kinv * (k * x) * kinv) := by rw [h]
    _ = ((c⁻¹ : DeformRingˣ) : DeformRing) • (x * kinv) := by
      rw [← mul_assoc kinv k x, hk2, one_mul]

private lemma q_comm_inv_plain {A : Type*} [Ring A] [Algebra DeformRing A]
    {k kinv x : A} (hk1 : k * kinv = 1) (hk2 : kinv * k = 1) (h : k * x = x * k) :
    kinv * x = x * kinv := by
  calc kinv * x = kinv * x * (k * kinv) := by rw [hk1, mul_one]
    _ = kinv * (x * k) * kinv := by simp [mul_assoc]
    _ = kinv * (k * x) * kinv := by rw [h]
    _ = x * kinv := by rw [← mul_assoc kinv k x, hk2, one_mul]

private lemma q_flip_smul {A : Type*} [Ring A] [Algebra DeformRing A]
    {a b : A} {c : DeformRingˣ} (h : a * b = (c : DeformRing) • (b * a)) :
    b * a = ((c⁻¹ : DeformRingˣ) : DeformRing) • (a * b) := by
  rw [h, smul_smul, c.inv_mul, one_smul]

private lemma w_l0_e0 (q : DeformRingˣ) :
    wGen q .L0 * wGen q .E0 - ((q : DeformRing) ^ 2) • (wGen q .E0 * wGen q .L0) =
      ((q : DeformRing) + 1) • wGen q .E0 := by
  simpa [wGen] using wRel_eq q UqRel.l0_e0

private lemma w_l0_e1 (q : DeformRingˣ) :
    wGen q .L0 * wGen q .E1 -
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .E1 * wGen q .L0) =
      (-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)) •
        wGen q .E1 := by
  simpa [wGen] using wRel_eq q UqRel.l0_e1

private lemma w_l1_e0 (q : DeformRingˣ) :
    wGen q .L1 * wGen q .E0 -
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .E0 * wGen q .L1) =
      (-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)) •
        wGen q .E0 := by
  simpa [wGen] using wRel_eq q UqRel.l1_e0

private lemma w_l1_e1 (q : DeformRingˣ) :
    wGen q .L1 * wGen q .E1 - ((q : DeformRing) ^ 2) • (wGen q .E1 * wGen q .L1) =
      ((q : DeformRing) + 1) • wGen q .E1 := by
  simpa [wGen] using wRel_eq q UqRel.l1_e1

private lemma w_l0_f0 (q : DeformRingˣ) :
    wGen q .L0 * wGen q .F0 -
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .F0 * wGen q .L0) =
      (-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)) •
        wGen q .F0 := by
  simpa [wGen] using wRel_eq q UqRel.l0_f0

private lemma w_l0_f1 (q : DeformRingˣ) :
    wGen q .L0 * wGen q .F1 - ((q : DeformRing) ^ 2) • (wGen q .F1 * wGen q .L0) =
      ((q : DeformRing) + 1) • wGen q .F1 := by
  simpa [wGen] using wRel_eq q UqRel.l0_f1

private lemma w_l1_f0 (q : DeformRingˣ) :
    wGen q .L1 * wGen q .F0 - ((q : DeformRing) ^ 2) • (wGen q .F0 * wGen q .L1) =
      ((q : DeformRing) + 1) • wGen q .F0 := by
  simpa [wGen] using wRel_eq q UqRel.l1_f0

private lemma w_l1_f1 (q : DeformRingˣ) :
    wGen q .L1 * wGen q .F1 -
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .F1 * wGen q .L1) =
      (-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)) •
        wGen q .F1 := by
  simpa [wGen] using wRel_eq q UqRel.l1_f1

private lemma w_e0_f0 (q : DeformRingˣ) :
    (1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) •
      (wGen q .E0 * wGen q .F0 - wGen q .F0 * wGen q .E0) =
      wGen q .K0inv * (wGen q .K0 + 1) * wGen q .L0 := by
  simpa [wGen] using wRel_eq q UqRel.e0_f0

private lemma w_e1_f1 (q : DeformRingˣ) :
    (1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) •
      (wGen q .E1 * wGen q .F1 - wGen q .F1 * wGen q .E1) =
      wGen q .K1inv * (wGen q .K1 + 1) * wGen q .L1 := by
  simpa [wGen] using wRel_eq q UqRel.e1_f1

private lemma w_e0_f1 (q : DeformRingˣ) : wGen q .E0 * wGen q .F1 = wGen q .F1 * wGen q .E0 := by
  simpa [wGen] using wRel_eq q UqRel.e0_f1

private lemma w_e1_f0 (q : DeformRingˣ) : wGen q .E1 * wGen q .F0 = wGen q .F0 * wGen q .E1 := by
  simpa [wGen] using wRel_eq q UqRel.e1_f0

private noncomputable def comulGenWrap (q : DeformRingˣ) :
    QGen → UqWrap q ⊗[DeformRing] UqWrap q
  | .E0 => wGen q .E0 ⊗ₜ[DeformRing] 1 + wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0
  | .E1 => wGen q .E1 ⊗ₜ[DeformRing] 1 + wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1
  | .F0 => wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv + 1 ⊗ₜ[DeformRing] wGen q .F0
  | .F1 => wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv + 1 ⊗ₜ[DeformRing] wGen q .F1
  | .K0 => wGen q .K0 ⊗ₜ[DeformRing] wGen q .K0
  | .K0inv => wGen q .K0inv ⊗ₜ[DeformRing] wGen q .K0inv
  | .K1 => wGen q .K1 ⊗ₜ[DeformRing] wGen q .K1
  | .K1inv => wGen q .K1inv ⊗ₜ[DeformRing] wGen q .K1inv
  | .L0 => wGen q .L0 ⊗ₜ[DeformRing] wGen q .K0 + 1 ⊗ₜ[DeformRing] wGen q .L0
  | .L1 => wGen q .L1 ⊗ₜ[DeformRing] wGen q .K1 + 1 ⊗ₜ[DeformRing] wGen q .L1

private lemma comul_l_e_helper {A : Type*} [Ring A] [Algebra DeformRing A]
    (q : DeformRingˣ) (L K Kj E : A) (c d : DeformRing)
    (hcd : 1 - c = (-d) * ((q : DeformRing) - 1))
    (hK : K - 1 = ((q : DeformRing) - 1) • L)
    (hLKj : L * Kj = Kj * L)
    (hKE : K * E = c • (E * K))
    (hLE : L * E - c • (E * L) = d • E) :
    (L ⊗ₜ[DeformRing] K + 1 ⊗ₜ[DeformRing] L) * (E ⊗ₜ[DeformRing] 1 + Kj ⊗ₜ[DeformRing] E) -
      c • ((E ⊗ₜ[DeformRing] 1 + Kj ⊗ₜ[DeformRing] E) *
        (L ⊗ₜ[DeformRing] K + 1 ⊗ₜ[DeformRing] L)) =
      d • (E ⊗ₜ[DeformRing] 1 + Kj ⊗ₜ[DeformRing] E) := by
  have h1 : (L * E) ⊗ₜ[DeformRing] K - c • ((E * L) ⊗ₜ[DeformRing] K) =
      d • (E ⊗ₜ[DeformRing] K) := by
    rw [TensorProduct.smul_tmul', ← TensorProduct.sub_tmul, hLE, ← TensorProduct.smul_tmul']
  have h2 : E ⊗ₜ[DeformRing] L - c • (E ⊗ₜ[DeformRing] L) =
      (-d) • (E ⊗ₜ[DeformRing] (K - 1)) := by
    have hs : E ⊗ₜ[DeformRing] L - c • (E ⊗ₜ[DeformRing] L) =
        (1 - c) • (E ⊗ₜ[DeformRing] L) := by rw [sub_smul, one_smul]
    rw [hs, hcd, mul_smul, ← TensorProduct.tmul_smul, ← hK]
  have h3 : Kj ⊗ₜ[DeformRing] (L * E) - c • (Kj ⊗ₜ[DeformRing] (E * L)) =
      d • (Kj ⊗ₜ[DeformRing] E) := by
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, hLE, TensorProduct.tmul_smul]
  have h4 : d • (E ⊗ₜ[DeformRing] K) + (-d) • (E ⊗ₜ[DeformRing] (K - 1)) =
      d • (E ⊗ₜ[DeformRing] 1) := by
    rw [neg_smul, TensorProduct.tmul_sub, smul_sub]
    abel
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    smul_add, hLKj, hKE, TensorProduct.tmul_smul]
  calc _ = ((L * E) ⊗ₜ[DeformRing] K - c • ((E * L) ⊗ₜ[DeformRing] K)) +
        (E ⊗ₜ[DeformRing] L - c • (E ⊗ₜ[DeformRing] L)) +
        (Kj ⊗ₜ[DeformRing] (L * E) - c • (Kj ⊗ₜ[DeformRing] (E * L))) := by abel
    _ = d • (E ⊗ₜ[DeformRing] K) + (-d) • (E ⊗ₜ[DeformRing] (K - 1)) +
        d • (Kj ⊗ₜ[DeformRing] E) := by rw [h1, h2, h3]
    _ = d • (E ⊗ₜ[DeformRing] 1) + d • (Kj ⊗ₜ[DeformRing] E) := by rw [h4]

private lemma comul_l_f_helper {A : Type*} [Ring A] [Algebra DeformRing A]
    (q : DeformRingˣ) (L K Kjinv F : A) (c d : DeformRing)
    (hcd : 1 - c = (-d) * ((q : DeformRing) - 1))
    (hK : K - 1 = ((q : DeformRing) - 1) • L)
    (hKKj : K * Kjinv = Kjinv * K)
    (hLKj : L * Kjinv = Kjinv * L)
    (hKF : K * F = c • (F * K))
    (hLF : L * F - c • (F * L) = d • F) :
    (L ⊗ₜ[DeformRing] K + 1 ⊗ₜ[DeformRing] L) *
        (F ⊗ₜ[DeformRing] Kjinv + 1 ⊗ₜ[DeformRing] F) -
      c • ((F ⊗ₜ[DeformRing] Kjinv + 1 ⊗ₜ[DeformRing] F) *
        (L ⊗ₜ[DeformRing] K + 1 ⊗ₜ[DeformRing] L)) =
      d • (F ⊗ₜ[DeformRing] Kjinv + 1 ⊗ₜ[DeformRing] F) := by
  have h1 : (L * F) ⊗ₜ[DeformRing] (Kjinv * K) - c • ((F * L) ⊗ₜ[DeformRing] (Kjinv * K)) =
      d • (F ⊗ₜ[DeformRing] (Kjinv * K)) := by
    rw [TensorProduct.smul_tmul', ← TensorProduct.sub_tmul, hLF, ← TensorProduct.smul_tmul']
  have h2 : F ⊗ₜ[DeformRing] (Kjinv * L) - c • (F ⊗ₜ[DeformRing] (Kjinv * L)) =
      (-d) • (F ⊗ₜ[DeformRing] (Kjinv * (K - 1))) := by
    have hs : F ⊗ₜ[DeformRing] (Kjinv * L) - c • (F ⊗ₜ[DeformRing] (Kjinv * L)) =
        (1 - c) • (F ⊗ₜ[DeformRing] (Kjinv * L)) := by rw [sub_smul, one_smul]
    rw [hs, hcd, mul_smul, ← TensorProduct.tmul_smul, ← mul_smul_comm, ← hK]
  have h3 : (1 : A) ⊗ₜ[DeformRing] (L * F) - c • ((1 : A) ⊗ₜ[DeformRing] (F * L)) =
      d • ((1 : A) ⊗ₜ[DeformRing] F) := by
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, hLF, TensorProduct.tmul_smul]
  have h4 : d • (F ⊗ₜ[DeformRing] (Kjinv * K)) +
      (-d) • (F ⊗ₜ[DeformRing] (Kjinv * (K - 1))) = d • (F ⊗ₜ[DeformRing] Kjinv) := by
    rw [neg_smul, mul_sub, mul_one, TensorProduct.tmul_sub, smul_sub]
    abel
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    smul_add, hKKj, hLKj, hKF, TensorProduct.tmul_smul]
  calc _ = ((L * F) ⊗ₜ[DeformRing] (Kjinv * K) - c • ((F * L) ⊗ₜ[DeformRing] (Kjinv * K))) +
        (F ⊗ₜ[DeformRing] (Kjinv * L) - c • (F ⊗ₜ[DeformRing] (Kjinv * L))) +
        ((1 : A) ⊗ₜ[DeformRing] (L * F) - c • ((1 : A) ⊗ₜ[DeformRing] (F * L))) := by abel
    _ = d • (F ⊗ₜ[DeformRing] (Kjinv * K)) + (-d) • (F ⊗ₜ[DeformRing] (Kjinv * (K - 1))) +
        d • ((1 : A) ⊗ₜ[DeformRing] F) := by rw [h1, h2, h3]
    _ = d • (F ⊗ₜ[DeformRing] Kjinv) + d • ((1 : A) ⊗ₜ[DeformRing] F) := by rw [h4]

private lemma comul_ef_helper {A : Type*} [Ring A] [Algebra DeformRing A]
    (q : DeformRingˣ) (E F K Kinv L : A)
    (hK1 : K * Kinv = 1) (hK2 : Kinv * K = 1)
    (hKdef : K - 1 = ((q : DeformRing) - 1) • L)
    (hKE : K * E = ((q : DeformRing) ^ 2) • (E * K))
    (hKF : K * F = (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (F * K))
    (hEF : (1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) • (E * F - F * E) =
      Kinv * (K + 1) * L) :
    (1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) •
      ((E ⊗ₜ[DeformRing] 1 + K ⊗ₜ[DeformRing] E) *
          (F ⊗ₜ[DeformRing] Kinv + 1 ⊗ₜ[DeformRing] F) -
        (F ⊗ₜ[DeformRing] Kinv + 1 ⊗ₜ[DeformRing] F) *
          (E ⊗ₜ[DeformRing] 1 + K ⊗ₜ[DeformRing] E)) =
      (Kinv ⊗ₜ[DeformRing] Kinv) * (K ⊗ₜ[DeformRing] K + 1) *
        (L ⊗ₜ[DeformRing] K + 1 ⊗ₜ[DeformRing] L) := by
  have hEKinv : E * Kinv = ((q : DeformRing) ^ 2) • (Kinv * E) := by
    have h1 := q_comm_inv_of_comm (c := q ^ 2) hK1 hK2 hKE
    have h2 := q_flip_smul (c := (q ^ 2)⁻¹) h1
    simpa using h2
  have hcomm_mid : (K * F) ⊗ₜ[DeformRing] (E * Kinv) = (F * K) ⊗ₜ[DeformRing] (Kinv * E) := by
    rw [hKF, hEKinv, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    have hq : (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) * ((q : DeformRing) ^ 2) = 1 := by
      rw [← mul_pow, q.inv_mul, one_pow]
    rw [hq, one_smul]
  have hLHS : (1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) •
      ((E ⊗ₜ[DeformRing] 1 + K ⊗ₜ[DeformRing] E) *
          (F ⊗ₜ[DeformRing] Kinv + 1 ⊗ₜ[DeformRing] F) -
        (F ⊗ₜ[DeformRing] Kinv + 1 ⊗ₜ[DeformRing] F) *
          (E ⊗ₜ[DeformRing] 1 + K ⊗ₜ[DeformRing] E)) =
      (Kinv * (K + 1) * L) ⊗ₜ[DeformRing] Kinv + K ⊗ₜ[DeformRing] (Kinv * (K + 1) * L) := by
    have hdiff : (E ⊗ₜ[DeformRing] 1 + K ⊗ₜ[DeformRing] E) *
          (F ⊗ₜ[DeformRing] Kinv + 1 ⊗ₜ[DeformRing] F) -
        (F ⊗ₜ[DeformRing] Kinv + 1 ⊗ₜ[DeformRing] F) *
          (E ⊗ₜ[DeformRing] 1 + K ⊗ₜ[DeformRing] E) =
        (E * F - F * E) ⊗ₜ[DeformRing] Kinv + K ⊗ₜ[DeformRing] (E * F - F * E) := by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      rw [hcomm_mid]
      abel
    rw [hdiff, smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, hEF]
  rw [hLHS]
  have hKL_exp : Kinv * (K + 1) * L = L + Kinv * L := by
    rw [mul_add, hK2, mul_one, add_mul, one_mul]
  have hKinv_sub : Kinv - 1 = -(((q : DeformRing) - 1) • (Kinv * L)) := by
    have h1 : Kinv * (K - 1) = Kinv * (((q : DeformRing) - 1) • L) := congrArg (Kinv * ·) hKdef
    rw [mul_sub, hK2, mul_one, mul_smul_comm] at h1
    calc Kinv - 1 = -(1 - Kinv) := by abel
      _ = -(((q : DeformRing) - 1) • (Kinv * L)) := by rw [h1]
  have hK_sub_Kinv : K - Kinv = ((q : DeformRing) - 1) • (L + Kinv * L) := by
    calc K - Kinv = (K - 1) - (Kinv - 1) := by abel
      _ = ((q : DeformRing) - 1) • L - (-(((q : DeformRing) - 1) • (Kinv * L))) := by
        rw [hKdef, hKinv_sub]
      _ = ((q : DeformRing) - 1) • (L + Kinv * L) := by rw [sub_neg_eq_add, smul_add]
  have hRHS : (Kinv ⊗ₜ[DeformRing] Kinv) * (K ⊗ₜ[DeformRing] K + 1) *
        (L ⊗ₜ[DeformRing] K + 1 ⊗ₜ[DeformRing] L) =
      L ⊗ₜ[DeformRing] K + (1 : A) ⊗ₜ[DeformRing] L +
        (Kinv * L) ⊗ₜ[DeformRing] 1 + Kinv ⊗ₜ[DeformRing] (Kinv * L) := by
    have hfirst : (Kinv ⊗ₜ[DeformRing] Kinv) * (K ⊗ₜ[DeformRing] K + 1) =
        (1 : A) ⊗ₜ[DeformRing] 1 + Kinv ⊗ₜ[DeformRing] Kinv := by
      rw [mul_add, mul_one, Algebra.TensorProduct.tmul_mul_tmul, hK2]
    rw [hfirst]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hK2]
    abel
  rw [hKL_exp, hRHS]
  apply sub_eq_zero.mp
  calc (L + Kinv * L) ⊗ₜ[DeformRing] Kinv + K ⊗ₜ[DeformRing] (L + Kinv * L) -
        (L ⊗ₜ[DeformRing] K + (1 : A) ⊗ₜ[DeformRing] L +
          (Kinv * L) ⊗ₜ[DeformRing] 1 + Kinv ⊗ₜ[DeformRing] (Kinv * L))
      = L ⊗ₜ[DeformRing] (-(K - Kinv)) + (Kinv * L) ⊗ₜ[DeformRing] (Kinv - 1) +
        (K - 1) ⊗ₜ[DeformRing] L + (K - Kinv) ⊗ₜ[DeformRing] (Kinv * L) := by
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub, TensorProduct.tmul_neg]
        abel
    _ = -(((q : DeformRing) - 1) • (L ⊗ₜ[DeformRing] (L + Kinv * L))) -
        ((q : DeformRing) - 1) • ((Kinv * L) ⊗ₜ[DeformRing] (Kinv * L)) +
        ((q : DeformRing) - 1) • (L ⊗ₜ[DeformRing] L) +
        ((q : DeformRing) - 1) • ((L + Kinv * L) ⊗ₜ[DeformRing] (Kinv * L)) := by
        rw [hK_sub_Kinv, hKinv_sub, hKdef]
        simp only [TensorProduct.tmul_neg, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
        abel
    _ = 0 := by
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, smul_add]
        abel

private lemma mkComul_serre_e1_e0 (q : DeformRingˣ) :
    serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
      (comulGenWrap q .E1) (comulGenWrap q .E0) = 0 := by
  simp only [comulGenWrap]
  rw [serreExpr_add_right]
  have hAB : (wGen q .E1 ⊗ₜ[DeformRing] (1 : UqWrap q)) *
      (wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1) =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
        ((wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1) * (wGen q .E1 ⊗ₜ[DeformRing] 1)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul']
    have h1 := q_flip_smul (c := q ^ 2) (w_k1_e1 q)
    simpa using congrArg (· ⊗ₜ[DeformRing] wGen q .E1) h1
  have hCB : (wGen q .E0 ⊗ₜ[DeformRing] (1 : UqWrap q)) *
      (wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1) =
      ((q : DeformRing) ^ 2) •
        ((wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1) * (wGen q .E0 ⊗ₜ[DeformRing] 1)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul']
    have h1 := q_flip_smul (c := (q ^ 2)⁻¹) (w_k1_e0 q)
    simpa using congrArg (· ⊗ₜ[DeformRing] wGen q .E1) h1
  have hAD : (wGen q .E1 ⊗ₜ[DeformRing] (1 : UqWrap q)) *
      (wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0) =
      ((q : DeformRing) ^ 2) •
        ((wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0) * (wGen q .E1 ⊗ₜ[DeformRing] 1)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul']
    have h1 := q_flip_smul (c := (q ^ 2)⁻¹) (w_k0_e1 q)
    simpa using congrArg (· ⊗ₜ[DeformRing] wGen q .E0) h1
  have hAC : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
      (wGen q .E1 ⊗ₜ[DeformRing] (1 : UqWrap q))
      (wGen q .E0 ⊗ₜ[DeformRing] (1 : UqWrap q)) = 0 := by
    have hs : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
        (wGen q .E1) (wGen q .E0) = 0 := by
      simpa [serreExpr, wGen] using wRel_eq q UqRel.serre_e1_e0
    simp only [serreExpr, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      TensorProduct.smul_tmul', ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul]
    change (serreExpr _ (wGen q .E1) (wGen q .E0)) ⊗ₜ[DeformRing] 1 = 0
    rw [hs, TensorProduct.zero_tmul]
  have hBD : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
      (wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1)
      (wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0) = 0 := by
    have hs : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
        (wGen q .E1) (wGen q .E0) = 0 := by
      simpa [serreExpr, wGen] using wRel_eq q UqRel.serre_e1_e0
    have hk : wGen q .K1 * wGen q .K1 * wGen q .K1 * wGen q .K0 =
        wGen q .K0 * wGen q .K1 * wGen q .K1 * wGen q .K1 := by
      simp only [mul_assoc, w_k0_k1]
    have hk2 : wGen q .K1 * wGen q .K1 * wGen q .K0 * wGen q .K1 =
        wGen q .K0 * wGen q .K1 * wGen q .K1 * wGen q .K1 := by
      simp only [mul_assoc, w_k0_k1]
    have hk3 : wGen q .K1 * wGen q .K0 * wGen q .K1 * wGen q .K1 =
        wGen q .K0 * wGen q .K1 * wGen q .K1 * wGen q .K1 := by
      simp only [mul_assoc, w_k0_k1]
    simp only [serreExpr, Algebra.TensorProduct.tmul_mul_tmul, hk, hk2, hk3,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add]
    change _ ⊗ₜ[DeformRing] (serreExpr _ (wGen q .E1) (wGen q .E0)) = 0
    rw [hs, TensorProduct.tmul_zero]
  rw [serre_add_left q _ _ _ hAB hCB hAC, serre_add_right q _ _ _ hAB hAD hBD, add_zero]

private lemma mkComul_serre_e0_e1 (q : DeformRingˣ) :
    serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
      (comulGenWrap q .E0) (comulGenWrap q .E1) = 0 := by
  simp only [comulGenWrap]
  rw [serreExpr_add_right]
  have hAB : (wGen q .E0 ⊗ₜ[DeformRing] (1 : UqWrap q)) *
      (wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0) =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
        ((wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0) * (wGen q .E0 ⊗ₜ[DeformRing] 1)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul']
    have h1 := q_flip_smul (c := q ^ 2) (w_k0_e0 q)
    simpa using congrArg (· ⊗ₜ[DeformRing] wGen q .E0) h1
  have hCB : (wGen q .E1 ⊗ₜ[DeformRing] (1 : UqWrap q)) *
      (wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0) =
      ((q : DeformRing) ^ 2) •
        ((wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0) * (wGen q .E1 ⊗ₜ[DeformRing] 1)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul']
    have h1 := q_flip_smul (c := (q ^ 2)⁻¹) (w_k0_e1 q)
    simpa using congrArg (· ⊗ₜ[DeformRing] wGen q .E0) h1
  have hAD : (wGen q .E0 ⊗ₜ[DeformRing] (1 : UqWrap q)) *
      (wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1) =
      ((q : DeformRing) ^ 2) •
        ((wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1) * (wGen q .E0 ⊗ₜ[DeformRing] 1)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul']
    have h1 := q_flip_smul (c := (q ^ 2)⁻¹) (w_k1_e0 q)
    simpa using congrArg (· ⊗ₜ[DeformRing] wGen q .E1) h1
  have hAC : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
      (wGen q .E0 ⊗ₜ[DeformRing] (1 : UqWrap q))
      (wGen q .E1 ⊗ₜ[DeformRing] (1 : UqWrap q)) = 0 := by
    have hs : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
        (wGen q .E0) (wGen q .E1) = 0 := by
      simpa [serreExpr, wGen] using wRel_eq q UqRel.serre_e0_e1
    simp only [serreExpr, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      TensorProduct.smul_tmul', ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul]
    change (serreExpr _ (wGen q .E0) (wGen q .E1)) ⊗ₜ[DeformRing] 1 = 0
    rw [hs, TensorProduct.zero_tmul]
  have hBD : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
      (wGen q .K0 ⊗ₜ[DeformRing] wGen q .E0)
      (wGen q .K1 ⊗ₜ[DeformRing] wGen q .E1) = 0 := by
    have hs : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
        (wGen q .E0) (wGen q .E1) = 0 := by
      simpa [serreExpr, wGen] using wRel_eq q UqRel.serre_e0_e1
    have hk : wGen q .K0 * wGen q .K0 * wGen q .K0 * wGen q .K1 =
        wGen q .K1 * wGen q .K0 * wGen q .K0 * wGen q .K0 := by
      simp only [mul_assoc, (w_k0_k1 q).symm]
    have hk2 : wGen q .K0 * wGen q .K0 * wGen q .K1 * wGen q .K0 =
        wGen q .K1 * wGen q .K0 * wGen q .K0 * wGen q .K0 := by
      simp only [mul_assoc, (w_k0_k1 q).symm]
    have hk3 : wGen q .K0 * wGen q .K1 * wGen q .K0 * wGen q .K0 =
        wGen q .K1 * wGen q .K0 * wGen q .K0 * wGen q .K0 := by
      simp only [mul_assoc, (w_k0_k1 q).symm]
    simp only [serreExpr, Algebra.TensorProduct.tmul_mul_tmul, hk, hk2, hk3,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add]
    change _ ⊗ₜ[DeformRing] (serreExpr _ (wGen q .E0) (wGen q .E1)) = 0
    rw [hs, TensorProduct.tmul_zero]
  rw [serre_add_left q _ _ _ hAB hCB hAC, serre_add_right q _ _ _ hAB hAD hBD, add_zero]

private lemma comm_four_1 {A : Type*} [Monoid A] {a b : A} (h : a * b = b * a) :
    a * a * a * b = b * a * a * a := by
  rw [mul_assoc (a * a), h, ← mul_assoc (a * a), mul_assoc a a b, h, ← mul_assoc a b a, h]

private lemma comm_four_2 {A : Type*} [Monoid A] {a b : A} (h : a * b = b * a) :
    a * a * b * a = b * a * a * a := by
  rw [mul_assoc a a b, h, ← mul_assoc a b a, h]

private lemma mkComul_serre_f1_f0 (q : DeformRingˣ) :
    serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
      (comulGenWrap q .F1) (comulGenWrap q .F0) = 0 := by
  simp only [comulGenWrap]
  have hk0inv_k1 : wGen q .K0inv * wGen q .K1 = wGen q .K1 * wGen q .K0inv :=
    q_comm_inv_plain (w_k0_inv q) (w_k0inv_k0 q) (w_k0_k1 q)
  have hqsym : (q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 =
      ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 + 1 + ((((q⁻¹ : DeformRingˣ)⁻¹) : DeformRingˣ) :
        DeformRing) ^ 2 := by simp; ring
  rw [hqsym, serreExpr_add_right]
  have hK1invF1 : wGen q .K1inv * wGen q .F1 =
      ((q : DeformRing) ^ 2) • (wGen q .F1 * wGen q .K1inv) := by
    have h1 := q_comm_inv_of_comm (c := (q ^ 2)⁻¹) (w_k1_inv q) (w_k1inv_k1 q) (w_k1_f1 q)
    simpa using h1
  have hK1invF0 : wGen q .K1inv * wGen q .F0 =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .F0 * wGen q .K1inv) := by
    have h1 := q_comm_inv_of_comm (c := q ^ 2) (w_k1_inv q) (w_k1inv_k1 q) (w_k1_f0 q)
    simpa using h1
  have hK0invF1 : wGen q .K0inv * wGen q .F1 =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .F1 * wGen q .K0inv) := by
    have h1 := q_comm_inv_of_comm (c := q ^ 2) (w_k0_inv q) (w_k0inv_k0 q) (w_k0_f1 q)
    simpa using h1
  have hk01inv : wGen q .K1inv * wGen q .K0inv = wGen q .K0inv * wGen q .K1inv :=
    q_comm_inv_plain (w_k1_inv q) (w_k1inv_k1 q) hk0inv_k1.symm
  have hAB : (wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv) *
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F1) =
      ((((q⁻¹ : DeformRingˣ)⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
        (((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F1) *
          (wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, inv_inv,
      TensorProduct.tmul_smul, hK1invF1]
  have hCB : (wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv) *
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F1) =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
        (((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F1) *
          (wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.tmul_smul, hK0invF1]
  have hAD : (wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv) *
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F0) =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
        (((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F0) *
          (wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.tmul_smul, hK1invF0]
  have hAC : serreExpr
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 + 1 +
        ((((q⁻¹ : DeformRingˣ)⁻¹ : DeformRingˣ) : DeformRing) ^ 2))
      (wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv)
      (wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv) = 0 := by
    rw [← hqsym]
    have hs : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
        (wGen q .F1) (wGen q .F0) = 0 := by
      simpa [serreExpr, wGen] using wRel_eq q UqRel.serre_f1_f0
    have hk : wGen q .K1inv * wGen q .K1inv * wGen q .K1inv * wGen q .K0inv =
        wGen q .K0inv * wGen q .K1inv * wGen q .K1inv * wGen q .K1inv :=
      comm_four_1 hk01inv
    have hk2 : wGen q .K1inv * wGen q .K1inv * wGen q .K0inv * wGen q .K1inv =
        wGen q .K0inv * wGen q .K1inv * wGen q .K1inv * wGen q .K1inv :=
      comm_four_2 hk01inv
    have hk3 : wGen q .K1inv * wGen q .K0inv * wGen q .K1inv * wGen q .K1inv =
        wGen q .K0inv * wGen q .K1inv * wGen q .K1inv * wGen q .K1inv := by
      rw [hk01inv]
    simp only [serreExpr, Algebra.TensorProduct.tmul_mul_tmul, hk, hk2, hk3,
      TensorProduct.smul_tmul', ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul]
    change (serreExpr _ (wGen q .F1) (wGen q .F0)) ⊗ₜ[DeformRing] _ = 0
    rw [hs, TensorProduct.zero_tmul]
  have hBD : serreExpr
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 + 1 +
        ((((q⁻¹ : DeformRingˣ)⁻¹ : DeformRingˣ) : DeformRing) ^ 2))
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F1)
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F0) = 0 := by
    rw [← hqsym]
    have hs : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
        (wGen q .F1) (wGen q .F0) = 0 := by
      simpa [serreExpr, wGen] using wRel_eq q UqRel.serre_f1_f0
    simp only [serreExpr, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add]
    change (1 : UqWrap q) ⊗ₜ[DeformRing] (serreExpr _ (wGen q .F1) (wGen q .F0)) = 0
    rw [hs, TensorProduct.tmul_zero]
  rw [serre_add_left q⁻¹ _ _ _ hAB hCB hAC, serre_add_right q⁻¹ _ _ _ hAB hAD hBD, add_zero]

private lemma mkComul_serre_f0_f1 (q : DeformRingˣ) :
    serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
      (comulGenWrap q .F0) (comulGenWrap q .F1) = 0 := by
  simp only [comulGenWrap]
  have hk0inv_k1 : wGen q .K0inv * wGen q .K1 = wGen q .K1 * wGen q .K0inv :=
    q_comm_inv_plain (w_k0_inv q) (w_k0inv_k0 q) (w_k0_k1 q)
  have hqsym : (q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 =
      ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 + 1 + ((((q⁻¹ : DeformRingˣ)⁻¹) : DeformRingˣ) :
        DeformRing) ^ 2 := by simp; ring
  rw [hqsym, serreExpr_add_right]
  have hK0invF0 : wGen q .K0inv * wGen q .F0 =
      ((q : DeformRing) ^ 2) • (wGen q .F0 * wGen q .K0inv) := by
    have h1 := q_comm_inv_of_comm (c := (q ^ 2)⁻¹) (w_k0_inv q) (w_k0inv_k0 q) (w_k0_f0 q)
    simpa using h1
  have hK0invF1 : wGen q .K0inv * wGen q .F1 =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .F1 * wGen q .K0inv) := by
    have h1 := q_comm_inv_of_comm (c := q ^ 2) (w_k0_inv q) (w_k0inv_k0 q) (w_k0_f1 q)
    simpa using h1
  have hK1invF0 : wGen q .K1inv * wGen q .F0 =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .F0 * wGen q .K1inv) := by
    have h1 := q_comm_inv_of_comm (c := q ^ 2) (w_k1_inv q) (w_k1inv_k1 q) (w_k1_f0 q)
    simpa using h1
  have hk01inv : wGen q .K0inv * wGen q .K1inv = wGen q .K1inv * wGen q .K0inv :=
    (q_comm_inv_plain (w_k1_inv q) (w_k1inv_k1 q) hk0inv_k1.symm).symm
  have hAB : (wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv) *
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F0) =
      ((((q⁻¹ : DeformRingˣ)⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
        (((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F0) *
          (wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, inv_inv,
      TensorProduct.tmul_smul, hK0invF0]
  have hCB : (wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv) *
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F0) =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
        (((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F0) *
          (wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.tmul_smul, hK1invF0]
  have hAD : (wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv) *
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F1) =
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
        (((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F1) *
          (wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.tmul_smul, hK0invF1]
  have hAC : serreExpr
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 + 1 +
        ((((q⁻¹ : DeformRingˣ)⁻¹ : DeformRingˣ) : DeformRing) ^ 2))
      (wGen q .F0 ⊗ₜ[DeformRing] wGen q .K0inv)
      (wGen q .F1 ⊗ₜ[DeformRing] wGen q .K1inv) = 0 := by
    rw [← hqsym]
    have hs : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
        (wGen q .F0) (wGen q .F1) = 0 := by
      simpa [serreExpr, wGen] using wRel_eq q UqRel.serre_f0_f1
    have hk : wGen q .K0inv * wGen q .K0inv * wGen q .K0inv * wGen q .K1inv =
        wGen q .K1inv * wGen q .K0inv * wGen q .K0inv * wGen q .K0inv :=
      comm_four_1 hk01inv
    have hk2 : wGen q .K0inv * wGen q .K0inv * wGen q .K1inv * wGen q .K0inv =
        wGen q .K1inv * wGen q .K0inv * wGen q .K0inv * wGen q .K0inv :=
      comm_four_2 hk01inv
    have hk3 : wGen q .K0inv * wGen q .K1inv * wGen q .K0inv * wGen q .K0inv =
        wGen q .K1inv * wGen q .K0inv * wGen q .K0inv * wGen q .K0inv := by
      rw [hk01inv]
    simp only [serreExpr, Algebra.TensorProduct.tmul_mul_tmul, hk, hk2, hk3,
      TensorProduct.smul_tmul', ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul]
    change (serreExpr _ (wGen q .F0) (wGen q .F1)) ⊗ₜ[DeformRing] _ = 0
    rw [hs, TensorProduct.zero_tmul]
  have hBD : serreExpr
      (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 + 1 +
        ((((q⁻¹ : DeformRingˣ)⁻¹ : DeformRingˣ) : DeformRing) ^ 2))
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F0)
      ((1 : UqWrap q) ⊗ₜ[DeformRing] wGen q .F1) = 0 := by
    rw [← hqsym]
    have hs : serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
        (wGen q .F0) (wGen q .F1) = 0 := by
      simpa [serreExpr, wGen] using wRel_eq q UqRel.serre_f0_f1
    simp only [serreExpr, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add]
    change (1 : UqWrap q) ⊗ₜ[DeformRing] (serreExpr _ (wGen q .F0) (wGen q .F1)) = 0
    rw [hs, TensorProduct.tmul_zero]
  rw [serre_add_left q⁻¹ _ _ _ hAB hCB hAC, serre_add_right q⁻¹ _ _ _ hAB hAD hBD, add_zero]

private noncomputable def mkComulWrap (q : DeformRingˣ) :
    UqAffSl2 q →ₐ[DeformRing] UqWrap q ⊗[DeformRing] UqWrap q :=
  RingQuot.liftAlgHom DeformRing
    ⟨FreeAlgebra.lift DeformRing (comulGenWrap q), by
      have hq_pos : (1 : DeformRing) - (q : DeformRing) ^ 2 =
          (-((q : DeformRing) + 1)) * ((q : DeformRing) - 1) := by ring
      have hq_neg : (1 : DeformRing) - ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2 =
          (-(-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2))) *
            ((q : DeformRing) - 1) := by
        have hqi : (q : DeformRing) * ((q⁻¹ : DeformRingˣ) : DeformRing) = 1 := q.mul_inv
        linear_combination -(1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) * hqi
      have hk0inv_k1 : wGen q .K0inv * wGen q .K1 = wGen q .K1 * wGen q .K0inv :=
        q_comm_inv_plain (w_k0_inv q) (w_k0inv_k0 q) (w_k0_k1 q)
      have hk1inv_k0 : wGen q .K1inv * wGen q .K0 = wGen q .K0 * wGen q .K1inv :=
        q_comm_inv_plain (w_k1_inv q) (w_k1inv_k1 q) (w_k0_k1 q).symm
      have hk0inv_l0 : wGen q .K0inv * wGen q .L0 = wGen q .L0 * wGen q .K0inv :=
        q_comm_inv_plain (w_k0_inv q) (w_k0inv_k0 q) (w_k0_l0 q)
      have hk0inv_l1 : wGen q .K0inv * wGen q .L1 = wGen q .L1 * wGen q .K0inv :=
        q_comm_inv_plain (w_k0_inv q) (w_k0inv_k0 q) (w_k0_l1 q)
      have hk1inv_l0 : wGen q .K1inv * wGen q .L0 = wGen q .L0 * wGen q .K1inv :=
        q_comm_inv_plain (w_k1_inv q) (w_k1inv_k1 q) (w_k1_l0 q)
      have hk1inv_l1 : wGen q .K1inv * wGen q .L1 = wGen q .L1 * wGen q .K1inv :=
        q_comm_inv_plain (w_k1_inv q) (w_k1inv_k1 q) (w_k1_l1 q)
      intro x y h
      cases h with
      | k0_mul_inv =>
        simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, comulGenWrap,
          Algebra.TensorProduct.tmul_mul_tmul, w_k0_inv]; rfl
      | k0inv_mul =>
        simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, comulGenWrap,
          Algebra.TensorProduct.tmul_mul_tmul, w_k0inv_k0]; rfl
      | k1_mul_inv =>
        simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, comulGenWrap,
          Algebra.TensorProduct.tmul_mul_tmul, w_k1_inv]; rfl
      | k1inv_mul =>
        simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, comulGenWrap,
          Algebra.TensorProduct.tmul_mul_tmul, w_k1inv_k1]; rfl
      | k0_k1 =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGenWrap,
          Algebra.TensorProduct.tmul_mul_tmul, w_k0_k1]
      | l0_l1 =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGenWrap, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_l0_l1, w_k0_k1,
          w_k0_l1, w_k1_l0]
        abel
      | k0_l0 =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGenWrap, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k0_l0]
      | k0_l1 =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGenWrap, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k0_l1, w_k0_k1]
      | k1_l0 =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGenWrap, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k1_l0, w_k0_k1]
      | k1_l1 =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGenWrap, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k1_l1]
      | k0_def =>
        simp only [map_sub, map_one, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, smul_add]
        rw [TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← w_k0_def]
        have h1 : (1 : UqWrap q ⊗[DeformRing] UqWrap q) = 1 ⊗ₜ[DeformRing] 1 := rfl
        rw [h1, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      | k1_def =>
        simp only [map_sub, map_one, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, smul_add]
        rw [TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← w_k1_def]
        have h1 : (1 : UqWrap q ⊗[DeformRing] UqWrap q) = 1 ⊗ₜ[DeformRing] 1 := rfl
        rw [h1, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      | k0_e0 =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k0_e0, smul_add,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | k0_e1 =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k0_e1, w_k0_k1, smul_add,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | k1_e0 =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k1_e0, w_k0_k1, smul_add,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | k1_e1 =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k1_e1, smul_add,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | k0_f0 =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k0_f0, w_k0_inv, w_k0inv_k0,
          smul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | k0_f1 =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k0_f1, hk1inv_k0,
          smul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | k1_f0 =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k1_f0, hk0inv_k1,
          smul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | k1_f1 =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_k1_f1, w_k1_inv, w_k1inv_k1,
          smul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | l0_e0 =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap]
        exact comul_l_e_helper q _ _ _ _ _ _ hq_pos (w_k0_def q) (w_k0_l0 q).symm
          (w_k0_e0 q) (w_l0_e0 q)
      | l0_e1 =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap]
        exact comul_l_e_helper q _ _ _ _ _ _ hq_neg (w_k0_def q) (w_k1_l0 q).symm
          (w_k0_e1 q) (w_l0_e1 q)
      | l1_e0 =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap]
        exact comul_l_e_helper q _ _ _ _ _ _ hq_neg (w_k1_def q) (w_k0_l1 q).symm
          (w_k1_e0 q) (w_l1_e0 q)
      | l1_e1 =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap]
        exact comul_l_e_helper q _ _ _ _ _ _ hq_pos (w_k1_def q) (w_k1_l1 q).symm
          (w_k1_e1 q) (w_l1_e1 q)
      | l0_f0 =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap]
        exact comul_l_f_helper q _ _ _ _ _ _ hq_neg (w_k0_def q)
          (by rw [w_k0_inv, w_k0inv_k0]) hk0inv_l0.symm (w_k0_f0 q) (w_l0_f0 q)
      | l0_f1 =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap]
        exact comul_l_f_helper q _ _ _ _ _ _ hq_pos (w_k0_def q)
          hk1inv_k0.symm hk1inv_l0.symm (w_k0_f1 q) (w_l0_f1 q)
      | l1_f0 =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap]
        exact comul_l_f_helper q _ _ _ _ _ _ hq_pos (w_k1_def q)
          hk0inv_k1.symm hk0inv_l1.symm (w_k1_f0 q) (w_l1_f0 q)
      | l1_f1 =>
        simp only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply, comulGenWrap]
        exact comul_l_f_helper q _ _ _ _ _ _ hq_neg (w_k1_def q)
          (by rw [w_k1_inv, w_k1inv_k1]) hk1inv_l1.symm (w_k1_f1 q) (w_l1_f1 q)
      | e0_f0 =>
        simp only [map_sub, map_mul, map_add, map_one, map_smul, FreeAlgebra.lift_ι_apply,
          comulGenWrap]
        exact comul_ef_helper q _ _ _ _ _ (w_k0_inv q) (w_k0inv_k0 q)
          (w_k0_def q) (w_k0_e0 q) (w_k0_f0 q) (w_e0_f0 q)
      | e1_f1 =>
        simp only [map_sub, map_mul, map_add, map_one, map_smul, FreeAlgebra.lift_ι_apply,
          comulGenWrap]
        exact comul_ef_helper q _ _ _ _ _ (w_k1_inv q) (w_k1inv_k1 q)
          (w_k1_def q) (w_k1_e1 q) (w_k1_f1 q) (w_e1_f1 q)
      | e0_f1 =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGenWrap, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_e0_f1]
        have hE0K1inv : wGen q .E0 * wGen q .K1inv =
            (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .K1inv * wGen q .E0) := by
          have h1 := q_comm_inv_of_comm (c := (q ^ 2)⁻¹) (w_k1_inv q) (w_k1inv_k1 q) (w_k1_e0 q)
          have h2 := q_flip_smul (c := q ^ 2) (by simpa using h1)
          simpa using h2
        have hmid : (wGen q .K0 * wGen q .F1) ⊗ₜ[DeformRing] (wGen q .E0 * wGen q .K1inv) =
            (wGen q .F1 * wGen q .K0) ⊗ₜ[DeformRing] (wGen q .K1inv * wGen q .E0) := by
          rw [w_k0_f1, hE0K1inv, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
          have hq : ((q : DeformRing) ^ 2) * (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) = 1 := by
            rw [← mul_pow, q.mul_inv, one_pow]
          rw [hq, one_smul]
        rw [hmid]
        abel
      | e1_f0 =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, comulGenWrap, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, w_e1_f0]
        have hE1K0inv : wGen q .E1 * wGen q .K0inv =
            (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) • (wGen q .K0inv * wGen q .E1) := by
          have h1 := q_comm_inv_of_comm (c := (q ^ 2)⁻¹) (w_k0_inv q) (w_k0inv_k0 q) (w_k0_e1 q)
          have h2 := q_flip_smul (c := q ^ 2) (by simpa using h1)
          simpa using h2
        have hmid : (wGen q .K1 * wGen q .F0) ⊗ₜ[DeformRing] (wGen q .E1 * wGen q .K0inv) =
            (wGen q .F0 * wGen q .K1) ⊗ₜ[DeformRing] (wGen q .K0inv * wGen q .E1) := by
          rw [w_k1_f0, hE1K0inv, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
          have hq : ((q : DeformRing) ^ 2) * (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) = 1 := by
            rw [← mul_pow, q.mul_inv, one_pow]
          rw [hq, one_smul]
        rw [hmid]
        abel
      | serre_e1_e0 =>
        simp only [serreExpr, map_sub, map_add, map_mul, map_smul, map_zero,
          FreeAlgebra.lift_ι_apply]
        exact mkComul_serre_e1_e0 q
      | serre_e0_e1 =>
        simp only [serreExpr, map_sub, map_add, map_mul, map_smul, map_zero,
          FreeAlgebra.lift_ι_apply]
        exact mkComul_serre_e0_e1 q
      | serre_f1_f0 =>
        simp only [serreExpr, map_sub, map_add, map_mul, map_smul, map_zero,
          FreeAlgebra.lift_ι_apply]
        exact mkComul_serre_f1_f0 q
      | serre_f0_f1 =>
        simp only [serreExpr, map_sub, map_add, map_mul, map_smul, map_zero,
          FreeAlgebra.lift_ι_apply]
        exact mkComul_serre_f0_f1 q⟩

private noncomputable def mkComul (q : DeformRingˣ) :
    UqAffSl2 q →ₐ[DeformRing] UqAffSl2 q ⊗[DeformRing] UqAffSl2 q :=
  (Algebra.TensorProduct.map (fromUqWrap q) (fromUqWrap q)).comp (mkComulWrap q)

private lemma mkComul_isComul (q : DeformRingˣ) : IsComul q (mkComul q) := by
  intro g
  have hfw : ∀ x : QGen, fromUqWrap q (wGen q x) = qGen q x := fun _ => rfl
  cases g <;>
    simp only [mkComul, mkComulWrap, qGen, AlgHom.comp_apply,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, comulGenWrap, comulGen,
      map_add, Algebra.TensorProduct.map_tmul, map_one, hfw]

/-! ### 4. 2D evaluation representations `ev q u` and first-order derivative map -/

private noncomputable def evGen (q u : DeformRingˣ) : QGen → Matrix (Fin 2) (Fin 2) DeformRing
  | .E1 => !![0, 1; 0, 0]
  | .F1 => !![0, 0; 1, 0]
  | .E0 => !![0, 0; (u : DeformRing), 0]
  | .F0 => !![0, ((u⁻¹ : DeformRingˣ) : DeformRing); 0, 0]
  | .K1 => !![(q : DeformRing), 0; 0, ((q⁻¹ : DeformRingˣ) : DeformRing)]
  | .K1inv => !![((q⁻¹ : DeformRingˣ) : DeformRing), 0; 0, (q : DeformRing)]
  | .K0 => !![((q⁻¹ : DeformRingˣ) : DeformRing), 0; 0, (q : DeformRing)]
  | .K0inv => !![(q : DeformRing), 0; 0, ((q⁻¹ : DeformRingˣ) : DeformRing)]
  | .L1 => !![1, 0; 0, -((q⁻¹ : DeformRingˣ) : DeformRing)]
  | .L0 => !![-((q⁻¹ : DeformRingˣ) : DeformRing), 0; 0, 1]

private noncomputable def ev (q u : DeformRingˣ) :
    UqAffSl2 q →ₐ[DeformRing] Matrix (Fin 2) (Fin 2) DeformRing :=
  RingQuot.liftAlgHom DeformRing
    ⟨FreeAlgebra.lift DeformRing (evGen q u), by
      have hq : (q : DeformRing) * ((q⁻¹ : DeformRingˣ) : DeformRing) = 1 := q.mul_inv
      intro x y h
      apply Matrix.ext
      intro i j
      cases h with
      | k0_mul_inv | k0inv_mul | k1_mul_inv | k1inv_mul =>
        fin_cases i <;> fin_cases j <;>
          simp [evGen, Matrix.mul_apply, Fin.sum_univ_two, hq, mul_comm]
      | k0_k1 | l0_l1 | k0_l0 | k0_l1 | k1_l0 | k1_l1 | e0_f1 | e1_f0 =>
        fin_cases i <;> fin_cases j <;>
          simp [evGen, Matrix.mul_apply, Fin.sum_univ_two]
      | k0_def | k1_def =>
        fin_cases i <;> fin_cases j <;> simp [evGen]
        all_goals linear_combination hq
      | k0_e0 | k1_e1 | k0_f1 | k1_f0 =>
        fin_cases i <;> fin_cases j <;>
          simp [evGen, Matrix.mul_apply, Fin.sum_univ_two]
        all_goals first | linear_combination -(q : DeformRing) * hq
                        | linear_combination -(u : DeformRing) * (q : DeformRing) * hq
                        | linear_combination -((u⁻¹ : DeformRingˣ) : DeformRing) *
                            (q : DeformRing) * hq
      | k0_e1 | k1_e0 | k0_f0 | k1_f1 =>
        fin_cases i <;> fin_cases j <;>
          simp [evGen, Matrix.mul_apply, Fin.sum_univ_two]
        all_goals first | linear_combination -((q⁻¹ : DeformRingˣ) : DeformRing) * hq
                        | linear_combination -(u : DeformRing) *
                            ((q⁻¹ : DeformRingˣ) : DeformRing) * hq
                        | linear_combination -((u⁻¹ : DeformRingˣ) : DeformRing) *
                            ((q⁻¹ : DeformRingˣ) : DeformRing) * hq
      | l0_e0 | l1_e1 | l0_f1 | l1_f0 =>
        fin_cases i <;> fin_cases j <;> simp [evGen]
        all_goals first | linear_combination (q : DeformRing) * hq
                        | linear_combination (u : DeformRing) * (q : DeformRing) * hq
                        | linear_combination ((u⁻¹ : DeformRingˣ) : DeformRing) *
                            (q : DeformRing) * hq
      | l0_e1 | l1_e0 | l0_f0 | l1_f1 =>
        fin_cases i <;> fin_cases j <;> simp [evGen]
        ring
      | e0_f0 =>
        fin_cases i <;> fin_cases j <;>
          simp [evGen, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        · linear_combination (1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) * hq
        · linear_combination -hq
      | e1_f1 =>
        fin_cases i <;> fin_cases j <;>
          simp [evGen, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        · linear_combination -hq
        · linear_combination (1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) * hq
      | serre_e1_e0 | serre_e0_e1 | serre_f1_f0 | serre_f0_f1 =>
        fin_cases i <;> fin_cases j <;> simp [evGen, serreExpr]⟩

private lemma ev_qGen (q u : DeformRingˣ) (g : QGen) : ev q u (qGen q g) = evGen q u g := by
  simp [ev, qGen]

private def mkDual (a b : ℚ) : DualNumber ℚ :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

private lemma mkDual_fst (a b : ℚ) : (mkDual a b).fst = a := by
  simp [mkDual]

private lemma mkDual_snd (a b : ℚ) : (mkDual a b).snd = b := by
  simp [mkDual]

private lemma mkDual_add (a b c d : ℚ) : mkDual a b + mkDual c d = mkDual (a + c) (b + d) := by
  apply TrivSqZeroExt.ext <;> simp [mkDual]

private lemma mkDual_mul (a b c d : ℚ) :
    mkDual a b * mkDual c d = mkDual (a * c) (a * d + b * c) := by
  apply TrivSqZeroExt.ext <;> simp [mkDual]

private def evClDualGen (β : ℚ) : AffGen → Matrix (Fin 2) (Fin 2) (DualNumber ℚ)
  | .loop k 0 => !![0, mkDual 1 (2 * β * (k : ℚ)); 0, 0]
  | .loop k 1 => !![0, 0; mkDual 1 (2 * β * (k : ℚ)), 0]
  | .loop k 2 => !![mkDual 1 (2 * β * (k : ℚ)), 0; 0, -mkDual 1 (2 * β * (k : ℚ))]
  | .central => 0

private def evClDual (β : ℚ) : UAffSl2 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) (DualNumber ℚ) :=
  RingQuot.liftAlgHom ℚ
    ⟨FreeAlgebra.lift ℚ (evClDualGen β), by
      intro x y h
      cases h with
      | ef k m =>
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> (
          simp only [algComm, map_sub, map_mul, map_add, FreeAlgebra.lift_ι_apply,
            evClDualGen, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          split_ifs <;>
            (apply TrivSqZeroExt.ext <;> simp [mkDual, evClDualGen] <;> ring))
      | he k m | hf k m | ee k m | ff k m =>
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> (
          simp only [algComm, map_sub, map_mul, map_smul, map_zero, FreeAlgebra.lift_ι_apply,
            evClDualGen, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          apply TrivSqZeroExt.ext <;> simp [mkDual] <;> ring)
      | hh k m =>
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> (
          simp only [algComm, map_sub, map_mul, FreeAlgebra.lift_ι_apply, evClDualGen,
            Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          split_ifs <;>
            (apply TrivSqZeroExt.ext <;> simp [mkDual, evClDualGen] <;> ring))
      | central_comm g =>
        apply Matrix.ext; intro i j
        simp [algComm, evClDualGen]⟩

private lemma uq_induction {q : DeformRingˣ} {P : UqAffSl2 q → Prop}
    (hr : ∀ r : DeformRing, P (algebraMap DeformRing (UqAffSl2 q) r))
    (hg : ∀ x : QGen, P (qGen q x))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) :
    ∀ Z : UqAffSl2 q, P Z := by
  intro Z
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective DeformRing (UqRel q) Z
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    simpa only [AlgHom.commutes] using hr r
  | grade1 x =>
    exact hg x
  | add a b ha hb =>
    rw [map_add]; exact hadd _ _ ha hb
  | mul a b ha hb =>
    rw [map_mul]; exact hmul _ _ ha hb

private lemma ev_constantCoeff_eq (q u : DeformRingˣ)
    (hu0 : PowerSeries.constantCoeff (u : DeformRing) = 1) (Z : UqAffSl2 q) :
    ∀ i j : Fin 2, PowerSeries.constantCoeff (ev q u Z i j) =
      PowerSeries.constantCoeff (ev q 1 Z i j) := by
  have hui0 := constantCoeff_unit_inv u hu0
  refine uq_induction (P := fun Z => ∀ i j : Fin 2,
      PowerSeries.constantCoeff (ev q u Z i j) = PowerSeries.constantCoeff (ev q 1 Z i j))
    ?_ ?_ ?_ ?_ Z
  · intro r i j
    simp [AlgHom.commutes]
  · intro g i j
    cases g <;> fin_cases i <;> fin_cases j <;>
      simp [ev, qGen, evGen, hu0, hui0]
  · intro a b ha hb i j
    simp [map_add, ha i j, hb i j]
  · intro a b ha hb i j
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private noncomputable def diffDualFun (q : DeformRingˣ) (Z : UqAffSl2 q) :
    Matrix (Fin 2) (Fin 2) (DualNumber ℚ) :=
  Matrix.of fun i j =>
    mkDual (PowerSeries.constantCoeff (ev q 1 Z i j))
      (PowerSeries.coeff 1 (ev q (q ^ 2) Z i j) - PowerSeries.coeff 1 (ev q 1 Z i j))

private noncomputable def diffDualHom (q : DeformRingˣ)
    (hq0 : PowerSeries.constantCoeff (q : DeformRing) = 1) :
    UqAffSl2 q →ₐ[ℚ] Matrix (Fin 2) (Fin 2) (DualNumber ℚ) where
  toFun := diffDualFun q
  map_one' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (apply TrivSqZeroExt.ext <;> simp [diffDualFun, mkDual])
  map_mul' a b := by
    have hq20 : PowerSeries.constantCoeff ((q ^ 2 : DeformRingˣ) : DeformRing) = 1 := by
      simp [hq0]
    apply Matrix.ext; intro i j
    simp only [diffDualFun, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      mkDual_mul, mkDual_add, map_mul, map_add, coeff_one_mul,
      ev_constantCoeff_eq q (q ^ 2) hq20]
    apply TrivSqZeroExt.ext
    · simp only [mkDual_fst]
    · simp only [mkDual_snd]; ring
  map_zero' := by
    apply Matrix.ext; intro i j
    apply TrivSqZeroExt.ext <;> simp [diffDualFun, mkDual]
  map_add' a b := by
    apply Matrix.ext; intro i j
    simp only [diffDualFun, Matrix.add_apply, Matrix.of_apply, mkDual_add, map_add]
    apply TrivSqZeroExt.ext
    · simp only [mkDual_fst]
    · simp only [mkDual_snd]; ring
  commutes' r := by
    have h1 : algebraMap ℚ (UqAffSl2 q) r =
        algebraMap DeformRing (UqAffSl2 q) (PowerSeries.C r) := rfl
    rw [h1]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (apply TrivSqZeroExt.ext <;>
        simp [diffDualFun, mkDual, Algebra.algebraMap_eq_smul_one])

private lemma diffDualHom_eq_evClDual_comp_spec (q : DeformRingˣ)
    (hq0 : PowerSeries.constantCoeff (q : DeformRing) = 1)
    (s : UqAffSl2 q →ₐ[ℚ] UAffSl2) (hs : IsSpec q s) :
    diffDualHom q hq0 = (evClDual (PowerSeries.coeff 1 (q : DeformRing))).comp s := by
  have hi0 := constantCoeff_unit_inv q hq0
  have hq2_1 : PowerSeries.coeff 1 ((q : DeformRing) ^ 2) =
      2 * PowerSeries.coeff 1 (q : DeformRing) := coeff_one_sq q hq0
  have hqi2_1 : PowerSeries.coeff 1 (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) =
      -(2 * PowerSeries.coeff 1 (q : DeformRing)) := coeff_one_inv_sq q hq0
  apply AlgHom.ext
  intro Z
  apply Matrix.ext
  refine uq_induction (P := fun Z => ∀ i j : Fin 2,
      (diffDualHom q hq0 Z) i j = ((evClDual (PowerSeries.coeff 1 (q : DeformRing))).comp s Z) i j)
    ?_ ?_ ?_ ?_ Z
  · intro r i j
    simp only [AlgHom.comp_apply, hs.1 r, map_smul, map_one]
    fin_cases i <;> fin_cases j <;>
      (apply TrivSqZeroExt.ext <;>
        simp [diffDualHom, diffDualFun, mkDual, Algebra.algebraMap_eq_smul_one])
  · intro g i j
    simp only [AlgHom.comp_apply, hs.2 g]
    cases g <;> fin_cases i <;> fin_cases j <;>
      (apply TrivSqZeroExt.ext <;>
        simp [diffDualHom, diffDualFun, mkDual, ev_qGen, evGen, specGen, evClDual, clGen,
          evClDualGen, hq0, hi0, hq2_1, hqi2_1])
  · intro a b ha hb i j
    simp only [map_add, Matrix.add_apply]
    exact congrArg₂ (· + ·) (ha i j) (hb i j)
  · intro a b ha hb i j
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· * ·) (ha i 0) (hb 0 j))
      (congrArg₂ (· * ·) (ha i 1) (hb 1 j))

/-! ### 5. Tensor product evaluation on `V_{q²} ⊗ V₁` and singlet vector `vSing` -/

private noncomputable def kronLeftFun (A : Matrix (Fin 2) (Fin 2) DeformRing) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) DeformRing :=
  Matrix.of fun p r => if p.2 = r.2 then A p.1 r.1 else 0

private noncomputable def kronRightFun (B : Matrix (Fin 2) (Fin 2) DeformRing) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) DeformRing :=
  Matrix.of fun p r => if p.1 = r.1 then B p.2 r.2 else 0

private noncomputable def kronLeft :
    Matrix (Fin 2) (Fin 2) DeformRing →ₐ[DeformRing]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) DeformRing where
  toFun := kronLeftFun
  map_one' := by
    apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h2 : i2 = j2 <;> by_cases h1 : i1 = j1 <;>
      simp [kronLeftFun, Matrix.one_apply, h1, h2]
  map_mul' A B := by
    apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [kronLeftFun, Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    fin_cases i2 <;> fin_cases j2 <;> simp
  map_zero' := by apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kronLeftFun]
  map_add' A B := by
    apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h : i2 = j2 <;> simp [kronLeftFun, h]
  commutes' c := by
    apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h2 : i2 = j2 <;> by_cases h1 : i1 = j1 <;>
      simp [kronLeftFun, Algebra.algebraMap_eq_smul_one, h1, h2]

private noncomputable def kronRight :
    Matrix (Fin 2) (Fin 2) DeformRing →ₐ[DeformRing]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) DeformRing where
  toFun := kronRightFun
  map_one' := by
    apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;>
      simp [kronRightFun, Matrix.one_apply, h1, h2]
  map_mul' A B := by
    apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [kronRightFun, Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    fin_cases i1 <;> fin_cases j1 <;> simp
  map_zero' := by apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kronRightFun]
  map_add' A B := by
    apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h : i1 = j1 <;> simp [kronRightFun, h]
  commutes' c := by
    apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;>
      simp [kronRightFun, Algebra.algebraMap_eq_smul_one, h1, h2]

private lemma kronLeft_apply (A : Matrix (Fin 2) (Fin 2) DeformRing)
    (p r : Fin 2 × Fin 2) :
    kronLeft A p r = if p.2 = r.2 then A p.1 r.1 else 0 := rfl

private lemma kronRight_apply (B : Matrix (Fin 2) (Fin 2) DeformRing)
    (p r : Fin 2 × Fin 2) :
    kronRight B p r = if p.1 = r.1 then B p.2 r.2 else 0 := rfl

private lemma kronLeft_comm_kronRight (A B : Matrix (Fin 2) (Fin 2) DeformRing) :
    kronLeft A * kronRight B = kronRight B * kronLeft A := by
  apply Matrix.ext; rintro ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, kronLeft_apply, kronRight_apply]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> simp <;> ring

private noncomputable def evTen (q : DeformRingˣ) :
    UqAffSl2 q ⊗[DeformRing] UqAffSl2 q →ₐ[DeformRing]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) DeformRing :=
  Algebra.TensorProduct.lift (kronLeft.comp (ev q (q ^ 2))) (kronRight.comp (ev q 1))
    (fun _ _ => kronLeft_comm_kronRight _ _)

private lemma evTen_tmul_apply (q : DeformRingˣ) (a b : UqAffSl2 q)
    (i1 i2 j1 j2 : Fin 2) :
    evTen q (a ⊗ₜ[DeformRing] b) (i1, i2) (j1, j2) =
      ev q (q ^ 2) a i1 j1 * ev q 1 b i2 j2 := by
  have hlift : evTen q (a ⊗ₜ[DeformRing] b) =
      kronLeft (ev q (q ^ 2) a) * kronRight (ev q 1 b) :=
    Algebra.TensorProduct.lift_tmul _ _ _ a b
  rw [hlift, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, kronLeft_apply, kronRight_apply]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> simp

private noncomputable def vSing (q : DeformRingˣ) : Fin 2 × Fin 2 → DeformRing
  | (0, 1) => 1
  | (1, 0) => -(q : DeformRing)
  | _ => 0

private lemma evTen_comul_vSing (q : DeformRingˣ)
    (Δ : UqAffSl2 q →ₐ[DeformRing] UqAffSl2 q ⊗[DeformRing] UqAffSl2 q)
    (hΔ : IsComul q Δ) (Z : UqAffSl2 q) :
    ∃ c : DeformRing, (evTen q (Δ Z)).mulVec (vSing q) = c • vSing q := by
  have hq : (q : DeformRing) * ((q⁻¹ : DeformRingˣ) : DeformRing) = 1 := q.mul_inv
  have hq' : ((q⁻¹ : DeformRingˣ) : DeformRing) * (q : DeformRing) = 1 := q.inv_mul
  refine uq_induction (P := fun Z => ∃ c : DeformRing,
      (evTen q (Δ Z)).mulVec (vSing q) = c • vSing q) ?_ ?_ ?_ ?_ Z
  · intro r
    refine ⟨r, ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  · intro g
    rw [hΔ g]
    cases g
    · refine ⟨0, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, map_add, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, evTen_tmul_apply, Pi.smul_apply, zero_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen]
      ring
    · refine ⟨0, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, map_add, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, evTen_tmul_apply, Pi.smul_apply, zero_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen]
    · refine ⟨0, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, map_add, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, evTen_tmul_apply, Pi.smul_apply, zero_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen]
      linear_combination -(1 + (q : DeformRing) * ((q⁻¹ : DeformRingˣ) : DeformRing)) * hq
    · refine ⟨0, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, map_add, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, evTen_tmul_apply, Pi.smul_apply, zero_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen]
    · refine ⟨1, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        evTen_tmul_apply, Pi.smul_apply, one_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen, hq, hq']
    · refine ⟨1, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        evTen_tmul_apply, Pi.smul_apply, one_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen, hq, hq']
    · refine ⟨1, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        evTen_tmul_apply, Pi.smul_apply, one_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen, hq, hq']
    · refine ⟨1, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        evTen_tmul_apply, Pi.smul_apply, one_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen, hq, hq']
    · refine ⟨0, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, map_add, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, evTen_tmul_apply, Pi.smul_apply, zero_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen, hq']
    · refine ⟨0, ?_⟩
      funext ⟨i1, i2⟩
      simp only [comulGen, map_add, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.add_apply, evTen_tmul_apply, Pi.smul_apply, zero_smul]
      fin_cases i1 <;> fin_cases i2 <;> simp [vSing, ev_qGen, evGen, hq']
  · intro a b ⟨ca, hca⟩ ⟨cb, hcb⟩
    refine ⟨ca + cb, ?_⟩
    rw [map_add, map_add, Matrix.add_mulVec, hca, hcb, add_smul]
  · intro a b ⟨ca, hca⟩ ⟨cb, hcb⟩
    refine ⟨ca * cb, ?_⟩
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, hcb, Matrix.mulVec_smul, hca,
      smul_smul, mul_comm]

private lemma evTen_comul_vSing_zero_zero (q : DeformRingˣ)
    (Δ : UqAffSl2 q →ₐ[DeformRing] UqAffSl2 q ⊗[DeformRing] UqAffSl2 q)
    (hΔ : IsComul q Δ) (Z : UqAffSl2 q) :
    (evTen q (Δ Z)).mulVec (vSing q) (0, 0) = 0 := by
  obtain ⟨c, hc⟩ := evTen_comul_vSing q Δ hΔ Z
  rw [hc]
  simp [vSing]

private lemma evTen_comul_vSing_one_one (q : DeformRingˣ)
    (Δ : UqAffSl2 q →ₐ[DeformRing] UqAffSl2 q ⊗[DeformRing] UqAffSl2 q)
    (hΔ : IsComul q Δ) (Z : UqAffSl2 q) :
    (evTen q (Δ Z)).mulVec (vSing q) (1, 1) = 0 := by
  obtain ⟨c, hc⟩ := evTen_comul_vSing q Δ hΔ Z
  rw [hc]
  simp [vSing]

/-! ### 6. Final contradiction for every `l ≥ 2` -/

private lemma no_deform_ge_two (l : ℕ) (hl : 2 ≤ l) :
    ¬ ∃ (q q' : DeformRingˣ),
        PowerSeries.constantCoeff (q : DeformRing) = 1 ∧
        PowerSeries.coeff 1 (q : DeformRing) ≠ 0 ∧
        PowerSeries.constantCoeff (q' : DeformRing) = 1 ∧
        ∃ Φ : UqAffSl2 q' →ₐ[DeformRing] UqAffSl2 q,
          (∀ (Δ' : UqAffSl2 q' →ₐ[DeformRing] UqAffSl2 q' ⊗[DeformRing] UqAffSl2 q')
             (Δ : UqAffSl2 q →ₐ[DeformRing] UqAffSl2 q ⊗[DeformRing] UqAffSl2 q),
            IsComul q' Δ' → IsComul q Δ →
              Δ.comp Φ = (Algebra.TensorProduct.map Φ Φ).comp Δ') ∧
          (∀ (s' : UqAffSl2 q' →ₐ[ℚ] UAffSl2) (s : UqAffSl2 q →ₐ[ℚ] UAffSl2)
             (ψ : UAffSl2 →ₐ[ℚ] UAffSl2),
            IsSpec q' s' → IsSpec q s → IsPhiMap l ψ →
              s.comp (Φ.restrictScalars ℚ) = ψ.comp s') := by
  rintro ⟨q, q', hq0, hq1, hq'0, Φ, hcomul, hspec⟩
  set β : ℚ := PowerSeries.coeff 1 (q : DeformRing)
  set α : ℚ := PowerSeries.coeff 1 (q' : DeformRing)
  have hΔ := mkComul_isComul q
  have hΔ' := mkComul_isComul q'
  have hs := mkSpec_isSpec q hq0
  have hs' := mkSpec_isSpec q' hq'0
  have hψ := mkPhiMap_isPhiMap l (by omega)
  have hΔΦ := hcomul (mkComul q') (mkComul q) hΔ' hΔ
  have hsΦ := hspec (mkSpec q' hq'0) (mkSpec q hq0) (mkPhiMap l (by omega)) hs' hs hψ
  have hθ := diffDualHom_eq_evClDual_comp_spec q hq0 (mkSpec q hq0) hs
  have hq20 : PowerSeries.constantCoeff ((q ^ 2 : DeformRingˣ) : DeformRing) = 1 := by
    simp [hq0]
  have hθΦ : ∀ g : QGen,
      diffDualHom q hq0 (Φ (qGen q' g)) =
        evClDual β (mkPhiMap l (by omega) (specGen g)) := by
    intro g
    have h1 := congrArg (fun f => f (Φ (qGen q' g))) hθ
    simp only [AlgHom.comp_apply] at h1
    have h2 := congrArg (fun f => f (qGen q' g)) hsΦ
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hs'.2 g] at h2
    rw [h1, h2]
  have hE1_dual : diffDualHom q hq0 (Φ (qGen q' .E1)) = !![0, 1; 0, 0] := by
    rw [hθΦ .E1]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      (apply TrivSqZeroExt.ext <;>
        simp [specGen, mkPhiMap, phiGen, clGen, evClDual, evClDualGen, mkDual])
  have hE0_dual : diffDualHom q hq0 (Φ (qGen q' .E0)) =
      !![0, 0; mkDual 1 (2 * β * (l : ℚ)), 0] := by
    rw [hθΦ .E0]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      (apply TrivSqZeroExt.ext <;>
        simp [specGen, mkPhiMap, phiGen, clGen, evClDual, evClDualGen, mkDual])
  have hK1_dual : diffDualHom q hq0 (Φ (qGen q' .K1)) = 1 := by
    rw [hθΦ .K1]
    simp [specGen]
  have hK0_dual : diffDualHom q hq0 (Φ (qGen q' .K0)) = 1 := by
    rw [hθΦ .K0]
    simp [specGen]
  have hL1_dual : diffDualHom q hq0 (Φ (qGen q' .L1)) = !![1, 0; 0, -1] := by
    rw [hθΦ .L1]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      (apply TrivSqZeroExt.ext <;>
        simp [specGen, mkPhiMap, phiGen, clGen, evClDual, evClDualGen, mkDual])
  have hL0_dual : diffDualHom q hq0 (Φ (qGen q' .L0)) = !![-1, 0; 0, 1] := by
    rw [hθΦ .L0]
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      (apply TrivSqZeroExt.ext <;>
        simp [specGen, mkPhiMap, phiGen, clGen, evClDual, evClDualGen, mkDual])
  have hK1_c1 : ∀ i j : Fin 2,
      PowerSeries.coeff 1 (ev q 1 (Φ (qGen q' .K1)) i j) =
        α * PowerSeries.constantCoeff (ev q 1 (Φ (qGen q' .L1)) i j) := by
    intro i j
    have hK1_add : qGen q' .K1 = 1 + ((q' : DeformRing) - 1) • qGen q' .L1 := by
      have h := congrArg (fromUqWrap q') (eq_add_of_sub_eq' (w_k1_def q'))
      rw [map_add, map_one, map_smul] at h
      exact h
    have hrel := congrArg (fun x => ev q 1 (Φ x) i j) hK1_add
    simp only [map_add, map_one, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hrel
    have h1 := congrArg (PowerSeries.coeff 1) hrel
    have h1_one : PowerSeries.coeff 1 ((1 : Matrix (Fin 2) (Fin 2) DeformRing) i j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp
    rw [map_add, h1_one, zero_add, coeff_one_mul, map_sub, map_one, hq'0, sub_self, zero_mul,
      zero_add, map_sub, PowerSeries.coeff_one] at h1
    simp only [one_ne_zero, ↓reduceIte, sub_zero] at h1
    exact h1
  have hK0_c1 : ∀ i j : Fin 2,
      PowerSeries.coeff 1 (ev q 1 (Φ (qGen q' .K0)) i j) =
        α * PowerSeries.constantCoeff (ev q 1 (Φ (qGen q' .L0)) i j) := by
    intro i j
    have hK0_add : qGen q' .K0 = 1 + ((q' : DeformRing) - 1) • qGen q' .L0 := by
      have h := congrArg (fromUqWrap q') (eq_add_of_sub_eq' (w_k0_def q'))
      rw [map_add, map_one, map_smul] at h
      exact h
    have hrel := congrArg (fun x => ev q 1 (Φ x) i j) hK0_add
    simp only [map_add, map_one, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hrel
    have h1 := congrArg (PowerSeries.coeff 1) hrel
    have h1_one : PowerSeries.coeff 1 ((1 : Matrix (Fin 2) (Fin 2) DeformRing) i j) = 0 := by
      fin_cases i <;> fin_cases j <;> simp
    rw [map_add, h1_one, zero_add, coeff_one_mul, map_sub, map_one, hq'0, sub_self, zero_mul,
      zero_add, map_sub, PowerSeries.coeff_one] at h1
    simp only [one_ne_zero, ↓reduceIte, sub_zero] at h1
    exact h1
  have h_c0 : ∀ Z i j, PowerSeries.constantCoeff (ev q 1 Z i j) =
      (diffDualHom q hq0 Z i j).fst := by
    intro Z i j; simp [diffDualHom, diffDualFun, mkDual_fst]
  have h_diff : ∀ Z i j, PowerSeries.coeff 1 (ev q (q ^ 2) Z i j) =
      PowerSeries.coeff 1 (ev q 1 Z i j) + (diffDualHom q hq0 Z i j).snd := by
    intro Z i j
    simp only [diffDualHom, diffDualFun, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.of_apply, mkDual_snd]
    ring
  have hβ : PowerSeries.coeff 1 (q : DeformRing) = β := rfl
  have heq1 : α - β = 0 := by
    have hz := evTen_comul_vSing_zero_zero q (mkComul q) hΔ (Φ (qGen q' .E1))
    have hΔE1 : mkComul q (Φ (qGen q' .E1)) =
        Φ (qGen q' .E1) ⊗ₜ[DeformRing] 1 + Φ (qGen q' .K1) ⊗ₜ[DeformRing] Φ (qGen q' .E1) := by
      have h1 := congrArg (fun f => f (qGen q' .E1)) hΔΦ
      simp only [AlgHom.comp_apply, hΔ' .E1, comulGen, map_add,
        Algebra.TensorProduct.map_tmul, map_one] at h1
      exact h1
    rw [hΔE1] at hz
    have hc1 := congrArg (PowerSeries.coeff 1) hz
    simp only [map_add, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.add_apply, evTen_tmul_apply, vSing, mul_zero, mul_one, mul_neg, map_zero, map_neg,
      map_one, Matrix.one_apply, add_zero, zero_add, Fin.isValue,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      coeff_one_mul, ev_constantCoeff_eq q (q ^ 2) hq20] at hc1
    simp [h_diff, h_c0, hK1_c1, hE1_dual, hK1_dual, hL1_dual, hq0, hβ] at hc1
    linarith
  have heq2 : 2 * (l : ℚ) * β - α - β = 0 := by
    have hz := evTen_comul_vSing_one_one q (mkComul q) hΔ (Φ (qGen q' .E0))
    have hΔE0 : mkComul q (Φ (qGen q' .E0)) =
        Φ (qGen q' .E0) ⊗ₜ[DeformRing] 1 + Φ (qGen q' .K0) ⊗ₜ[DeformRing] Φ (qGen q' .E0) := by
      have h1 := congrArg (fun f => f (qGen q' .E0)) hΔΦ
      simp only [AlgHom.comp_apply, hΔ' .E0, comulGen, map_add,
        Algebra.TensorProduct.map_tmul, map_one] at h1
      exact h1
    rw [hΔE0] at hz
    have hc1 := congrArg (PowerSeries.coeff 1) hz
    simp only [map_add, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.add_apply, evTen_tmul_apply, vSing, mul_zero, mul_one, mul_neg, map_zero, map_neg,
      map_one, Matrix.one_apply, add_zero, zero_add, Fin.isValue,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      coeff_one_mul, ev_constantCoeff_eq q (q ^ 2) hq20] at hc1
    simp [ev_constantCoeff_eq q (q ^ 2) hq20, h_diff, h_c0, hK0_c1, hE0_dual, hK0_dual, hL0_dual,
      hq0, hβ, mkDual_fst, mkDual_snd] at hc1
    linarith
  have hlq : (2 : ℚ) ≤ (l : ℚ) := by exact_mod_cast hl
  have hβ0 : (2 * (l : ℚ) - 2) * β = 0 := by linarith
  have hpos : (2 * (l : ℚ) - 2) ≠ 0 := by linarith
  exact hq1 ((mul_eq_zero.mp hβ0).resolve_left hpos)
end Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77092.main) := by
  intro h
  exact no_deform_ge_two 2 (le_refl 2) (h 2 (by omega))
