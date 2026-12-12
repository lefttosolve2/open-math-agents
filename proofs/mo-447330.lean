import OMAStatements.S_mo_447330

open PowerSeries OMA.S_mo_447330

private theorem powerSum_constant {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : ℚ) (u : ℕ → R) : (powerSumSeries q u).constantCoeff = 0 := by
  simp [powerSumSeries, ← coeff_zero_eq_constantCoeff_apply]

private theorem powerSum_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (g : R →ₐ[ℚ] S) (q : ℚ) (u : ℕ → R) :
    (powerSumSeries q u).map g.toRingHom = powerSumSeries q (g ∘ u) := by
  ext j
  by_cases hj : j = 0 <;> simp [powerSumSeries, coeff_map, hj, g.commutes]

private theorem partition_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (g : R →ₐ[ℚ] S)
    (F : PowerSeries ℚ) (q : ℚ) (u : ℕ → R) :
    (partitionSeries F q u).map g.toRingHom = partitionSeries F q (g ∘ u) := by
  unfold partitionSeries
  calc
    _ = ((F.map (algebraMap ℚ R)).map g.toRingHom).subst
          ((powerSumSeries q u).map g.toRingHom) :=
      map_subst (.of_constantCoeff_zero' (powerSum_constant q u)) _
    _ = _ := by
      rw [powerSum_map]
      congr 1
      ext j
      simp only [coeff_map]
      exact g.commutes _

private theorem powerSum_periodic {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (hm : 0 < m) (q : ℚ) (u : ℕ → R) :
    powerSumSeries q (periodicVariables m u) =
      (powerSumSeries (q / m) u).subst ((X : PowerSeries R) ^ m) := by
  ext j
  rw [coeff_subst_X_pow hm.ne']
  by_cases hd : m ∣ j
  · obtain ⟨k, rfl⟩ := hd
    have hk : m * k / m = k := Nat.mul_div_cancel_left k hm
    simp only [dvd_mul_right, if_true, Algebra.algebraMap_self_apply, hk, powerSumSeries,
      coeff_mk, periodicVariables]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [Nat.mul_ne_zero hm.ne' hk0, hk0, if_false, Nat.cast_mul, div_div]
  · simp [hd, powerSumSeries, periodicVariables]

private theorem sample_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries ℚ) (m : ℕ) (hm : 0 < m) (q : ℚ) (u : ℕ → R) :
    sample F m q u = partitionSeries F (q / m) u := by
  have heval :
      (MvPolynomial.aeval (periodicVariables m u) :
        MvPolynomial ℕ ℚ →ₐ[ℚ] R) ∘ MvPolynomial.X = periodicVariables m u := by
    funext i
    simp
  have hmap := partition_map (MvPolynomial.aeval (periodicVariables m u)) F q
    (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
  rw [heval] at hmap
  have hsubst :
      partitionSeries F q (periodicVariables m u) =
        (partitionSeries F (q / m) u).subst ((X : PowerSeries R) ^ m) := by
    unfold partitionSeries
    rw [powerSum_periodic m hm q u, subst_comp_subst_apply
      (.of_constantCoeff_zero' (powerSum_constant (q / m) u)) (.X_pow hm.ne')]
  ext n
  simp only [sample, coeff_mk]
  change coeff (m * n)
    ((partitionSeries F q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)).map
      (MvPolynomial.aeval (periodicVariables m u)).toRingHom) = _
  rw [hmap, hsubst, coeff_subst_X_pow hm.ne']
  simp [Nat.mul_div_cancel_left n hm]

private theorem powerSum_mul_index {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (hm : 0 < m) (q : ℚ) (u : ℕ → R) :
    ((m : R) • powerSumSeries (q / m) u : PowerSeries R) = powerSumSeries q u := by
  ext j
  by_cases hj : j = 0
  · simp [hj, powerSumSeries]
  · simp only [coeff_smul, powerSumSeries, coeff_mk, hj, if_false, smul_eq_mul, ← mul_assoc]
    rw [← map_natCast (algebraMap ℚ R) m, ← map_mul]
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    congr 2
    rw [← mul_div_assoc, mul_div_cancel₀ _ hmQ]

private theorem sample_scaled {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries ℚ) (u : ℕ → R) (q : ℚ) (m : ℕ) (hm : 0 < m) :
    sample F m q (fun j => (m : R) * u j) = partitionSeries F q u := by
  have hscale : powerSumSeries (q / m) (fun j => (m : R) * u j) =
      (m : R) • powerSumSeries (q / m) u := by
    ext j
    by_cases hj : j = 0 <;> simp [powerSumSeries, hj, mul_left_comm]
  rw [sample_eq _ m hm q, partitionSeries, hscale, powerSum_mul_index m hm q u]
  rfl

private theorem sample_exp_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (u : ℕ → R) (q : ℚ) (m : ℕ) (hm : 0 < m) :
    (sample (PowerSeries.exp ℚ) m q u) ^ m = partitionSeries (PowerSeries.exp ℚ) q u := by
  rw [sample_eq _ m hm q u]
  unfold partitionSeries
  rw [map_exp, ← subst_pow (.of_constantCoeff_zero' (powerSum_constant (q / m) u)),
    exp_pow_eq_rescale_exp, rescale_eq_subst,
    subst_comp_subst_apply (.smul_X' (m : R))
      (.of_constantCoeff_zero' (powerSum_constant (q / m) u)),
    subst_smul (.of_constantCoeff_zero' (powerSum_constant (q / m) u)),
    subst_X (.of_constantCoeff_zero' (powerSum_constant (q / m) u)),
    powerSum_mul_index m hm q u]

private theorem sample_exp_constant {R : Type*} [CommRing R] [Algebra ℚ R]
    (u : ℕ → R) (q : ℚ) (k : ℕ) (hk : 0 < k) :
    (sample (PowerSeries.exp ℚ) k q u).constantCoeff = 1 := by
  rw [sample_eq _ k hk q u, partitionSeries, map_exp, ← coeff_zero_eq_constantCoeff_apply,
    coeff_subst' (.of_constantCoeff_zero' (powerSum_constant (q / k) u))]
  rw [finsum_eq_single _ 0]
  · simp
  · intro j hj
    simp [coeff_zero_eq_constantCoeff_apply, powerSum_constant, zero_pow hj]

private theorem eq_of_normalized_pow_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {A B : PowerSeries R} (hA : A.constantCoeff = 1) (hB : B.constantCoeff = 1)
    {k : ℕ} (hk : 0 < k) (hpow : A ^ k = B ^ k) : A = B := by
  have factor (j : ℕ) :
      ∃ G : PowerSeries R, A ^ j - B ^ j = (A - B) * G ∧ G.constantCoeff = (j : R) := by
    induction j with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨G, hG, hC⟩ := ih
      refine ⟨A ^ j + B * G, ?_, ?_⟩
      · calc
          A ^ (j + 1) - B ^ (j + 1) = (A - B) * A ^ j + B * (A ^ j - B ^ j) := by
            rw [pow_succ, pow_succ]
            ring
          _ = _ := by rw [hG]; ring
      · simp [hA, hB, hC, Nat.cast_succ, add_comm]
  obtain ⟨G, hG, hC⟩ := factor k
  have hunit : IsUnit G := isUnit_iff_constantCoeff.mpr (by
    rw [hC, ← map_natCast (algebraMap ℚ R) k]
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    exact (isUnit_iff_ne_zero.mpr hkQ).map (algebraMap ℚ R))
  have hzero : (A - B) * G = 0 := hG.symm.trans (sub_eq_zero.mpr hpow)
  obtain ⟨v, rfl⟩ := hunit
  have hcancel := congrArg (fun p : PowerSeries R => p * ↑v⁻¹) hzero
  exact sub_eq_zero.mp (by simpa [mul_assoc] using hcancel)

private theorem universal_weighted (F : PowerSeries ℚ) (q : ℚ) (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (fun j : ℕ => j)
      (coeff n (partitionSeries F q (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))) n := by
  classical
  let U : ℕ → MvPolynomial ℕ ℚ := MvPolynomial.X
  let P := powerSumSeries q U
  let F' := F.map (algebraMap ℚ (MvPolynomial ℕ ℚ))
  have hP (j : ℕ) :
      (coeff j P).IsWeightedHomogeneous (fun i : ℕ => i) j := by
    by_cases hj : j = 0
    · simpa [P, powerSumSeries, hj] using
        MvPolynomial.isWeightedHomogeneous_zero ℚ (fun i : ℕ => i) j
    · simpa [P, powerSumSeries, hj, U, MvPolynomial.algebraMap_eq] using
        (MvPolynomial.isWeightedHomogeneous_X (R := ℚ) (fun i : ℕ => i) j).C_mul
          (q / j)
  have hpow (k j : ℕ) :
      (coeff j (P ^ k)).IsWeightedHomogeneous (fun i : ℕ => i) j := by
    induction k generalizing j with
    | zero =>
      by_cases hj : j = 0
      · subst j
        simpa using MvPolynomial.isWeightedHomogeneous_one ℚ (fun i : ℕ => i)
      · simpa [coeff_one, hj] using
          MvPolynomial.isWeightedHomogeneous_zero ℚ (fun i : ℕ => i) j
    | succ k ih =>
      rw [pow_succ, coeff_mul]
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro i hi
      simpa only [Finset.HasAntidiagonal.mem_antidiagonal.mp hi] using (ih i.1).mul (hP i.2)
  have hsubst : HasSubst P := .of_constantCoeff_zero' (powerSum_constant q U)
  change (coeff n (F'.subst P)).IsWeightedHomogeneous (fun i : ℕ => i) n
  rw [coeff_subst' hsubst, finsum_eq_sum _ (coeff_subst_finite' hsubst F' n)]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro k _
  change MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i)
    (coeff k (F.map (algebraMap ℚ (MvPolynomial ℕ ℚ))) * coeff n (P ^ k)) n
  rw [coeff_map, MvPolynomial.algebraMap_eq]
  exact (hpow k n).C_mul (coeff k F)

section Inversion

variable {R : Type*} [CommRing R]

private theorem substProof {Y : PowerSeries R} (hY : Y.constantCoeff = 0) :
    HasSubst Y := .of_constantCoeff_zero' hY

private theorem zero_mul_right {Y : PowerSeries R} (hY : Y.constantCoeff = 0)
    (P : PowerSeries R) : (Y * P).constantCoeff = 0 := by
  simp [hY]

private theorem zero_x_pow {m : ℕ} (hm : 0 < m) :
    ((X : PowerSeries R) ^ m).constantCoeff = 0 := by
  simp [zero_pow hm.ne']

private theorem unitSubst_val (U : (PowerSeries R)ˣ) (Y : PowerSeries R)
    (hY : Y.constantCoeff = 0) : (unitSubst U Y hY).val = U.val.subst Y :=
  congrFun (coe_substAlgHom (substProof hY)) U.val

private theorem unitSubst_inv (U : (PowerSeries R)ˣ) (Y : PowerSeries R)
    (hY : Y.constantCoeff = 0) : unitSubst U⁻¹ Y hY = (unitSubst U Y hY)⁻¹ :=
  map_inv (Units.map (PowerSeries.substAlgHom (R := R) (substProof hY)).toRingHom.toMonoidHom) U

private theorem unitSubst_zpow (U : (PowerSeries R)ˣ) (k : ℤ) (Y : PowerSeries R)
    (hY : Y.constantCoeff = 0) : unitSubst (U ^ k) Y hY = (unitSubst U Y hY) ^ k :=
  map_zpow (Units.map (PowerSeries.substAlgHom (R := R) (substProof hY)).toRingHom.toMonoidHom) U k

private theorem unitSubst_comp (U : (PowerSeries R)ˣ) (P Q : PowerSeries R)
    (hP : P.constantCoeff = 0) (hQ : Q.constantCoeff = 0) :
    unitSubst (unitSubst U P hP) Q hQ =
      unitSubst U (P.subst Q) (constantCoeff_subst_eq_zero hQ P hP) := by
  apply Units.ext
  rw [unitSubst_val (unitSubst U P hP) Q hQ, unitSubst_val U P hP,
    unitSubst_val U (P.subst Q) (constantCoeff_subst_eq_zero hQ P hP)]
  exact subst_comp_subst_apply (substProof hP) (substProof hQ) U.val

private theorem unitSubst_congr (U : (PowerSeries R)ˣ) {P Q : PowerSeries R}
    {hP : P.constantCoeff = 0} {hQ : Q.constantCoeff = 0} (h : P = Q) :
    unitSubst U P hP = unitSubst U Q hQ := by
  subst Q
  rfl

private theorem unitSubst_x (U : (PowerSeries R)ˣ) :
    unitSubst U X constantCoeff_X = U := by
  apply Units.ext
  rw [unitSubst_val, X_subst]

private theorem revert_zero (F : PowerSeries R) (hF : coeff 1 F = 1) :
    (revertSeries F hF).constantCoeff = 0 :=
  constantCoeff_substInvOfIsUnit F _

private theorem revert_right (F : PowerSeries R) (hF₀ : F.constantCoeff = 0)
    (hF₁ : coeff 1 F = 1) : F.subst (revertSeries F hF₁) = X :=
  subst_substInvOfIsUnit_right F hF₀ _

private theorem revert_left (F : PowerSeries R) (hF₀ : F.constantCoeff = 0)
    (hF₁ : coeff 1 F = 1) : (revertSeries F hF₁).subst F = X :=
  subst_substInvOfIsUnit_left F hF₀ _

private theorem reversion_at {G V Z Y : PowerSeries R}
    (hG : G.constantCoeff = 0) (hZ : Z.constantCoeff = 0)
    (hleft : V.subst G = X) (hvalue : G.subst Z = Y) : V.subst Y = Z := by
  calc
    _ = V.subst (G.subst Z) :=
      congrArg (fun W : PowerSeries R => (V.subst W : PowerSeries R)) hvalue.symm
    _ = PowerSeries.subst Z (V.subst G) := by
      rw [subst_comp_subst_apply (R := R) (S := R) (T := R) (substProof hG) (substProof hZ)]
    _ = Z := by rw [hleft, subst_X (substProof hZ)]

variable (H : (PowerSeries R)ˣ) (hH : H.val.constantCoeff = 1) (m : ℤ)

include hH in
private theorem inverseArgument_linear :
    coeff 1 (inverseArgument H m) = 1 := by
  rw [inverseArgument, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  change (Units.map constantCoeff.toMonoidHom (H ^ m)).val = (1 : R)
  rw [map_zpow, show Units.map constantCoeff.toMonoidHom H = 1 from Units.ext hH]
  simp

private theorem benchmarkInput_constant (dual : Bool) (u : ℕ → R) :
    (benchmarkInput dual u).val.constantCoeff = 1 := by
  cases dual <;> simp [benchmarkInput, inversionInput, normalizedUnit, constantCoeff_invOfUnit]

private theorem inverseArgument_zero : (inverseArgument H m).constantCoeff = 0 :=
  zero_mul_right constantCoeff_X _

private theorem inverseArgument_subst (Y : PowerSeries R) (hY : Y.constantCoeff = 0) :
    (inverseArgument H m).subst Y = Y * ((unitSubst H Y hY) ^ m).val := by
  rw [inverseArgument, subst_mul (substProof hY), subst_X (substProof hY),
    ← unitSubst_val (H ^ m) Y hY, unitSubst_zpow]

private theorem inversionFamily_argument :
    let V := inverseReversion H hH m
    V = X * ((inversionFamily H hH m) ^ m).val := by
  dsimp only
  let V := inverseReversion H hH m
  have hV : V.constantCoeff = 0 := revert_zero _ _
  have hr : V * ((unitSubst H V hV) ^ m).val = X := by
    rw [← inverseArgument_subst H m V hV]
    exact revert_right _ (inverseArgument_zero H m) _
  change V = X * ((unitSubst H⁻¹ V hV) ^ m).val
  rw [unitSubst_inv, inv_zpow, ← hr, mul_assoc, Units.mul_inv, mul_one]

set_option maxHeartbeats 400000 in
private theorem evaluated_fixed (Y : PowerSeries R) (hY : Y.constantCoeff = 0)
    (K : (PowerSeries R)ˣ) :
    unitSubst H (Y * (K ^ m).val) (zero_mul_right hY _) = K⁻¹ ↔
      K = unitSubst (inversionFamily H hH m) Y hY := by
  let V := inverseReversion H hH m
  have hV : V.constantCoeff = 0 := revert_zero _ _
  let Z := Y * (K ^ m).val
  have hZ : Z.constantCoeff = 0 := zero_mul_right hY _
  change unitSubst H Z hZ = K⁻¹ ↔ K = unitSubst (unitSubst H⁻¹ V hV) Y hY
  rw [unitSubst_comp H⁻¹ V Y hV hY]
  constructor
  · intro h
    have hG : (inverseArgument H m).subst Z = Y := by
      rw [inverseArgument_subst H m Z hZ, h, inv_zpow]
      change Y * (K ^ m).val * ((K ^ m)⁻¹).val = Y
      rw [mul_assoc, Units.mul_inv, mul_one]
    have hleft : V.subst (inverseArgument H m) = X :=
      revert_left _ (inverseArgument_zero H m) _
    have hVY : V.subst Y = Z :=
      reversion_at (inverseArgument_zero H m) hZ hleft hG
    have hh : unitSubst H⁻¹ Z hZ = K := by rw [unitSubst_inv, h, inv_inv]
    exact hh.symm.trans (unitSubst_congr H⁻¹ hVY.symm)
  · intro h
    have hK : K = unitSubst (inversionFamily H hH m) Y hY := by
      simpa only [inversionFamily, unitSubst_comp] using h
    have hVY : V.subst Y = Z := by
      calc
        _ = (X * ((inversionFamily H hH m) ^ m).val).subst Y :=
          congrArg (fun W : PowerSeries R => W.subst Y) (inversionFamily_argument H hH m)
        _ = Y * (K ^ m).val := by
          rw [subst_mul (substProof hY), subst_X (substProof hY),
            ← unitSubst_val ((inversionFamily H hH m) ^ m) Y hY, unitSubst_zpow, ← hK]
    have hh : unitSubst H⁻¹ Z hZ = K :=
      (unitSubst_congr H⁻¹ hVY.symm).trans h.symm
    rw [unitSubst_inv] at hh
    rw [← hh, inv_inv]

private theorem base_fixed :
    unitSubst H (X * ((inversionFamily H hH m) ^ m).val)
      (zero_mul_right constantCoeff_X _) = (inversionFamily H hH m)⁻¹ := by
  apply (evaluated_fixed H hH m X constantCoeff_X _).mpr
  exact (unitSubst_x _).symm

private theorem constantCoeff_subst_at_zero (f Y : PowerSeries R) (hY : Y.constantCoeff = 0) :
    constantCoeff (f.subst Y : PowerSeries R) = f.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (substProof hY), finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro j hj
    simp [coeff_zero_eq_constantCoeff_apply, hY, zero_pow hj]

private theorem unit_constant_inv (G : (PowerSeries R)ˣ) (hG : G.val.constantCoeff = 1) :
    G⁻¹.val.constantCoeff = 1 := by
  change (Units.map constantCoeff.toMonoidHom G⁻¹).val = _
  rw [map_inv, show Units.map constantCoeff.toMonoidHom G = 1 from Units.ext hG]
  simp

set_option maxHeartbeats 400000 in
private theorem inversionFamily_raising :
    let hi : PowerSeries R := X * (inversionFamily H hH (m + 1)).val
    let lo : PowerSeries R := X * ((inversionFamily H hH m)⁻¹).val
    lo.subst hi = X ∧ hi.subst lo = X := by
  let U := inversionFamily H hH (m + 1)
  let B := inversionFamily H hH m
  let hi : PowerSeries R := X * U.val
  let lo : PowerSeries R := X * B⁻¹.val
  have hhi : hi.constantCoeff = 0 := zero_mul_right constantCoeff_X _
  have hlo : lo.constantCoeff = 0 := zero_mul_right constantCoeff_X _
  have harg : hi * (U ^ m).val = X * (U ^ (m + 1)).val := by
    rw [zpow_add, zpow_one, Units.val_mul, ← mul_assoc]
    change X * U.val * (U ^ m).val = X * (U ^ m).val * U.val
    ring
  have hfixed : U = unitSubst B hi hhi := by
    apply (evaluated_fixed H hH m hi hhi U).mp
    exact (unitSubst_congr H harg).trans (base_fixed H hH (m + 1))
  have hraise : lo.subst hi = X := by
    change (X * B⁻¹.val).subst hi = X
    rw [subst_mul (substProof hhi), subst_X (substProof hhi),
      ← unitSubst_val B⁻¹ hi hhi, unitSubst_inv, ← hfixed]
    change X * U.val * U⁻¹.val = X
    rw [mul_assoc, Units.mul_inv, mul_one]
  have hB : B.val.constantCoeff = 1 := by
    let V := inverseReversion H hH m
    have hV : V.constantCoeff = 0 := revert_zero _ _
    change (unitSubst H⁻¹ V hV).val.constantCoeff = 1
    rw [unitSubst_val, constantCoeff_subst_at_zero _ V hV]
    exact unit_constant_inv H hH
  have hlo₁ : coeff 1 lo = 1 := by
    change coeff 1 (X * B⁻¹.val) = 1
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
    change (Units.map constantCoeff.toMonoidHom B⁻¹).val = _
    rw [map_inv, show Units.map constantCoeff.toMonoidHom B = 1 from Units.ext hB]
    simp
  have heq : (revertSeries lo hlo₁).subst X = hi :=
    reversion_at hlo hhi (revert_left lo hlo hlo₁) hraise
  rw [X_subst] at heq
  change lo.subst hi = X ∧ hi.subst lo = X
  exact ⟨hraise, by rw [← heq]; exact revert_left lo hlo hlo₁⟩

private theorem inversionFamily_periodic (k : ℕ) (hk : 0 < k) :
    let Y : PowerSeries R := X ^ k
    inversionFamily (unitSubst H Y (zero_x_pow hk))
        (by rw [unitSubst_val, constantCoeff_subst_X_pow hk.ne']; simpa using hH) 1 =
      unitSubst (inversionFamily H hH (k : ℤ)) Y (zero_x_pow hk) := by
  let Y : PowerSeries R := X ^ k
  have hY : Y.constantCoeff = 0 := zero_x_pow hk
  let J := unitSubst H Y hY
  have hJ : J.val.constantCoeff = 1 := by
    rw [unitSubst_val, constantCoeff_subst_X_pow hk.ne']
    simpa using hH
  let K := inversionFamily J hJ 1
  change K = unitSubst (inversionFamily H hH (k : ℤ)) Y hY
  apply (evaluated_fixed H hH (k : ℤ) Y hY K).mp
  have h := base_fixed J hJ 1
  simp only [zpow_one] at h
  change unitSubst (unitSubst H Y hY) (X * K.val) (zero_mul_right constantCoeff_X _) = K⁻¹ at h
  rw [unitSubst_comp] at h
  have heq : Y.subst (X * K.val) = Y * (K ^ (k : ℤ)).val := by
    change ((X : PowerSeries R) ^ k).subst (X * K.val) = _
    rw [subst_pow (substProof (zero_mul_right constantCoeff_X _)),
      subst_X (substProof (zero_mul_right constantCoeff_X _)), mul_pow]
    simp [Y]
  exact (unitSubst_congr H heq.symm).trans h

private theorem inversionInput_periodic (k : ℕ) (hk : 0 < k) (u : ℕ → R) :
    inversionInput (periodicVariables k u) = unitSubst (inversionInput u) (X ^ k) (zero_x_pow hk) := by
  apply Units.ext
  rw [unitSubst_val]
  ext n
  rw [coeff_subst_X_pow hk.ne']
  simp only [inversionInput, normalizedUnit, coeff_mk, Algebra.algebraMap_self_apply]
  by_cases hd : k ∣ n
  · obtain ⟨j, rfl⟩ := hd
    simp [periodicVariables, Nat.mul_div_cancel_left j hk, hk.ne']
  · have hn : n ≠ 0 := fun hh => hd (hh ▸ dvd_zero k)
    simp [hn, periodicVariables, hd]

private theorem benchmarkInput_periodic (dual : Bool) (k : ℕ) (hk : 0 < k) (u : ℕ → R) :
    benchmarkInput dual (periodicVariables k u) =
      unitSubst (benchmarkInput dual u) (X ^ k) (zero_x_pow hk) := by
  cases dual <;> simp only [benchmarkInput, Bool.false_eq_true, ↓reduceIte, unitSubst_inv,
    inversionInput_periodic k hk]

private theorem benchmark_laws : benchmarkLaws := by
  intro R _ dual u
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h := inversionFamily_periodic (benchmarkInput dual u) (benchmarkInput_constant dual u) k hk
    dsimp only at h
    have heq : benchmark dual 1 (periodicVariables k u) =
        unitSubst (benchmark dual (k : ℤ) u) (X ^ k) (zero_x_pow hk) := by
      refine Eq.trans ?_ h
      unfold benchmark
      congr 1
      exact benchmarkInput_periodic dual k hk u
    ext n
    rw [benchmarkSample, coeff_mk, heq, unitSubst_val, coeff_subst_X_pow hk.ne']
    simp [Nat.mul_div_cancel_left n hk]
  · intro m
    exact inversionFamily_raising (benchmarkInput dual u) (benchmarkInput_constant dual u) m
  · let H := benchmarkInput dual u
    have hH := benchmarkInput_constant dual u
    have h : (inverseArgument H 1).subst (inverseReversion H hH 1) = X :=
      revert_right (inverseArgument H 1) (inverseArgument_zero H 1) (inverseArgument_linear H hH 1)
    rw [inversionFamily_argument H hH 1, inverseArgument, zpow_one, zpow_one] at h
    exact h


private theorem exponentialInput_periodic [Algebra ℚ R] (m : ℕ) (hm : 0 < m) (u : ℕ → R) :
    exponentialInput 1 (periodicVariables m u) = periodicVariables m (exponentialInput m u) := by
  funext j
  by_cases hd : m ∣ j
  · obtain ⟨k, rfl⟩ := hd
    simp [exponentialInput, periodicVariables, Nat.mul_div_cancel_left k hm]
  · simp [exponentialInput, periodicVariables, hd]

private theorem eulerianInput_periodic [Algebra ℚ R] (m : ℕ) (hm : 0 < m) (u : ℕ → R) :
    eulerianInput 1 (periodicVariables m u) = periodicVariables m (eulerianInput m u) := by
  funext j
  rw [eulerianInput, inversionInput_periodic m hm u, ← unitSubst_inv, unitSubst_val,
    coeff_subst_X_pow hm.ne']
  by_cases hd : m ∣ j
  · obtain ⟨k, rfl⟩ := hd
    simp [eulerianInput, periodicVariables, Nat.mul_div_cancel_left k hm]
  · simp [periodicVariables, hd]

private theorem eulerian_derivative [Algebra ℚ R] (u : ℕ → R) :
    derivative R (X * (inversionInput (eulerianInput 1 u)).val) = (inversionInput u)⁻¹.val := by
  ext n
  rw [coeff_derivative, coeff_succ_X_mul]
  by_cases hn : n = 0
  · subst n
    have h := unit_constant_inv (inversionInput u) (benchmarkInput_constant false u)
    simpa [inversionInput, normalizedUnit, coeff_zero_eq_constantCoeff_apply] using h.symm
  · simp only [inversionInput, normalizedUnit, coeff_mk, hn, if_false, eulerianInput, one_mul]
    have hc : (algebraMap ℚ R) (((n + 1 : ℕ) : ℚ)⁻¹) * ((n : R) + 1) = 1 := by
      rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul,
        inv_mul_cancel₀ (by positivity), map_one]
    rw [mul_right_comm, hc, one_mul]

set_option maxHeartbeats 400000 in
private theorem eulerian_coefficients [Algebra ℚ R] (u : ℕ → R) (n : ℕ) :
    let g := (inversionInput u).val
    let D := fun f : PowerSeries R => g * derivative R f
    (D^[n] g).constantCoeff =
      (Nat.factorial (n + 1) : R) * coeff n (benchmark false 1 (eulerianInput 1 u)).val := by
  let G := inversionInput u
  let B := benchmark false 1 (eulerianInput 1 u)
  let D := fun f : PowerSeries R => G.val * derivative R f
  let Q := X * B.val
  have hQ : Q.constantCoeff = 0 := zero_mul_right constantCoeff_X _
  let P := X * (inversionInput (eulerianInput 1 u)).val
  have hPQ : P.subst Q = X := (benchmark_laws false (eulerianInput 1 u)).2.2
  have dQ : derivative R Q = G.val.subst Q := by
    have e := congrArg (fun W : PowerSeries R => derivative R W) hPQ
    change derivative R (P.subst Q) = derivative R X at e
    rw [derivative_subst (substProof hQ), eulerian_derivative u, derivative_X,
      ← unitSubst_val G⁻¹ Q hQ, unitSubst_inv] at e
    calc
      _ = (unitSubst G Q hQ).val * ((unitSubst G Q hQ)⁻¹.val * derivative R Q) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = _ := by rw [e, mul_one, unitSubst_val]
  have iter (k : ℕ) : ((derivative R)^[k] (derivative R Q)) = ((D^[k]) G.val).subst Q := by
    induction k with
    | zero => simpa using dQ
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, derivative_subst (substProof hQ), dQ,
        Function.iterate_succ_apply']
      change (derivative R ((D^[k]) G.val)).subst Q * G.val.subst Q =
        (G.val * derivative R ((D^[k]) G.val)).subst Q
      rw [subst_mul (substProof hQ), mul_comm]
  have h := congrArg (constantCoeff (R := R)) (iter n)
  change constantCoeff ((derivative R)^[n] (derivative R Q)) =
    constantCoeff (((D^[n]) G.val).subst Q) at h
  rw [constantCoeff_subst_at_zero _ Q hQ, ← Function.iterate_succ_apply,
    constantCoeff_iterate_derivative, coeff_succ_X_mul] at h
  exact h.symm

private theorem rescaled_benchmark_laws : rescaledBenchmarkLaws := by
  intro R _ _ u
  refine ⟨?_, eulerian_coefficients u⟩
  intro m n hm
  constructor
  · rw [exponentialInput_periodic m hm u]
    have h := congrArg (coeff n) ((benchmark_laws false (exponentialInput m u)).1 m hm)
    simpa only [benchmarkSample, coeff_mk] using h
  · rw [eulerianInput_periodic m hm u]
    have h := congrArg (coeff n) ((benchmark_laws false (eulerianInput m u)).1 m hm)
    simpa only [benchmarkSample, coeff_mk] using h

private theorem inversionInput_map {S : Type*} [CommRing S] (g : R →+* S) (u : ℕ → R) :
    (inversionInput u).map (PowerSeries.map g).toMonoidHom = inversionInput (g ∘ u) := by
  apply Units.ext
  change (inversionInput u).val.map g = _
  ext j
  by_cases hj : j = 0 <;> simp [coeff_map, inversionInput, normalizedUnit, hj]

private theorem benchmarkInput_map {S : Type*} [CommRing S]
    (g : R →+* S) (dual : Bool) (u : ℕ → R) :
    (benchmarkInput dual u).map (PowerSeries.map g).toMonoidHom = benchmarkInput dual (g ∘ u) := by
  cases dual
  · exact inversionInput_map g u
  · change Units.map (PowerSeries.map g).toMonoidHom (inversionInput u)⁻¹ =
      (inversionInput (g ∘ u))⁻¹
    rw [map_inv, inversionInput_map g u]

set_option maxHeartbeats 400000 in
private theorem benchmark_map {S : Type*} [CommRing S]
    (g : R →+* S) (dual : Bool) (m : ℤ) (u : ℕ → R) :
    (benchmark dual m u).val.map g = (benchmark dual m (g ∘ u)).val := by
  let H := benchmarkInput dual u
  let J := benchmarkInput dual (g ∘ u)
  let K := (benchmark dual m u).map (PowerSeries.map g).toMonoidHom
  have hf : K = unitSubst (benchmark dual m (g ∘ u)) X constantCoeff_X := by
    apply (evaluated_fixed J (benchmarkInput_constant dual (g ∘ u)) m X constantCoeff_X K).mp
    have hh := congrArg (Units.map (PowerSeries.map g).toMonoidHom)
      (base_fixed H (benchmarkInput_constant dual u) m)
    rw [map_inv] at hh
    change _ = K⁻¹ at hh
    rw [← hh]
    apply Units.ext
    rw [unitSubst_val]
    change J.val.subst (X * (K ^ m).val) =
      ((unitSubst H (X * ((benchmark dual m u) ^ m).val)
        (zero_mul_right constantCoeff_X _)).val).map g
    rw [unitSubst_val]
    have hmap : PowerSeries.map g (H.val.subst (X * ((benchmark dual m u) ^ m).val)) =
        (H.val.map g).subst ((X * ((benchmark dual m u) ^ m).val).map g) :=
      map_subst (h := g) (substProof (zero_mul_right constantCoeff_X _)) _
    rw [hmap, map_mul, map_X]
    have hp : (((benchmark dual m u) ^ m).val).map g = (K ^ m).val := by
      change ((Units.map (PowerSeries.map g).toMonoidHom) ((benchmark dual m u) ^ m)).val = _
      rw [map_zpow]
    rw [hp]
    have hJ : H.val.map g = J.val := congrArg Units.val (benchmarkInput_map g dual u)
    rw [hJ]
  rw [unitSubst_x] at hf
  exact congrArg Units.val hf

private theorem polynomial_specialization_law : polynomialSpecializationLaw := by
  intro R _ _ dual u m n
  let g : MvPolynomial ℕ ℚ →ₐ[ℚ] R := MvPolynomial.aeval (periodicVariables m u)
  let U : ℕ → MvPolynomial ℕ ℚ := MvPolynomial.X
  have hg : g.toRingHom ∘ U = periodicVariables m u := by
    funext j
    simp [g, U]
  have h := benchmark_map g.toRingHom dual 1 U
  rw [hg] at h
  rw [benchmarkSample, coeff_mk]
  change g (coeff (m * n) (benchmark dual 1 U).val) = _
  rw [← h, coeff_map]
  rfl

end Inversion

theorem OMA.solution : type_of% @OMA.S_mo_447330.main := by
  refine ⟨benchmark_laws, rescaled_benchmark_laws, polynomial_specialization_law,
    universal_weighted, ?_⟩
  intro R _ _ u q m hm
  refine ⟨fun F _ => ⟨sample_eq F m hm q u, sample_scaled F u q m hm⟩,
    sample_exp_pow u q m hm, ?_⟩
  intro k hk T
  constructor
  · rintro ⟨hT, hpow⟩
    apply eq_of_normalized_pow_eq hT (sample_exp_constant u q k hk) hk
    rw [hpow, sample_exp_pow u q m hm, sample_exp_pow u q k hk]
  · rintro rfl
    exact ⟨sample_exp_constant u q k hk,
      (sample_exp_pow u q k hk).trans (sample_exp_pow u q m hm).symm⟩
