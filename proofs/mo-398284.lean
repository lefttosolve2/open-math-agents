import Mathlib
import OMAStatements.S_mo_398284


namespace OMA.S_mo_398284

private lemma mod_obstruction_one :
    ∀ a b : Fin 13, 2 * (a.val : ZMod 13)^2 = (b.val : ZMod 13)^2 → a = 0 ∧ b = 0 := by
  decide

private lemma mod_obstruction_three :
    ∀ a b : Fin 13, 2 * (a.val : ZMod 13)^2 = 3 * (b.val : ZMod 13)^2 → a = 0 ∧ b = 0 := by
  decide

private lemma mod_obstruction_zero :
    ∀ a b : Fin 13, (a.val : ZMod 13)^2 + 2 * (b.val : ZMod 13)^2 = 0 → a = 0 ∧ b = 0 := by
  decide

private lemma fin_cast_val (a : ZMod 13) :
    ((ZMod.finEquiv 13).symm a).val = a.val := rfl

private lemma cast_fin_zmod (a : ZMod 13) :
    (((ZMod.finEquiv 13).symm a).val : ZMod 13) = a := by
  rw [fin_cast_val, ZMod.natCast_zmod_val]

private lemma mod_obstruction {k : ℤ} (hk : k = 1 ∨ k = 3) (a b : ℤ)
    (h : 2 * (a : ZMod 13)^2 = (k : ZMod 13) * (b : ZMod 13)^2) :
    (13 : ℤ) ∣ a ∧ (13 : ℤ) ∣ b := by
  let aa := (ZMod.finEquiv 13).symm (a : ZMod 13)
  let bb := (ZMod.finEquiv 13).symm (b : ZMod 13)
  have ha : (aa.val : ZMod 13) = a := cast_fin_zmod _
  have hb : (bb.val : ZMod 13) = b := cast_fin_zmod _
  have hs : aa = 0 ∧ bb = 0 := by
    rcases hk with rfl | rfl
    · exact mod_obstruction_one _ _ (by rw [ha, hb]; simpa using h)
    · exact mod_obstruction_three _ _ (by rw [ha, hb]; simpa using h)
  rw [hs.1] at ha
  rw [hs.2] at hb
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp ha.symm,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hb.symm⟩

private lemma mod_obstruction₂ (a b : ℤ)
    (h : (a : ZMod 13)^2 + 2 * (b : ZMod 13)^2 = 0) :
    (13 : ℤ) ∣ a ∧ (13 : ℤ) ∣ b := by
  let aa := (ZMod.finEquiv 13).symm (a : ZMod 13)
  let bb := (ZMod.finEquiv 13).symm (b : ZMod 13)
  have ha : (aa.val : ZMod 13) = a := cast_fin_zmod _
  have hb : (bb.val : ZMod 13) = b := cast_fin_zmod _
  have hs := mod_obstruction_zero aa bb (by rwa [ha, hb])
  rw [hs.1] at ha
  rw [hs.2] at hb
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp ha.symm,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hb.symm⟩

private lemma integral_descent (k : ℤ) (hk : k = 1 ∨ k = 3) (n : ℕ) :
    ∀ a b c : ℤ, n > 0 → 2*a^2 + 13 * (b^2 + 2*c^2) ≠ k * (n : ℤ)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro a b c hn H
      have hcast := congrArg (Int.castRingHom (ZMod 13)) H
      change ((2*a^2 + 13 * (b^2 + 2*c^2) : ℤ) : ZMod 13) = ((k * (n : ℤ)^2 : ℤ) : ZMod 13) at hcast
      push_cast at hcast
      have hc0 : (13 : ZMod 13) = 0 := by decide
      rw [hc0, zero_mul, add_zero] at hcast
      have hdn := (mod_obstruction hk a (n : ℤ) hcast)
      obtain ⟨a', ha⟩ := hdn.1
      have hd : 13 ∣ n := by exact_mod_cast hdn.2
      obtain ⟨n', hn'⟩ := hd
      have hnp : (0 : ℕ) < n' := by omega
      have hlt : n' < n := by omega
      rw [ha, hn'] at H
      push_cast at H
      have hdb : (13 : ℤ) ∣ b^2 + 2*c^2 := by
        refine ⟨k * (n' : ℤ)^2 - 2*a'^2, ?_⟩
        nlinarith only [H]
      have hbcmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr hdb
      push_cast at hbcmod
      obtain ⟨⟨b', hb⟩, ⟨c', hc⟩⟩ := mod_obstruction₂ b c hbcmod
      rw [hb, hc] at H
      apply ih n' hlt a' b' c' hnp
      nlinarith only [H]

/-- The ternary rational form of the counterexample never takes values 1 or 3. -/
lemma norm_obstruction (k : ℤ) (hk : k = 1 ∨ k = 3) (a b c : ℚ) :
    2*a^2 + 13*(b^2 + 2*c^2) ≠ k := by
  intro H
  let D := a.den * b.den * c.den
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  let A := a.num * (b.den : ℤ) * (c.den : ℤ)
  let B := (a.den : ℤ) * b.num * (c.den : ℤ)
  let C := (a.den : ℤ) * (b.den : ℤ) * c.num
  have scaled (q : ℚ) : q * (q.den : ℚ) = q.num := by
    have hnz : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    exact (eq_div_iff hnz).mp (q.num_div_den.symm)
  have hA : (A : ℚ) = a * (D : ℚ) := by
    dsimp [A, D]
    push_cast
    rw [← scaled a]
    ring
  have hB : (B : ℚ) = b * (D : ℚ) := by
    dsimp [B, D]
    push_cast
    rw [← scaled b]
    ring
  have hC : (C : ℚ) = c * (D : ℚ) := by
    dsimp [C, D]
    push_cast
    rw [← scaled c]
    ring
  apply integral_descent k hk D A B C hD
  have qE : 2 * (A : ℚ)^2 + 13 * ((B : ℚ)^2 + 2*(C : ℚ)^2) =
      (k : ℚ) * (D : ℚ)^2 := by
    rw [hA, hB, hC, ← H]
    ring
  exact_mod_cast qE


/-- Arbitrarily large residue characteristics where the first quaternion parameter splits. -/
lemma arbitrarily_large_split (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ s : ZMod p, s^2 = -2 := by
  let M := (N + 2).factorial
  have hM : 0 < M := Nat.factorial_pos _
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := 2*M^2 + 1) (by nlinarith)
  have hbig : N < p := by
    by_contra! hle
    have hM' : p ∣ M := Nat.dvd_factorial hp.pos (by omega)
    have hpow : p ∣ 2*M^2 := dvd_mul_of_dvd_right (dvd_pow hM' (by decide : 2 ≠ 0)) _
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hpd
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have zD : ((2*M^2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  push_cast at zD
  refine ⟨p, hp, hbig, 2 * (M : ZMod p), ?_⟩
  linear_combination 2 * zD


open scoped Quaternion IsMulCommutative
open QuaternionAlgebra Polynomial

abbrev D := ℍ[ℚ, -2, -13]

def qnorm (x : D) : ℚ := (x * star x).re

private lemma qnorm_formula (x : D) :
    qnorm x = x.re^2 + 2*x.imI^2 + 13*(x.imJ^2 + 2*x.imK^2) := by
  simp [qnorm, QuaternionAlgebra.re_mul]
  ring

private lemma qnorm_mul (x y : D) : qnorm (x*y) = qnorm x * qnorm y := by
  have hf : (x * y) * star (x * y) = ((qnorm x * qnorm y : ℚ) : D) := calc
    (x*y)*star (x*y) = x * (y * star y) * star x := by simp [mul_assoc]
    _ = x * (qnorm y : D) * star x := by rw [QuaternionAlgebra.mul_star_eq_coe y]; rfl
    _ = (qnorm y : D) * (x * star x) := by rw [← QuaternionAlgebra.coe_commutes, mul_assoc]
    _ = ((qnorm x * qnorm y : ℚ) : D) := by rw [QuaternionAlgebra.mul_star_eq_coe x, ← QuaternionAlgebra.coe_mul, mul_comm]; rfl
  exact congrArg QuaternionAlgebra.re hf

private lemma qnorm_nonneg (x : D) : 0 ≤ qnorm x := by
  rw [qnorm_formula]
  positivity

private lemma qnorm_pos (x : D) (hx : x ≠ 0) : 0 < qnorm x := by
  refine lt_of_le_of_ne (qnorm_nonneg x) (Ne.symm ?_)
  intro he
  rw [qnorm_formula] at he
  have h0 : x.re = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h1 : x.imI = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imJ = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imK = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  apply hx
  exact QuaternionAlgebra.ext h0 h1 h2 h3

private instance : GroupWithZero D where
  inv x := (qnorm x)⁻¹ • star x
  inv_zero := by
    change (qnorm 0)⁻¹ • star (0 : D) = 0
    simp
  mul_inv_cancel x hx := by
    change x * ((qnorm x)⁻¹ • star x) = 1
    rw [Algebra.mul_smul_comm, QuaternionAlgebra.mul_star_eq_coe x]
    change (qnorm x)⁻¹ • (qnorm x : D) = 1
    rw [QuaternionAlgebra.smul_coe, inv_mul_cancel₀ (qnorm_pos x hx).ne', QuaternionAlgebra.coe_one]

private instance : IsDomain D := NoZeroDivisors.to_isDomain _

private lemma qnormTrace_integral (x : D) (hi : IsIntegral ℤ x) :
    (∃ t : ℤ, (t : ℚ) = 2*x.re) ∧ (∃ n : ℤ, (n : ℚ) = qnorm x) := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  by_cases hc : x ∈ (algebraMap ℚ D).range
  · obtain ⟨a, rfl⟩ := hc
    have hI : IsIntegral ℤ a :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ D)
        (QuaternionAlgebra.coe_injective)).mp hi
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hI
    subst a
    refine ⟨⟨2*z, by push_cast; rfl⟩, ⟨z^2, ?_⟩⟩
    rw [qnorm_formula]
    push_cast
    simp
  let g : ℚ[X] := X^2 + (C (-(2*x.re))*X + C (qnorm x))
  have hdeg : degree (C (-(2*x.re))*X + C (qnorm x)) < (2 : WithBot ℕ) := by
    apply lt_of_le_of_lt (degree_add_le _ _) _
    rw [max_lt_iff]
    constructor
    · apply lt_of_le_of_lt (degree_mul_le _ _) _
      rw [degree_X]
      exact lt_of_le_of_lt (add_le_add_left degree_C_le 1) (by decide : (0:WithBot ℕ)+1 < 2)
    · exact degree_C_le.trans_lt (by decide)
  have hmon : g.Monic := monic_X_pow_add hdeg
  have ha : aeval x g = 0 := by
    rw [show g = X^2 + (C (-(2*x.re))*X + C (qnorm x)) from rfl]
    simp only [map_add, map_pow, aeval_X, map_mul, aeval_C, map_neg]
    rw [qnorm_formula]
    ext <;> simp [pow_two, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
  have hiQ : IsIntegral ℚ x := .of_finite ℚ x
  have hd : (minpoly ℚ x).natDegree ≥ 2 := (minpoly.two_le_natDegree_iff hiQ).mpr hc
  have hgd : g.natDegree = 2 := by
    dsimp [g]
    rw [natDegree_add_eq_left_of_degree_lt (hdeg.trans_le (by simp))]
    simp
  have hm : minpoly ℚ x = g :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hiQ) hmon (minpoly.dvd ℚ x ha) (hgd.symm ▸ hd)).symm
  let S := Algebra.adjoin ℚ ({x} : Set D)
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin_singleton ℚ x
  letI : CommRing S := inferInstance
  let : IsDomain S := Function.Injective.isDomain S.val.toRingHom Subtype.val_injective
  let w : S := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let inkl : S →ₐ[ℤ] D := S.val.restrictScalars ℤ
  have hiw : IsIntegral ℤ w := (isIntegral_algHom_iff inkl Subtype.val_injective).mp hi
  have heq : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) := calc
    minpoly ℚ x = minpoly ℚ w := minpoly.algHom_eq S.val Subtype.val_injective w
    _ = (minpoly ℤ w).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hiw
    _ = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
      congrArg (fun p : ℤ[X] => p.map (algebraMap ℤ ℚ))
        (minpoly.algHom_eq inkl Subtype.val_injective w).symm
  rw [heq] at hm
  have hzero := congrArg (fun p : ℚ[X] => p.coeff 0) hm
  have hone := congrArg (fun p : ℚ[X] => p.coeff 1) hm
  simp [g, coeff_X_pow, coeff_X] at hzero hone
  refine ⟨⟨-(minpoly ℤ x).coeff 1, ?_⟩, ⟨(minpoly ℤ x).coeff 0, hzero⟩⟩
  push_cast
  linarith only [hone]

/-- Every unit in a finite integral order in this quaternion algebra is scalar. -/
lemma finite_order_units_scalar (O : Subalgebra ℤ D) [Module.Finite ℤ O] (u : Oˣ) :
    (u : D) = 1 ∨ (u : D) = -1 := by
  let x : D := (u : O)
  let y : D := ((↑u⁻¹ : O))
  have hxy : x * y = 1 := congrArg (fun a : O => (a : D)) u.val_inv
  have hx : IsIntegral ℤ x := (isIntegral_algHom_iff O.val Subtype.val_injective).mpr (.of_finite ℤ (u : O))
  have hy : IsIntegral ℤ y := (isIntegral_algHom_iff O.val Subtype.val_injective).mpr (.of_finite ℤ (↑u⁻¹ : O))
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := qnormTrace_integral x hx
  obtain ⟨_, ⟨m, hm⟩⟩ := qnormTrace_integral y hy
  have h1 : qnorm (1 : D) = 1 := by simp [qnorm_formula]
  have hnmQ : (n : ℚ) * (m : ℚ) = 1 := by rw [hn, hm, ← qnorm_mul, hxy, h1]
  have hnm : n * m = 1 := by exact_mod_cast hnmQ
  have hn0 : 0 ≤ n := by exact_mod_cast (show (0 : ℚ) ≤ (n : ℚ) from hn.symm ▸ qnorm_nonneg x)
  have hm0 : 0 ≤ m := by exact_mod_cast (show (0 : ℚ) ≤ (m : ℚ) from hm.symm ▸ qnorm_nonneg y)
  have hn1 : n = 1 := by
    have hm1 : 1 ≤ m := by
      by_contra! h
      have he : m = 0 := by omega
      simp [he] at hnm
    have h := mul_le_mul_of_nonneg_left hm1 hn0
    rw [mul_one, hnm] at h
    have hnz : n ≠ 0 := by
      intro he
      simp [he] at hnm
    omega
  have hnorm : qnorm x = 1 := by rw [← hn, hn1]; rfl
  have hsum : x.re^2 + 2*x.imI^2 + 13*(x.imJ^2 + 2*x.imK^2) = 1 := by
    rw [← qnorm_formula, hnorm]
  have ht2 : (t : ℚ)^2 ≤ 4 := by rw [ht]; nlinarith only [hsum, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have htlo : (-2 : ℤ) ≤ t := by
    by_contra! h
    have ht' : (t : ℚ) ≤ -3 := by exact_mod_cast (show t ≤ -3 by omega)
    nlinarith only [ht2, ht', sq_nonneg ((t : ℚ)+3)]
  have hthi : t ≤ 2 := by
    by_contra! h
    have ht' : (3 : ℚ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
    nlinarith only [ht2, ht', sq_nonneg ((t : ℚ)-3)]
  have hnonzero (q : ℚ) (hq : x.re=q) (hq2 : q^2 = 1) :
      x = (q : D) := by
    rw [hq, hq2] at hsum
    have hI : x.imI = 0 := by nlinarith only [hsum, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have hJ : x.imJ = 0 := by nlinarith only [hsum, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have hK : x.imK = 0 := by nlinarith only [hsum, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    exact QuaternionAlgebra.ext hq hI hJ hK
  interval_cases t
  · right
    have hh := hnonzero (-1) (by norm_num at ht; linarith) (by norm_num)
    change x = -1
    simpa using hh
  · exfalso
    apply norm_obstruction 3 (Or.inr rfl) (2*x.imI) (2*x.imJ) (2*x.imK)
    norm_num at ht ⊢
    have hre : x.re = -1/2 := by linarith
    rw [hre] at hsum
    nlinarith only [hsum]
  · exfalso
    apply norm_obstruction 1 (Or.inl rfl) x.imI x.imJ x.imK
    norm_num at ht ⊢
    have hre : x.re = 0 := by linarith
    rw [hre] at hsum
    nlinarith only [hsum]
  · exfalso
    apply norm_obstruction 3 (Or.inr rfl) (2*x.imI) (2*x.imJ) (2*x.imK)
    norm_num at ht ⊢
    have hre : x.re = 1/2 := by linarith
    rw [hre] at hsum
    nlinarith only [hsum]
  · left
    have hh := hnonzero 1 (by norm_num at ht; linarith) (by norm_num)
    change x = 1
    simpa using hh


/-- The center of the chosen quaternion algebra has no non-scalars. -/
lemma central_scalar (a : D) (ha : ∀ x : D, Commute a x) :
    ∃ q : ℚ, a = algebraMap ℚ D q := by
  let i : D := ⟨0, 1, 0, 0⟩
  let j : D := ⟨0, 0, 1, 0⟩
  have h1 := congrArg QuaternionAlgebra.imK (ha i).eq
  have h2 := congrArg QuaternionAlgebra.imJ (ha i).eq
  have h3 := congrArg QuaternionAlgebra.imK (ha j).eq
  simp [i, QuaternionAlgebra.imK_mul] at h1
  simp [i, QuaternionAlgebra.imJ_mul] at h2
  simp [j, QuaternionAlgebra.imK_mul] at h3
  refine ⟨a.re, ?_⟩
  change a = (a.re : D)
  exact QuaternionAlgebra.ext rfl (show a.imI = 0 by linarith)
    (show a.imJ = 0 by linarith) (show a.imK = 0 by linarith)

/-- Thus every matrix-valued reduction of a finite order has scalar unit image,
independently of whether the reduction is surjective. -/
lemma unit_image_diagonal (O : Subalgebra ℤ D) [Module.Finite ℤ O]
    (p : ℕ) (ρ : O →+* Matrix (Fin 2) (Fin 2) (ZMod p)) (u : Oˣ)
    (i j : Fin 2) (hij : i ≠ j) : ρ (u : O) i j = 0 := by
  rcases finite_order_units_scalar O u with h | h
  · have hh : (u : O) = 1 := Subtype.ext h
    rw [hh, map_one, Matrix.one_apply_ne hij]
  · have hh : (u : O) = -1 := Subtype.ext h
    rw [hh, map_neg, map_one]
    simp [Matrix.one_apply_ne hij]


open scoped Quaternion
open QuaternionAlgebra


abbrev D0 := ℍ[ℤ,-2,-13]

private def castQuat : D0 →+* D where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by
    ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> push_cast <;> ring

private lemma castQuat_inj : Function.Injective castQuat := by
  intro q r h
  exact QuaternionAlgebra.ext
    (Int.cast_injective (congrArg QuaternionAlgebra.re h))
    (Int.cast_injective (congrArg QuaternionAlgebra.imI h))
    (Int.cast_injective (congrArg QuaternionAlgebra.imJ h))
    (Int.cast_injective (congrArg QuaternionAlgebra.imK h))

private def quatAlgHom : D0 →ₐ[ℤ] D :=
  { castQuat with commutes' := fun _ => map_intCast castQuat _ }

private def standardOrder : Subalgebra ℤ D := quatAlgHom.range

private def iD : D := ⟨0,1,0,0⟩
private def jD : D := ⟨0,0,1,0⟩
private def kD : D := ⟨0,0,0,1⟩

private lemma i_mem : iD ∈ standardOrder := ⟨⟨0,1,0,0⟩, rfl⟩
private lemma j_mem : jD ∈ standardOrder := ⟨⟨0,0,1,0⟩, rfl⟩
private lemma k_mem : kD ∈ standardOrder := ⟨⟨0,0,0,1⟩, rfl⟩

private lemma span_standard : Submodule.span ℚ (standardOrder : Set D) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : D) ∈ Submodule.span ℚ (standardOrder : Set D) :=
    Submodule.subset_span standardOrder.one_mem
  have hi := Submodule.subset_span (R := ℚ) i_mem
  have hj := Submodule.subset_span (R := ℚ) j_mem
  have hk := Submodule.subset_span (R := ℚ) k_mem
  have decomp : x = x.re • (1 : D) + x.imI • iD + x.imJ • jD + x.imK • kD := by
    ext <;> simp [iD,jD,kD]
  rw [decomp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hi))
    (Submodule.smul_mem _ _ hj)) (Submodule.smul_mem _ _ hk)

private lemma finite_standard : Module.Finite ℤ standardOrder :=
  Module.Finite.of_surjective quatAlgHom.rangeRestrict.toLinearMap quatAlgHom.rangeRestrict_surjective

private def scaled (x : D) : D := 52 • x

private lemma scaled_mem (O : Subalgebra ℤ D) [Module.Finite ℤ O]
    (hO : standardOrder ≤ O) {x : D} (hx : x ∈ O)
    (ht : ∀ u : O, ∃ t : ℤ, (t : ℚ) = 2*(u : D).re) :
    scaled x ∈ standardOrder := by
  obtain ⟨a, ha⟩ := ht ⟨x,hx⟩
  obtain ⟨b, hb⟩ := ht ⟨x * iD,O.mul_mem hx (hO i_mem)⟩
  obtain ⟨c, hc⟩ := ht ⟨x * jD,O.mul_mem hx (hO j_mem)⟩
  obtain ⟨d, hd⟩ := ht ⟨x * kD,O.mul_mem hx (hO k_mem)⟩
  simp [iD, QuaternionAlgebra.re_mul] at hb
  simp [jD, QuaternionAlgebra.re_mul] at hc
  simp [kD, QuaternionAlgebra.re_mul] at hd
  refine ⟨⟨26*a,-13*b,-2*c,-d⟩, ?_⟩
  change castQuat _ = scaled x
  rw [show scaled x = (52 : ℚ) • x from (Nat.cast_smul_eq_nsmul ℚ 52 x).symm]
  ext <;> simp [castQuat, smul_eq_mul] <;> push_cast <;> linarith

private def scaleLinear : D →ₗ[ℤ] D := 52 • LinearMap.id

private lemma scaled_eq_scaleLinear (x : D) : scaled x = scaleLinear x := by
  simp [scaled, scaleLinear]

private lemma scaleLinear_inj : Function.Injective scaleLinear := by
  intro x y h
  have hxy : ((52 : ℕ) : ℚ) • x = ((52 : ℕ) : ℚ) • y := by
    change (52 : ℕ) • x = (52 : ℕ) • y at h
    simpa only [← Nat.cast_smul_eq_nsmul ℚ] using h
  exact smul_right_injective _ (by norm_num : ((52 : ℕ) : ℚ) ≠ 0) hxy

private def scaledOrder (O : Subalgebra ℤ D) : Submodule ℤ standardOrder :=
  (O.toSubmodule.map scaleLinear).comap (Submodule.subtype standardOrder.toSubmodule)

private lemma scaledOrder_mono {O O' : Subalgebra ℤ D} (h : O ≤ O') :
    scaledOrder O ≤ scaledOrder O' := by
  apply Submodule.comap_mono
  apply Submodule.map_mono
  exact h

private lemma scaledOrder_reflect {O O' : Subalgebra ℤ D} [Module.Finite ℤ O]
    (hO : standardOrder ≤ O)
    (ht : ∀ u : O, ∃ t : ℤ, (t : ℚ) = 2*(u : D).re)
    (h : scaledOrder O ≤ scaledOrder O') : O ≤ O' := by
  intro x hx
  let a : standardOrder := ⟨scaled x, scaled_mem O hO hx ht⟩
  have ha : a ∈ scaledOrder O := by
    change ∃ y ∈ O, scaleLinear y = scaled x
    exact ⟨x, hx, (scaled_eq_scaleLinear x).symm⟩
  have h' := h ha
  change ∃ y ∈ O', scaleLinear y = scaled x at h'
  obtain ⟨y, hy, he⟩ := h'
  rw [scaled_eq_scaleLinear] at he
  exact scaleLinear_inj he ▸ hy

lemma maximal_overorder
    (ht : ∀ O : Subalgebra ℤ D, Module.Finite ℤ O → ∀ u : O, ∃ t : ℤ, (t : ℚ) = 2*(u : D).re) :
    ∃ O : Subalgebra ℤ D, standardOrder ≤ O ∧ Module.Finite ℤ O ∧
      ∀ O' : Subalgebra ℤ D, Module.Finite ℤ O' → O ≤ O' → O' = O := by
  letI := finite_standard
  let candidates : Set (Submodule ℤ standardOrder) :=
    {P | ∃ O : Subalgebra ℤ D, standardOrder ≤ O ∧ Module.Finite ℤ O ∧ P = scaledOrder O}
  have H : candidates.Nonempty := ⟨scaledOrder standardOrder, standardOrder, le_rfl, finite_standard, rfl⟩
  have wf : WellFounded (fun x y : Submodule ℤ standardOrder => y < x) := IsWellFounded.wf
  obtain ⟨P, hP, hpmax⟩ := wf.has_min candidates H
  obtain ⟨O, hO, hfin, rfl⟩ := hP
  refine ⟨O,hO,hfin, ?_⟩
  intro O' hfin' hOO'
  letI := hfin'
  have hM : scaledOrder O' ≤ scaledOrder O := by
    have h': scaledOrder O' ∈ candidates := ⟨O', hO.trans hOO', hfin', rfl⟩
    by_contra hnot
    exact hpmax _ h' (lt_of_le_not_ge (scaledOrder_mono hOO') hnot)
  exact le_antisymm (scaledOrder_reflect (hO.trans hOO') (ht O' hfin') hM) hOO'

private instance : IsSimpleRing D :=
  .of_eq_bot_or_eq_top <| fun I ↦ by
    rw [or_iff_not_imp_left, ← I.one_mem_iff]
    intro H
    obtain ⟨x, hx1, hx2 : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr H : ⊥ < I)
    simpa [inv_mul_cancel₀ hx2] using I.mul_mem_left x⁻¹ _ hx1



open scoped Quaternion
open QuaternionAlgebra



private def form {F : Type*} [CommRing F] (s a b c d : F) : Matrix (Fin 2) (Fin 2) F :=
  !![a+s*b, -(13: F)*(c+s*d); c-s*d, a-s*b]

def matrixMap {F : Type*} [CommRing F] (s : F) (hs : s^2 = -2) :
    D0 →+* Matrix (Fin 2) (Fin 2) F where
  toFun q := form s q.re q.imI q.imJ q.imK
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [form]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [form]
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [form] <;> ring
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [form, Matrix.mul_apply, Fin.sum_univ_two, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    · linear_combination (-((a.imI : F)*(b.imI : F) + 13*(a.imK : F)*(b.imK : F)))*hs
    · linear_combination (13*((a.imI : F)*(b.imK : F) - (a.imK : F)*(b.imI : F)))*hs
    · linear_combination (-((a.imI : F)*(b.imK : F) - (a.imK : F)*(b.imI : F)))*hs
    · linear_combination (-((a.imI : F)*(b.imI : F) + 13*(a.imK : F)*(b.imK : F)))*hs

lemma matrixMap_surjective {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s^2 = -2)
    (h2 : (2 : ZMod p) ≠ 0) (h13 : (13 : ZMod p) ≠ 0) :
    Function.Surjective (matrixMap s hs) := by
  have hsn : s ≠ 0 := by
    intro h
    apply h2
    simpa [h] using hs.symm
  intro M
  let a : ZMod p := (M 0 0 + M 1 1) / 2
  let b : ZMod p := (M 0 0 - M 1 1) / (2*s)
  let c : ZMod p := ((M 0 1) / (-13) + M 1 0) / 2
  let d : ZMod p := ((M 0 1) / (-13) - M 1 0) / (2*s)
  obtain ⟨a', ha'⟩ := ZMod.intCast_surjective a
  obtain ⟨b', hb'⟩ := ZMod.intCast_surjective b
  obtain ⟨c', hc'⟩ := ZMod.intCast_surjective c
  obtain ⟨d', hd'⟩ := ZMod.intCast_surjective d
  use ⟨a', b', c', d'⟩
  change form s a' b' c' d' = M
  rw [ha',hb',hc',hd']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form, a, b, c, d] <;> field_simp [h2, h13, hsn] <;> ring

lemma matrixMap_zero_coords {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s^2 = -2)
    (h2 : (2 : ZMod p) ≠ 0) (h13 : (13 : ZMod p) ≠ 0) {q : D0}
    (hq : matrixMap s hs q = 0) :
    (p : ℤ) ∣ q.re ∧ (p : ℤ) ∣ q.imI ∧ (p : ℤ) ∣ q.imJ ∧ (p : ℤ) ∣ q.imK := by
  have hsn : s ≠ 0 := by
    intro h
    apply h2
    simpa [h] using hs.symm
  have h00 := congrFun (congrFun hq 0) 0
  have h01 := congrFun (congrFun hq 0) 1
  have h10 := congrFun (congrFun hq 1) 0
  have h11 := congrFun (congrFun hq 1) 1
  change (q.re : ZMod p) + s*q.imI = 0 at h00
  change -(13 : ZMod p)*((q.imJ : ZMod p) + s*q.imK) = 0 at h01
  change (q.imJ : ZMod p) - s*q.imK = 0 at h10
  change (q.re : ZMod p) - s*q.imI = 0 at h11
  have h01' := (mul_eq_zero.mp h01).resolve_left (neg_ne_zero.mpr h13)
  have hA : 2 * (q.re : ZMod p) = 0 := by linear_combination h00 + h11
  have hB : (2*s) * (q.imI : ZMod p) = 0 := by linear_combination h00 - h11
  have hC : 2 * (q.imJ : ZMod p) = 0 := by linear_combination h01' + h10
  have hD : (2*s) * (q.imK : ZMod p) = 0 := by linear_combination h01' - h10
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hA).resolve_left h2),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hB).resolve_left (mul_ne_zero h2 hsn)),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hC).resolve_left h2),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hD).resolve_left (mul_ne_zero h2 hsn))⟩

private lemma orderTrace (O : Subalgebra ℤ D) (hfin : Module.Finite ℤ O) (x : O) :
    ∃ t : ℤ, (t : ℚ) = 2*(x : D).re :=
  (qnormTrace_integral x ((isIntegral_algHom_iff O.val Subtype.val_injective).mpr
    (IsIntegral.of_finite ℤ x))).1

private noncomputable def numerator (O : Subalgebra ℤ D) [Module.Finite ℤ O]
    (hO : standardOrder ≤ O) (x : O) : D0 :=
  Classical.choose (scaled_mem O hO x.2 (orderTrace O inferInstance))

private lemma numerator_spec (O : Subalgebra ℤ D) [Module.Finite ℤ O]
    (hO : standardOrder ≤ O) (x : O) :
    castQuat (numerator O hO x) = scaled (x : D) :=
  Classical.choose_spec (scaled_mem O hO x.2 (orderTrace O inferInstance))

private lemma numerator_zero (O : Subalgebra ℤ D) [Module.Finite ℤ O] (hO : standardOrder ≤ O) :
    numerator O hO 0 = 0 := by
  apply castQuat_inj
  rw [numerator_spec, map_zero]
  simp [scaled]

private lemma numerator_one (O : Subalgebra ℤ D) [Module.Finite ℤ O] (hO : standardOrder ≤ O) :
    numerator O hO 1 = 52 • (1 : D0) := by
  apply castQuat_inj
  rw [numerator_spec, map_nsmul, map_one] <;> rfl

private lemma numerator_add (O : Subalgebra ℤ D) [Module.Finite ℤ O] (hO : standardOrder ≤ O)
    (x y : O) : numerator O hO (x+y) = numerator O hO x + numerator O hO y := by
  apply castQuat_inj
  simp [numerator_spec, scaled, nsmul_add]

private lemma numerator_mul (O : Subalgebra ℤ D) [Module.Finite ℤ O] (hO : standardOrder ≤ O)
    (x y : O) : numerator O hO x * numerator O hO y = 52 • numerator O hO (x*y) := by
  apply castQuat_inj
  rw [map_mul, map_nsmul, numerator_spec, numerator_spec, numerator_spec]
  change (52 • (x : D)) * (52 • (y : D)) = 52 • (52 • ((x : D) * (y : D)))
  simp only [← Nat.cast_smul_eq_nsmul ℚ]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

private lemma numerator_standard (O : Subalgebra ℤ D) [Module.Finite ℤ O] (hO : standardOrder ≤ O)
    (x : D0) : numerator O hO ⟨castQuat x, hO ⟨x,rfl⟩⟩ = 52 • x := by
  apply castQuat_inj
  rw [numerator_spec, map_nsmul] <;> rfl

private noncomputable def reduction (O : Subalgebra ℤ D) [Module.Finite ℤ O] (hO : standardOrder ≤ O)
    {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s^2 = -2) (h52 : (52 : ZMod p) ≠ 0) :
    O →+* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun x := (52 : ZMod p)⁻¹ • matrixMap s hs (numerator O hO x)
  map_zero' := by simp [numerator_zero]
  map_one' := by
    rw [numerator_one, map_nsmul, map_one]
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod p)]
    simp only [Nat.cast_ofNat, smul_smul, inv_mul_cancel₀ h52, mul_one, one_smul]
  map_add' x y := by simp [numerator_add, smul_add]
  map_mul' x y := by
    rw [smul_mul_assoc, mul_smul_comm, ← map_mul, numerator_mul, map_nsmul]
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod p)]
    simp only [Nat.cast_ofNat, smul_smul, inv_mul_cancel₀ h52, mul_one, one_smul]

private lemma reduction_surj (O : Subalgebra ℤ D) [Module.Finite ℤ O] (hO : standardOrder ≤ O)
    {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s^2 = -2)
    (h2 : (2 : ZMod p) ≠ 0) (h13 : (13 : ZMod p) ≠ 0) (h52 : (52 : ZMod p) ≠ 0) :
    Function.Surjective (reduction O hO s hs h52) := by
  intro M
  obtain ⟨x, hx⟩ := matrixMap_surjective s hs h2 h13 M
  refine ⟨⟨castQuat x, hO ⟨x,rfl⟩⟩, ?_⟩
  change (52 : ZMod p)⁻¹ • matrixMap s hs (numerator O hO _) = M
  rw [numerator_standard, map_nsmul]
  rw [← Nat.cast_smul_eq_nsmul (R := ZMod p)]
  simp only [Nat.cast_ofNat, smul_smul, inv_mul_cancel₀ h52, mul_one, one_smul]; exact hx

private lemma reduction_split (O : Subalgebra ℤ D) [Module.Finite ℤ O] (hO : standardOrder ≤ O)
    {p : ℕ} [Fact p.Prime] (s : ZMod p) (hs : s^2 = -2)
    (h2 : (2 : ZMod p) ≠ 0) (h13 : (13 : ZMod p) ≠ 0) (h52 : (52 : ZMod p) ≠ 0) :
    SplitReduction O p 2 (reduction O hO s hs h52) := by
  refine ⟨reduction_surj O hO s hs h2 h13 h52, fun x => ?_⟩
  constructor
  · intro hx
    change (52 : ZMod p)⁻¹ • matrixMap s hs (numerator O hO x) = 0 at hx
    have hz := congrArg ((52 : ZMod p) • ·) hx
    rw [smul_smul, mul_inv_cancel₀ h52, one_smul, smul_zero] at hz
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := matrixMap_zero_coords s hs h2 h13 hz
    let q : D0 := ⟨a,b,c,d⟩
    have hq : numerator O hO x = (p : D0)*q := by
      rw [← QuaternionAlgebra.coe_natCast]
      rw [QuaternionAlgebra.coe_mul_eq_smul]
      exact QuaternionAlgebra.ext ha hb hc hd
    let w : O := ⟨castQuat q,hO ⟨q,rfl⟩⟩
    have hw : (52 : ℤ) • x = (p : ℤ) • w := by
      apply Subtype.ext
      have hq' := congrArg castQuat hq
      rw [numerator_spec, map_mul,map_natCast] at hq'
      change ((52 : ℕ) : ℤ) • (x : D) = (p : ℤ) • castQuat q
      change (52 : ℕ) • (x : D) = (p : D) * castQuat q at hq'
      simpa only [natCast_zsmul, nsmul_eq_mul] using hq'
    obtain ⟨r, hr⟩ := ZMod.intCast_surjective ((52 : ZMod p)⁻¹)
    have hpmod : ((1 - r*52 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hr, inv_mul_cancel₀ h52, sub_self]
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hpmod
    have hk' : (1 : ℤ) = (p : ℤ)*k + r*52 := by linarith only [hk]
    refine ⟨k • x + r • w, ?_⟩
    calc
      x = (1 : ℤ) • x := (one_smul _ _).symm
      _ = ((p : ℤ)*k + r*52) • x := congrArg (· • x) hk'
      _ = (p : ℤ) • (k • x) + r • ((52 : ℤ) • x) := by simp only [add_smul, smul_smul]
      _ = (p : ℤ) • (k • x + r • w) := by rw [hw, smul_add, smul_comm r (p : ℤ)]
      _ = (p : O) * (k • x + r • w) := by rw [zsmul_eq_mul, Int.cast_natCast]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, ← Matrix.diagonal_natCast]
    simp [ZMod.natCast_self]

theorem solution_proof : ¬ (∀ (n : ℕ), 2 ≤ n →
    ∀ (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [IsSimpleRing A],
    (∀ a : A, (∀ x : A, Commute a x) → ∃ q : ℚ, a = algebraMap ℚ A q) →
    Module.finrank ℚ A = n^2 →
    ∀ (O : Subalgebra ℤ A), IsMaxOrder O → ∃ N : ℕ,
      ∀ (p : ℕ), p.Prime → N < p → ∀ ρ : O →+* Matrix (Fin n) (Fin n) (ZMod p),
        SplitReduction O p n ρ →
        ∃ u : Oˣ, ∃ i j : Fin n, j < i ∧ ρ (u : O) i j ≠ 0) := by
  intro h
  obtain ⟨O,hO,hfin,hmax⟩ := maximal_overorder orderTrace
  letI := hfin
  have hfull : IsFullOrder O := by
    refine ⟨hfin, top_unique ?_⟩
    rw [← span_standard]
    exact Submodule.span_mono hO
  have hMO : IsMaxOrder O := ⟨hfull, fun O' hOf => hmax O' hOf.1⟩
  have hdim : Module.finrank ℚ D = 2^2 := QuaternionAlgebra.finrank_eq_four _ _ _
  obtain ⟨N,hN⟩ := h 2 le_rfl D central_scalar hdim O hMO
  obtain ⟨p,hp,hbig,s,hs⟩ := arbitrarily_large_split (max N 52)
  letI : Fact p.Prime := ⟨hp⟩
  have hpbig : 52 < p := lt_of_le_of_lt (le_max_right _ _) hbig
  have hnz (n : ℕ) (hn : 0 < n) (hN : n ≤ 52) : (n : ZMod p) ≠ 0 := by
    intro hz
    have hle := Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    omega
  have h2 := hnz 2 (by decide) (by decide)
  have h13 := hnz 13 (by decide) (by decide)
  have h52 := hnz 52 (by decide) (by decide)
  obtain ⟨u,i,j,hij,hn⟩ := hN p hp (lt_of_le_of_lt (le_max_left _ _) hbig)
    (reduction O hO s hs h52) (reduction_split O hO s hs h2 h13 h52)
  exact hn (unit_image_diagonal O p _ u i j (ne_of_gt hij))

end OMA.S_mo_398284

open OMA.S_mo_398284 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398284.main) := by
  exact solution_proof
