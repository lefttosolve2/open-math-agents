import OMAStatements.S_mo_507808

namespace Mo507808Disproof

abbrev F0 : Type := RatFunc (ZMod 2)
abbrev F : Type := RatFunc F0
abbrev R : Type := PowerSeries F
abbrev K : Type := FractionRing R

noncomputable def v : F0 := algebraMap (Polynomial (ZMod 2)) F0 Polynomial.X
noncomputable def v0 : F := algebraMap (Polynomial F0) F (Polynomial.C v)
noncomputable def a0 : F := algebraMap (Polynomial F0) F Polynomial.X

noncomputable def uR : R :=
  PowerSeries.C (a0 ^ 2) + PowerSeries.C v0 * PowerSeries.X ^ 2

noncomputable def vR : R := PowerSeries.C v0

private lemma map_two_eq_zero {α β : Type*} [CommRing α] [CommRing β]
    (h : β →+* α) (h2 : (2 : β) = 0) : (2 : α) = 0 := by
  rw [← map_ofNat h 2, h2, map_zero]

private lemma add_sq_of_two_eq_zero {α : Type*} [CommRing α]
    (h2 : (2 : α) = 0) (x y : α) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination x * y * h2

private lemma sub_eq_add_of_two_eq_zero {α : Type*} [CommRing α]
    (h2 : (2 : α) = 0) (x y : α) : x - y = x + y := by
  linear_combination -y * h2

private lemma h2_Z2 : (2 : ZMod 2) = 0 := by decide
private lemma h2_F0 : (2 : F0) = 0 := map_two_eq_zero (algebraMap (ZMod 2) F0) h2_Z2
private lemma h2_F : (2 : F) = 0 := map_two_eq_zero (algebraMap F0 F) h2_F0
private lemma h2_R : (2 : R) = 0 := map_two_eq_zero PowerSeries.C h2_F
private lemma h2_K : (2 : K) = 0 := map_two_eq_zero (algebraMap R K) h2_R
private lemma h2_polyF0 : (2 : Polynomial F0) = 0 := map_two_eq_zero Polynomial.C h2_F0

private lemma v_ne_zero : v ≠ 0 :=
  RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

private lemma v_not_sq (x : F0) : x ^ 2 ≠ v := by
  intro hx
  set p := RatFunc.num x
  set q := RatFunc.denom x
  have hq : q ≠ 0 := RatFunc.denom_ne_zero x
  have hq_alg : algebraMap (Polynomial (ZMod 2)) F0 q ≠ 0 :=
    RatFunc.algebraMap_ne_zero hq
  have hdiv : (algebraMap (Polynomial (ZMod 2)) F0 p /
      algebraMap (Polynomial (ZMod 2)) F0 q) ^ 2 =
      algebraMap (Polynomial (ZMod 2)) F0 Polynomial.X := by
    rw [RatFunc.num_div_denom]
    exact hx
  have hEqAlg : algebraMap (Polynomial (ZMod 2)) F0 (p ^ 2) =
      algebraMap (Polynomial (ZMod 2)) F0 (Polynomial.X * q ^ 2) := by
    rw [map_pow, map_mul, map_pow]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hq_alg)] at hdiv
    exact hdiv
  have hpoly : p ^ 2 = Polynomial.X * q ^ 2 :=
    RatFunc.algebraMap_injective _ hEqAlg
  have hp : p ≠ 0 := by
    intro hp0
    have h0 : Polynomial.X * q ^ 2 = 0 := by rw [← hpoly, hp0]; simp
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq) h0
  have hdeg := congr_arg Polynomial.natDegree hpoly
  rw [sq, Polynomial.natDegree_mul hp hp,
    Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq),
    Polynomial.natDegree_X, sq, Polynomial.natDegree_mul hq hq] at hdeg
  omega

private lemma v0_not_sq (x : F) : x ^ 2 ≠ v0 := by
  intro hx
  set p := RatFunc.num x
  set q := RatFunc.denom x
  have hq : q ≠ 0 := RatFunc.denom_ne_zero x
  have hq_alg : algebraMap (Polynomial F0) F q ≠ 0 :=
    RatFunc.algebraMap_ne_zero hq
  have hdiv : (algebraMap (Polynomial F0) F p /
      algebraMap (Polynomial F0) F q) ^ 2 =
      algebraMap (Polynomial F0) F (Polynomial.C v) := by
    rw [RatFunc.num_div_denom]
    exact hx
  have hEqAlg : algebraMap (Polynomial F0) F (p ^ 2) =
      algebraMap (Polynomial F0) F (Polynomial.C v * q ^ 2) := by
    rw [map_pow, map_mul, map_pow]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hq_alg)] at hdiv
    exact hdiv
  have hpoly : p ^ 2 = Polynomial.C v * q ^ 2 :=
    RatFunc.algebraMap_injective _ hEqAlg
  have hlc := congr_arg Polynomial.leadingCoeff hpoly
  simp only [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C] at hlc
  have hqlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  apply v_not_sq (p.leadingCoeff / q.leadingCoeff)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hqlc)]
  exact hlc

noncomputable def frobF0 : F0 →+* F0 where
  toFun c := c ^ 2
  map_one' := one_pow 2
  map_mul' a b := mul_pow a b 2
  map_zero' := zero_pow (by norm_num)
  map_add' a b := add_sq_of_two_eq_zero h2_F0 a b

noncomputable def sqMap : Polynomial F0 →+* Polynomial F0 :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

private lemma sqMap_monomial (k : ℕ) (c : F0) :
    sqMap (Polynomial.monomial k c) = Polynomial.monomial (2 * k) c := by
  change Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) (Polynomial.monomial k c) = _
  rw [Polynomial.eval₂_monomial, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma sqMap_coeff_even (P : Polynomial F0) (i : ℕ) :
    (sqMap P).coeff (2 * i) = P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, Polynomial.coeff_add, hp, hq]
  | monomial k c =>
    rw [sqMap_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : k = i
    · subst h; simp
    · have h2 : 2 * k ≠ 2 * i := by omega
      simp [h, h2]

private lemma sqMap_coeff_odd (P : Polynomial F0) (i : ℕ) :
    (sqMap P).coeff (2 * i + 1) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, Polynomial.coeff_add, hp, hq]
  | monomial k c =>
    rw [sqMap_monomial, Polynomial.coeff_monomial]
    have hne : 2 * k ≠ 2 * i + 1 := by omega
    simp [hne]

private lemma sqMap_injective : Function.Injective sqMap := by
  intro P Q hPQ
  ext i
  rw [← sqMap_coeff_even P i, ← sqMap_coeff_even Q i, hPQ]

private lemma sq_eq_sqMap_map_frob (P : Polynomial F0) :
    P ^ 2 = sqMap (P.map frobF0) := by
  let sqHom : Polynomial F0 →+* Polynomial F0 :=
    { toFun := fun Q => Q ^ 2
      map_one' := one_pow 2
      map_mul' := fun a b => mul_pow a b 2
      map_zero' := zero_pow (by norm_num)
      map_add' := fun a b => add_sq_of_two_eq_zero h2_polyF0 a b }
  have hEq : sqHom = sqMap.comp (Polynomial.mapRingHom frobF0) := by
    apply Polynomial.ringHom_ext
    · intro c
      change (Polynomial.C c) ^ 2 =
        Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) ((Polynomial.C c).map frobF0)
      rw [Polynomial.map_C, Polynomial.eval₂_C]
      exact (map_pow Polynomial.C c 2).symm
    · change (Polynomial.X : Polynomial F0) ^ 2 =
        Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) (Polynomial.X.map frobF0)
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  exact RingHom.congr_fun hEq P

private lemma exists_even_odd_split (P : Polynomial F0) :
    ∃ E O : Polynomial F0, P = sqMap E + Polynomial.X * sqMap O := by
  let E : Polynomial F0 :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (P.coeff (2 * i))
  let O : Polynomial F0 :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (P.coeff (2 * i + 1))
  refine ⟨E, O, ?_⟩
  ext n
  rw [Polynomial.coeff_add]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [sqMap_coeff_even]
    have hX : (Polynomial.X * sqMap O).coeff (2 * k) = 0 := by
      cases k with
      | zero => simp
      | succ m =>
        have hk : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hk, Polynomial.coeff_X_mul, sqMap_coeff_odd]
    rw [hX, add_zero]
    simp only [E, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [sqMap_coeff_odd, zero_add, Polynomial.coeff_X_mul, sqMap_coeff_even]
    simp only [O, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

noncomputable def c0 : F0 →+* R := PowerSeries.C.comp (algebraMap F0 F)

noncomputable def phi : Polynomial F0 →+* R :=
  Polynomial.eval₂RingHom c0 uR

private lemma constantCoeff_uR : PowerSeries.constantCoeff uR = a0 ^ 2 := by
  simp [uR]

private lemma constantCoeff_comp_phi :
    PowerSeries.constantCoeff.comp phi =
      (algebraMap (Polynomial F0) F).comp sqMap := by
  apply Polynomial.ringHom_ext
  · intro c
    change PowerSeries.constantCoeff (Polynomial.eval₂ c0 uR (Polynomial.C c)) =
      algebraMap (Polynomial F0) F
        (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) (Polynomial.C c))
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
    simp only [c0, RingHom.comp_apply, PowerSeries.constantCoeff_C]
    exact IsScalarTower.algebraMap_apply F0 (Polynomial F0) F c
  · change PowerSeries.constantCoeff (Polynomial.eval₂ c0 uR Polynomial.X) =
      algebraMap (Polynomial F0) F
        (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2) Polynomial.X)
    rw [Polynomial.eval₂_X, Polynomial.eval₂_X, constantCoeff_uR, map_pow]
    rfl

private lemma isUnit_phi_of_ne_zero {P : Polynomial F0} (hP : P ≠ 0) :
    IsUnit (phi P) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hcc : PowerSeries.constantCoeff (phi P) = algebraMap (Polynomial F0) F (sqMap P) :=
    RingHom.congr_fun constantCoeff_comp_phi P
  rw [hcc]
  have hsq : sqMap P ≠ 0 := by
    intro h0
    apply hP
    exact sqMap_injective (by rw [h0, map_zero])
  exact IsUnit.mk0 _ (RatFunc.algebraMap_ne_zero hsq)

noncomputable def psi : F →+* R :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial F0)) (S := F) (g := phi)
    (fun y => isUnit_phi_of_ne_zero (nonZeroDivisors.ne_zero y.2))

private lemma psi_algebraMap (P : Polynomial F0) :
    psi (algebraMap (Polynomial F0) F P) = phi P :=
  IsLocalization.lift_eq _ P

private lemma psi_a0 : psi a0 = uR := by
  rw [a0, psi_algebraMap]
  change Polynomial.eval₂ c0 uR Polynomial.X = uR
  rw [Polynomial.eval₂_X]

private lemma psi_v0 : psi v0 = vR := by
  rw [v0, psi_algebraMap]
  change Polynomial.eval₂ c0 uR (Polynomial.C v) = PowerSeries.C v0
  rw [Polynomial.eval₂_C]
  simp only [c0, RingHom.comp_apply]
  congr 1

private lemma psi_injective : Function.Injective psi :=
  RingHom.injective psi

private lemma constantCoeff_psi_algebraMap (P : Polynomial F0) :
    PowerSeries.constantCoeff (psi (algebraMap (Polynomial F0) F P)) =
      algebraMap (Polynomial F0) F (sqMap P) := by
  rw [psi_algebraMap]
  exact RingHom.congr_fun constantCoeff_comp_phi P

noncomputable def S : Subring R := psi.range

private lemma uR_mem_S : uR ∈ S := ⟨a0, psi_a0⟩
private lemma vR_mem_S : vR ∈ S := ⟨v0, psi_v0⟩

noncomputable def uS : S := ⟨uR, uR_mem_S⟩
noncomputable def vS : S := ⟨vR, vR_mem_S⟩

private lemma h2_S : (2 : S) = 0 := Subtype.ext h2_R
private lemma h2_polyS : (2 : Polynomial S) = 0 := map_two_eq_zero Polynomial.C h2_S

private lemma isField_S : IsField S where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨x, ⟨y, rfl⟩⟩ hx
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      apply Subtype.ext
      simp [hy0]
    refine ⟨⟨psi y⁻¹, ⟨y⁻¹, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change psi y * psi y⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hy, map_one]

private lemma coeff_two_sq (w : R) :
    PowerSeries.coeff 2 (w ^ 2) = (PowerSeries.coeff 1 w) ^ 2 := by
  have h0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, h0, Finset.sum_singleton]
  simp only [sq]
  linear_combination (PowerSeries.coeff 0 w * PowerSeries.coeff 2 w) * h2_F

private lemma coeff_two_uR : PowerSeries.coeff 2 uR = v0 := by
  simp only [uR, map_add, PowerSeries.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte,
    zero_add]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp

private lemma no_sqrt_uR (w : R) : w ^ 2 ≠ uR := by
  intro hw
  have h2 := congr_arg (PowerSeries.coeff 2) hw
  rw [coeff_two_sq, coeff_two_uR] at h2
  exact v0_not_sq (PowerSeries.coeff 1 w) h2

private lemma no_sqrt_vR (w : R) : w ^ 2 ≠ vR := by
  intro hw
  have h0 := congr_arg PowerSeries.constantCoeff hw
  simp only [map_pow, vR, PowerSeries.constantCoeff_C] at h0
  exact v0_not_sq (PowerSeries.constantCoeff w) h0

private lemma exists_constCoeff_decomp (z : F) :
    ∃ s1 s2 : S, z = PowerSeries.constantCoeff s1.1 + a0 * PowerSeries.constantCoeff s2.1 := by
  set P := RatFunc.num z
  set Q := RatFunc.denom z
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero z
  obtain ⟨E, O, hEO⟩ := exists_even_odd_split (P * Q)
  set D := Q.map frobF0
  have hD_sq : sqMap D = Q ^ 2 := (sq_eq_sqMap_map_frob Q).symm
  have hQ_alg : algebraMap (Polynomial F0) F Q ≠ 0 :=
    RatFunc.algebraMap_ne_zero hQ
  set x1 : F := algebraMap (Polynomial F0) F E / algebraMap (Polynomial F0) F D
  set x2 : F := algebraMap (Polynomial F0) F O / algebraMap (Polynomial F0) F D
  refine ⟨⟨psi x1, ⟨x1, rfl⟩⟩, ⟨psi x2, ⟨x2, rfl⟩⟩, ?_⟩
  have hc1 : PowerSeries.constantCoeff (psi x1) =
      algebraMap (Polynomial F0) F (sqMap E) / algebraMap (Polynomial F0) F (sqMap D) := by
    change (PowerSeries.constantCoeff.comp psi) x1 = _
    rw [map_div₀]
    exact congr_arg₂ (· / ·) (constantCoeff_psi_algebraMap E) (constantCoeff_psi_algebraMap D)
  have hc2 : PowerSeries.constantCoeff (psi x2) =
      algebraMap (Polynomial F0) F (sqMap O) / algebraMap (Polynomial F0) F (sqMap D) := by
    change (PowerSeries.constantCoeff.comp psi) x2 = _
    rw [map_div₀]
    exact congr_arg₂ (· / ·) (constantCoeff_psi_algebraMap O) (constantCoeff_psi_algebraMap D)
  rw [hc1, hc2, ← RatFunc.num_div_denom z]
  have hPQ : algebraMap (Polynomial F0) F P / algebraMap (Polynomial F0) F Q =
      algebraMap (Polynomial F0) F (P * Q) / algebraMap (Polynomial F0) F (Q ^ 2) := by
    rw [map_mul, map_pow, sq]
    field_simp [hQ_alg]
  rw [hPQ, hEO, ← hD_sq, map_add, map_mul, add_div, mul_div_assoc]
  rfl

private lemma isMaximalSubfield_S : OMA.S_mo_507808.IsMaximalSubfield S := by
  refine ⟨isField_S, ?_⟩
  intro T hT hST
  apply le_antisymm _ hST
  intro t ht
  let : Field T := hT.toField
  let cT : T →+* F := PowerSeries.constantCoeff.comp T.subtype
  have hcT_inj : Function.Injective cT := RingHom.injective cT
  obtain ⟨s1, s2, hz⟩ := exists_constCoeff_decomp (PowerSeries.constantCoeff t)
  by_cases hs2 : s2.1 = 0
  · have hEq : cT ⟨t, ht⟩ = cT ⟨s1.1, hST s1.2⟩ := by
      change PowerSeries.constantCoeff t = PowerSeries.constantCoeff s1.1
      rw [hz, hs2, map_zero, mul_zero, add_zero]
    have hsub := hcT_inj hEq
    have : t = s1.1 := congr_arg Subtype.val hsub
    rw [this]
    exact s1.2
  · exfalso
    let tT : T := ⟨t, ht⟩
    let s1T : T := ⟨s1.1, hST s1.2⟩
    let s2T : T := ⟨s2.1, hST s2.2⟩
    have hs2T : s2T ≠ 0 := fun h => hs2 (congr_arg Subtype.val h)
    have hcs2 : cT s2T ≠ 0 := by
      intro h0
      exact hs2T (hcT_inj (by rw [h0, map_zero]))
    let wT : T := (tT - s1T) * s2T⁻¹
    have hcw : cT wT = a0 := by
      simp only [wT, map_mul, map_sub, map_inv₀]
      have hdiff : cT tT - cT s1T = a0 * cT s2T := by
        change PowerSeries.constantCoeff t - PowerSeries.constantCoeff s1.1 =
          a0 * PowerSeries.constantCoeff s2.1
        rw [hz]
        ring
      rw [hdiff, mul_assoc, mul_inv_cancel₀ hcs2, mul_one]
    let uT : T := ⟨uR, hST uR_mem_S⟩
    have hsqEq : cT (wT ^ 2) = cT uT := by
      rw [map_pow, hcw]
      exact constantCoeff_uR.symm
    have hw_sq : wT ^ 2 = uT := hcT_inj hsqEq
    have hwR : (wT.1 : R) ^ 2 = uR := by
      have := congr_arg Subtype.val hw_sq
      simpa [uT] using this
    exact no_sqrt_uR wT.1 hwR

private lemma eq_X_mul_shift {p : R} (hp : PowerSeries.constantCoeff p = 0) :
    p = PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) p) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hp, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

private lemma no_sqrt_in_R_aux {r : R} (hr : ∀ w : R, w ^ 2 ≠ r) :
    ∀ n : ℕ, ∀ p q : R, PowerSeries.coeff n q ≠ 0 → p ^ 2 ≠ r * q ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro p q hq hpq
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at hq
    have hq_unit : IsUnit q := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hq)
    obtain ⟨uq, huq⟩ := hq_unit
    apply hr (p * (uq⁻¹ : Rˣ).1)
    have h1 : q * (uq⁻¹ : Rˣ).1 = 1 := by
      rw [← huq]
      exact_mod_cast Units.mul_inv uq
    calc
      (p * (uq⁻¹ : Rˣ).1) ^ 2 = p ^ 2 * ((uq⁻¹ : Rˣ).1) ^ 2 := mul_pow _ _ 2
      _ = r * q ^ 2 * ((uq⁻¹ : Rˣ).1) ^ 2 := by rw [hpq]
      _ = r * (q * (uq⁻¹ : Rˣ).1) ^ 2 := by ring
      _ = r := by rw [h1, one_pow, mul_one]
  | succ n ih =>
    intro p q hq hpq
    by_cases hq0 : PowerSeries.constantCoeff q = 0
    · have hp0 : PowerSeries.constantCoeff p = 0 := by
        have hcc := congr_arg PowerSeries.constantCoeff hpq
        simp only [map_pow, map_mul, hq0, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hcc
        exact sq_eq_zero_iff.mp hcc
      let p' : R := PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) p)
      let q' : R := PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) q)
      have hp_eq : p = PowerSeries.X * p' := eq_X_mul_shift hp0
      have hq_eq : q = PowerSeries.X * q' := eq_X_mul_shift hq0
      have hX2 : (PowerSeries.X : R) ^ 2 ≠ 0 := pow_ne_zero 2 PowerSeries.X_ne_zero
      have hpq' : p' ^ 2 = r * q' ^ 2 := by
        apply mul_left_cancel₀ hX2
        calc
          PowerSeries.X ^ 2 * p' ^ 2 = (PowerSeries.X * p') ^ 2 := by ring
          _ = p ^ 2 := by rw [← hp_eq]
          _ = r * q ^ 2 := hpq
          _ = r * (PowerSeries.X * q') ^ 2 := by rw [hq_eq]
          _ = PowerSeries.X ^ 2 * (r * q' ^ 2) := by ring
      have hq'_ne : PowerSeries.coeff n q' ≠ 0 := by
        rwa [PowerSeries.coeff_mk]
      exact ih p' q' hq'_ne hpq'
    · have hq_unit : IsUnit q := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hq0)
      obtain ⟨uq, huq⟩ := hq_unit
      apply hr (p * (uq⁻¹ : Rˣ).1)
      have h1 : q * (uq⁻¹ : Rˣ).1 = 1 := by
        rw [← huq]
        exact_mod_cast Units.mul_inv uq
      calc
        (p * (uq⁻¹ : Rˣ).1) ^ 2 = p ^ 2 * ((uq⁻¹ : Rˣ).1) ^ 2 := mul_pow _ _ 2
        _ = r * q ^ 2 * ((uq⁻¹ : Rˣ).1) ^ 2 := by rw [hpq]
        _ = r * (q * (uq⁻¹ : Rˣ).1) ^ 2 := by ring
        _ = r := by rw [h1, one_pow, mul_one]

private lemma no_sqrt_in_K {r : R} (hr : ∀ w : R, w ^ 2 ≠ r) (x : K) :
    x ^ 2 ≠ algebraMap R K r := by
  intro hx
  obtain ⟨⟨p, q⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
  change IsLocalization.mk' K p q = x at hmk
  have hq : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpx : algebraMap R K p = x * algebraMap R K (q : R) := by
    rw [← hmk, mul_comm]
    exact (IsLocalization.mk'_spec' K p q).symm
  have hEqK : algebraMap R K (p ^ 2) = algebraMap R K (r * (q : R) ^ 2) := by
    rw [map_pow, map_mul, map_pow, hpx, mul_pow, hx]
  have hpq : p ^ 2 = r * (q : R) ^ 2 := IsFractionRing.injective R K hEqK
  have hex : ∃ n : ℕ, PowerSeries.coeff n (q : R) ≠ 0 := by
    by_contra h
    push Not at h
    apply hq
    ext n
    simpa using h n
  obtain ⟨n, hn⟩ := hex
  exact no_sqrt_in_R_aux hr n p q hn hpq

private lemma irreducible_X_sq_sub_C {L : Type*} [Field L] {c : L}
    (hc : ∀ x : L, x ^ 2 ≠ c) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C c : Polynomial L) := by
  set p : Polynomial L := Polynomial.X ^ 2 - Polynomial.C c
  have hp_deg : p.natDegree = 2 := by
    have h1 : (Polynomial.C c : Polynomial L).natDegree <
        (Polynomial.X ^ 2 : Polynomial L).natDegree := by
      simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1]
    simp
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp_deg
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha : a ≠ 0 := fun h => hp_ne (by rw [hab, h, zero_mul])
    have hb : b ≠ 0 := fun h => hp_ne (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, hp_deg]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      have ha_c : a.coeff 0 ≠ 0 := by
        intro h0
        apply ha
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, h0, map_zero]
      exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ha_c)
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        have hb_c : b.coeff 0 ≠ 0 := by
          intro h0
          apply hb
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, h0, map_zero]
        exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hb_c)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have ha_eq : a = Polynomial.C (a.coeff 0) + Polynomial.C (a.coeff 1) * Polynomial.X := by
          apply Polynomial.ext
          intro n
          match n with
          | 0 => simp
          | 1 => simp
          | n + 2 =>
            simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
              Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ↓reduceIte,
              zero_add]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have ha1_ne : a.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr ha
          rwa [Polynomial.leadingCoeff, ha1] at this
        set r : L := -(a.coeff 0) / a.coeff 1
        have har : a.eval r = 0 := by
          conv_lhs => rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          field_simp [ha1_ne]
          ring
        have hpr : p.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, har, zero_mul]
        simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hpr
        exact hc r hpr

private lemma quad_quot_algEquiv {L : Type*} [Field L]
    (h2 : (2 : L) = 0) (u v a x : L) (hx : x ≠ 0) (hu : u = a ^ 2 + x ^ 2 * v) :
    Nonempty ((Polynomial L ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C u}) ≃ₐ[L]
      (Polynomial L ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C v})) := by
  have h2p : (2 : Polynomial L) = 0 := map_two_eq_zero Polynomial.C h2
  set fk : Polynomial L := Polynomial.X ^ 2 - Polynomial.C u
  set gk : Polynomial L := Polynomial.X ^ 2 - Polynomial.C v
  set qg := Ideal.Quotient.mk (Ideal.span {gk})
  set qf := Ideal.Quotient.mk (Ideal.span {fk})
  let fwdPoly : Polynomial L →ₐ[L] Polynomial L ⧸ Ideal.span {gk} :=
    Polynomial.aeval (qg (Polynomial.C a + Polynomial.C x * Polynomial.X))
  have hfwd_fk : fwdPoly fk = 0 := by
    simp only [fk, fwdPoly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change qg (Polynomial.C a + Polynomial.C x * Polynomial.X) ^ 2 - qg (Polynomial.C u) = 0
    rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨Polynomial.C (x ^ 2), ?_⟩
    rw [add_sq_of_two_eq_zero h2p, mul_pow, hu, map_add, map_mul, ← map_pow, ← map_pow]
    simp only [gk]
    ring
  have hfwd_ker : ∀ p ∈ Ideal.span {fk}, fwdPoly p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul, hfwd_fk, zero_mul]
  let fwd : (Polynomial L ⧸ Ideal.span {fk}) →ₐ[L] (Polynomial L ⧸ Ideal.span {gk}) :=
    Ideal.Quotient.liftₐ (Ideal.span {fk}) fwdPoly hfwd_ker
  let bwdPoly : Polynomial L →ₐ[L] Polynomial L ⧸ Ideal.span {fk} :=
    Polynomial.aeval (qf (Polynomial.C x⁻¹ * (Polynomial.X - Polynomial.C a)))
  have hbwd_gk : bwdPoly gk = 0 := by
    simp only [gk, bwdPoly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change qf (Polynomial.C x⁻¹ * (Polynomial.X - Polynomial.C a)) ^ 2 - qf (Polynomial.C v) = 0
    rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨Polynomial.C (x⁻¹ ^ 2), ?_⟩
    have hinv : x⁻¹ ^ 2 * x ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
    have hxa : (Polynomial.X - Polynomial.C a) ^ 2 = Polynomial.X ^ 2 + Polynomial.C (a ^ 2) := by
      rw [sub_eq_add_of_two_eq_zero h2p, add_sq_of_two_eq_zero h2p, ← map_pow]
    rw [mul_pow, hxa, ← map_pow]
    have hcalc : Polynomial.C (x⁻¹ ^ 2) * (Polynomial.X ^ 2 + Polynomial.C (a ^ 2)) -
        Polynomial.C v =
        Polynomial.C (x⁻¹ ^ 2) * (Polynomial.X ^ 2 - Polynomial.C (a ^ 2 + x ^ 2 * v)) +
        Polynomial.C (2 * x⁻¹ ^ 2 * a ^ 2) := by
      calc
        Polynomial.C (x⁻¹ ^ 2) * (Polynomial.X ^ 2 + Polynomial.C (a ^ 2)) - Polynomial.C v
          = Polynomial.C (x⁻¹ ^ 2) * (Polynomial.X ^ 2 + Polynomial.C (a ^ 2)) -
              Polynomial.C (x⁻¹ ^ 2 * x ^ 2 * v) := by rw [hinv, one_mul]
        _ = Polynomial.C (x⁻¹ ^ 2) * (Polynomial.X ^ 2 - Polynomial.C (a ^ 2 + x ^ 2 * v)) +
              Polynomial.C (2 * x⁻¹ ^ 2 * a ^ 2) := by
            simp only [map_add, map_mul, map_ofNat]
            ring
    rw [hcalc, h2, zero_mul, zero_mul, map_zero, add_zero, ← hu, mul_comm]
  have hbwd_ker : ∀ p ∈ Ideal.span {gk}, bwdPoly p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul, hbwd_gk, zero_mul]
  let bwd : (Polynomial L ⧸ Ideal.span {gk}) →ₐ[L] (Polynomial L ⧸ Ideal.span {fk}) :=
    Ideal.Quotient.liftₐ (Ideal.span {gk}) bwdPoly hbwd_ker
  have hbf : bwd.comp fwd = AlgHom.id L _ := by
    apply Ideal.Quotient.algHom_ext L
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    change bwd (fwd (qf Polynomial.X)) = qf Polynomial.X
    have h1 : fwd (qf Polynomial.X) = qg (Polynomial.C a + Polynomial.C x * Polynomial.X) := by
      change fwdPoly Polynomial.X = _
      simp [fwdPoly]
    rw [h1]
    have h2' : bwd (qg (Polynomial.C a + Polynomial.C x * Polynomial.X)) =
        bwdPoly (Polynomial.C a + Polynomial.C x * Polynomial.X) := rfl
    rw [h2']
    simp only [bwdPoly, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change qf (Polynomial.C a) + qf (Polynomial.C x) *
      qf (Polynomial.C x⁻¹ * (Polynomial.X - Polynomial.C a)) = qf Polynomial.X
    rw [← map_mul, ← map_add]
    congr 1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hx, map_one, one_mul]
    ring
  have hfb : fwd.comp bwd = AlgHom.id L _ := by
    apply Ideal.Quotient.algHom_ext L
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    change fwd (bwd (qg Polynomial.X)) = qg Polynomial.X
    have h1 : bwd (qg Polynomial.X) = qf (Polynomial.C x⁻¹ * (Polynomial.X - Polynomial.C a)) := by
      change bwdPoly Polynomial.X = _
      simp [bwdPoly]
    rw [h1]
    have h2' : fwd (qf (Polynomial.C x⁻¹ * (Polynomial.X - Polynomial.C a))) =
        fwdPoly (Polynomial.C x⁻¹ * (Polynomial.X - Polynomial.C a)) := rfl
    rw [h2']
    simp only [fwdPoly, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
    change qg (Polynomial.C x⁻¹) *
      (qg (Polynomial.C a + Polynomial.C x * Polynomial.X) - qg (Polynomial.C a)) =
      qg Polynomial.X
    rw [← map_sub, ← map_mul]
    congr 1
    have : Polynomial.C a + Polynomial.C x * Polynomial.X - Polynomial.C a =
        Polynomial.C x * Polynomial.X := by ring
    rw [this, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hx, map_one, one_mul]
  exact ⟨AlgEquiv.ofAlgHom fwd bwd hfb hbf⟩

noncomputable def emb : S →+* K := (algebraMap R K).comp S.subtype
noncomputable def fPoly : Polynomial S := Polynomial.X ^ 2 - Polynomial.C uS
noncomputable def gPoly : Polynomial S := Polynomial.X ^ 2 - Polynomial.C vS

private lemma emb_uS : emb uS = algebraMap R K uR := rfl
private lemma emb_vS : emb vS = algebraMap R K vR := rfl

private lemma fPoly_map : fPoly.map emb = Polynomial.X ^ 2 - Polynomial.C (emb uS) := by
  simp [fPoly]

private lemma gPoly_map : gPoly.map emb = Polynomial.X ^ 2 - Polynomial.C (emb vS) := by
  simp [gPoly]

private lemma irreducible_X_sq_sub_C_of_isField {A : Type*} [CommRing A]
    (hA : IsField A) {c : A} (hc : ∀ x : A, x ^ 2 ≠ c) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C c : Polynomial A) := by
  let : Field A := hA.toField
  exact irreducible_X_sq_sub_C hc

private lemma isField_K : IsField K where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨⟨p, q⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
    change IsLocalization.mk' K p q = x at hmk
    have hp : p ≠ 0 := by
      intro hp0
      apply hx
      rw [← hmk, hp0, IsLocalization.mk'_zero]
    let pM : nonZeroDivisors R := ⟨p, mem_nonZeroDivisors_of_ne_zero hp⟩
    refine ⟨IsLocalization.mk' K q.1 pM, ?_⟩
    rw [← hmk, ← IsLocalization.mk'_mul, mul_comm p q.1]
    exact IsLocalization.mk'_self K (q * pM).2

private lemma irred_fPoly_map : Irreducible (fPoly.map emb) := by
  rw [fPoly_map, emb_uS]
  exact irreducible_X_sq_sub_C_of_isField isField_K (no_sqrt_in_K no_sqrt_uR)

private lemma irred_gPoly_map : Irreducible (gPoly.map emb) := by
  rw [gPoly_map, emb_vS]
  exact irreducible_X_sq_sub_C_of_isField isField_K (no_sqrt_in_K no_sqrt_vR)

private lemma irred_fPoly : Irreducible fPoly := by
  apply irreducible_X_sq_sub_C_of_isField isField_S
  intro s hs
  exact no_sqrt_uR s.1 (congr_arg Subtype.val hs)

private lemma irred_gPoly : Irreducible gPoly := by
  apply irreducible_X_sq_sub_C_of_isField isField_S
  intro s hs
  exact no_sqrt_vR s.1 (congr_arg Subtype.val hs)

private lemma kAlgEquiv_nonempty :
    Nonempty ((Polynomial K ⧸ Ideal.span {fPoly.map emb}) ≃ₐ[K]
      (Polynomial K ⧸ Ideal.span {gPoly.map emb})) := by
  set aK : K := algebraMap R K (PowerSeries.C a0)
  set xK : K := algebraMap R K PowerSeries.X
  have hxK : xK ≠ 0 := by
    intro h0
    have hEq : algebraMap R K PowerSeries.X = algebraMap R K 0 := by
      rw [map_zero]
      exact h0
    exact PowerSeries.X_ne_zero (IsFractionRing.injective R K hEq)
  have huK : emb uS = aK ^ 2 + xK ^ 2 * emb vS := by
    rw [emb_uS, emb_vS]
    simp only [uR, vR, map_add, map_mul, map_pow, aK, xK]
    ring
  rw [fPoly_map, gPoly_map]
  exact quad_quot_algEquiv h2_K (emb uS) (emb vS) aK xK hxK huK

private lemma not_sAlgEquiv :
    ¬ Nonempty ((Polynomial S ⧸ Ideal.span {fPoly}) ≃ₐ[S]
      (Polynomial S ⧸ Ideal.span {gPoly})) := by
  rintro ⟨e⟩
  set qf := Ideal.Quotient.mk (Ideal.span {fPoly})
  set qg := Ideal.Quotient.mk (Ideal.span {gPoly})
  set y := e (qf Polynomial.X)
  have hy_sq : y ^ 2 = qg (Polynomial.C uS) := by
    have hfx : (qf Polynomial.X) ^ 2 = qf (Polynomial.C uS) := by
      rw [← sub_eq_zero, ← map_pow, ← map_sub]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton fPoly)
    have h1 : y ^ 2 = e (qf (Polynomial.C uS)) := by
      rw [← map_pow, hfx]
    have h2 : e (qf (Polynomial.C uS)) = qg (Polynomial.C uS) := by
      exact e.commutes uS
    rw [h1, h2]
  obtain ⟨p0, hp0⟩ := Ideal.Quotient.mk_surjective y
  have hg_monic : gPoly.Monic := by
    rw [gPoly]
    exact Polynomial.monic_X_pow_sub_C vS (by norm_num)
  have hg_deg : gPoly.natDegree = 2 := by
    rw [gPoly]
    have h1 : (Polynomial.C vS : Polynomial S).natDegree <
        (Polynomial.X ^ 2 : Polynomial S).natDegree := by
      simp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1]
    simp
  set r := p0 %ₘ gPoly
  have hr_mk : qg r = y := by
    rw [← hp0]
    symm
    rw [Ideal.Quotient.eq]
    have hdiv := Polynomial.modByMonic_add_div p0 gPoly
    have hsub : p0 - r = gPoly * (p0 /ₘ gPoly) := by
      linear_combination -hdiv
    rw [hsub, Ideal.mem_span_singleton]
    exact ⟨p0 /ₘ gPoly, rfl⟩
  have hr_deg : r.degree < gPoly.degree :=
    Polynomial.degree_modByMonic_lt p0 hg_monic
  have hg_degree : gPoly.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
    rfl
  rw [hg_degree] at hr_deg
  set α : S := r.coeff 0
  set β : S := r.coeff 1
  have hr_eq : r = Polynomial.C α + Polynomial.C β * Polynomial.X := by
    apply Polynomial.ext
    intro n
    match n with
    | 0 => simp [α]
    | 1 => simp [β]
    | n + 2 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_mul_X,
        Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ↓reduceIte, zero_add]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hr_deg (by exact_mod_cast (by omega : 2 ≤ n + 2)))
  have hmem : (Polynomial.C α + Polynomial.C β * Polynomial.X) ^ 2 - Polynomial.C uS ∈
      Ideal.span {gPoly} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hr_eq, hr_mk, hy_sq, sub_self]
  have hconst_mem : Polynomial.C (α ^ 2 + β ^ 2 * vS - uS) ∈ Ideal.span {gPoly} := by
    have hdecomp : Polynomial.C (α ^ 2 + β ^ 2 * vS - uS) =
        ((Polynomial.C α + Polynomial.C β * Polynomial.X) ^ 2 - Polynomial.C uS) -
        Polynomial.C (β ^ 2) * gPoly := by
      rw [add_sq_of_two_eq_zero h2_polyS, mul_pow, gPoly, map_sub, map_add, map_mul,
        ← map_pow, ← map_pow]
      ring
    rw [hdecomp]
    exact Ideal.sub_mem _ hmem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton gPoly)))
  rw [Ideal.mem_span_singleton] at hconst_mem
  obtain ⟨h, hh⟩ := hconst_mem
  have hh0 : h = 0 := by
    by_contra hne
    have hd := congr_arg Polynomial.natDegree hh
    rw [Polynomial.natDegree_C, hg_monic.natDegree_mul' hne, hg_deg] at hd
    omega
  rw [hh0, mul_zero] at hh
  have hS_eq : α ^ 2 + β ^ 2 * vS = uS := by
    have := Polynomial.C_eq_zero.mp hh
    exact sub_eq_zero.mp this
  obtain ⟨x, hx⟩ := α.2
  obtain ⟨yF, hyF⟩ := β.2
  have hR_eq : psi (x ^ 2 + yF ^ 2 * v0) = psi a0 := by
    rw [map_add, map_mul, map_pow, map_pow, hx, hyF, psi_v0, psi_a0]
    exact congr_arg Subtype.val hS_eq
  have hF_eq : x ^ 2 + yF ^ 2 * v0 = a0 := psi_injective hR_eq
  set P1 := RatFunc.num x
  set D1 := RatFunc.denom x
  set Q1 := RatFunc.num yF
  set D2 := RatFunc.denom yF
  have hD1 : D1 ≠ 0 := RatFunc.denom_ne_zero x
  have hD2 : D2 ≠ 0 := RatFunc.denom_ne_zero yF
  set P := P1 * D2
  set Q := Q1 * D1
  set D := D1 * D2
  have hD : D ≠ 0 := mul_ne_zero hD1 hD2
  have hD1_alg : algebraMap (Polynomial F0) F D1 ≠ 0 := RatFunc.algebraMap_ne_zero hD1
  have hD2_alg : algebraMap (Polynomial F0) F D2 ≠ 0 := RatFunc.algebraMap_ne_zero hD2
  have hD_alg : algebraMap (Polynomial F0) F D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hx_eq : x = algebraMap (Polynomial F0) F P / algebraMap (Polynomial F0) F D := by
    rw [← RatFunc.num_div_denom x]
    change algebraMap (Polynomial F0) F P1 / algebraMap (Polynomial F0) F D1 =
      algebraMap (Polynomial F0) F (P1 * D2) / algebraMap (Polynomial F0) F (D1 * D2)
    rw [map_mul, map_mul]
    field_simp [hD1_alg, hD2_alg]
  have hy_eq : yF = algebraMap (Polynomial F0) F Q / algebraMap (Polynomial F0) F D := by
    rw [← RatFunc.num_div_denom yF]
    change algebraMap (Polynomial F0) F Q1 / algebraMap (Polynomial F0) F D2 =
      algebraMap (Polynomial F0) F (Q1 * D1) / algebraMap (Polynomial F0) F (D1 * D2)
    rw [map_mul, map_mul]
    field_simp [hD1_alg, hD2_alg]
  have hEqAlg : algebraMap (Polynomial F0) F (P ^ 2 + Polynomial.C v * Q ^ 2) =
      algebraMap (Polynomial F0) F (Polynomial.X * D ^ 2) := by
    rw [hx_eq, hy_eq] at hF_eq
    simp only [map_add, map_mul, map_pow]
    change (algebraMap (Polynomial F0) F P) ^ 2 + v0 * (algebraMap (Polynomial F0) F Q) ^ 2 =
      a0 * (algebraMap (Polynomial F0) F D) ^ 2
    have hD2_ne : (algebraMap (Polynomial F0) F D) ^ 2 ≠ 0 := pow_ne_zero 2 hD_alg
    have := congr_arg (· * (algebraMap (Polynomial F0) F D) ^ 2) hF_eq
    simp only [add_mul, div_pow, mul_comm _ v0] at this
    rw [div_mul_cancel₀ _ hD2_ne, mul_assoc, div_mul_cancel₀ _ hD2_ne] at this
    exact this
  have hpoly : P ^ 2 + Polynomial.C v * Q ^ 2 = Polynomial.X * D ^ 2 :=
    RatFunc.algebraMap_injective _ hEqAlg
  set k := D.natDegree
  have hcoeff := congr_arg (fun T : Polynomial F0 => T.coeff (2 * k + 1)) hpoly
  rw [Polynomial.coeff_add, sq_eq_sqMap_map_frob P, sqMap_coeff_odd, zero_add,
    Polynomial.coeff_C_mul, sq_eq_sqMap_map_frob Q, sqMap_coeff_odd, mul_zero,
    Polynomial.coeff_X_mul, sq_eq_sqMap_map_frob D, sqMap_coeff_even,
    Polynomial.coeff_map] at hcoeff
  have hlc : D.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD
  have hlc2 : frobF0 (D.coeff k) ≠ 0 := pow_ne_zero 2 hlc
  exact hlc2 hcoeff.symm

end Mo507808Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507808.main) := by
  intro hmain
  have hS := hmain Mo507808Disproof.R inferInstance Mo507808Disproof.S
    Mo507808Disproof.isMaximalSubfield_S
    Mo507808Disproof.fPoly Mo507808Disproof.gPoly
    Mo507808Disproof.irred_fPoly Mo507808Disproof.irred_gPoly
    Mo507808Disproof.irred_fPoly_map Mo507808Disproof.irred_gPoly_map
    Mo507808Disproof.kAlgEquiv_nonempty
  exact Mo507808Disproof.not_sAlgEquiv hS
