import OMAStatements.S_mo_131433

namespace OMA.P_mo_131433

open OMA.S_mo_131433

/-!
# Disproof of MO 131433

We exhibit the smooth projective curve `X = ℙ¹_ℂ` (`ambientDim = 1`, `dim = 1`, `ideal = ⊥`)
covered by its two standard affine charts `U₀ = D_+(X₀) = Spec ℂ[t]` and
`U₁ = D_+(X₁) = Spec ℂ[t⁻¹]`, together with the reduced simple normal crossings divisor
`D = {0} ∪ {∞}` (`numComponents = 2`, complement `U = ℙ¹_ℂ \ {0, ∞} = 𝔾_{m,ℂ}`).

On `(ℙ¹_ℂ, {0, ∞})`:
* `dim_ℂ H^q(ℙ¹, Ω^p(log D))` equals `1` for `(p, q) ∈ {(0, 0), (1, 0)}` and `0` otherwise,
  so the logarithmic Hodge polynomial is `L(u, v) = 1 - u`.
* Deligne's mixed Hodge numbers `h^{p, q}[H^k(𝔾_m)]` equal `1` for `(k, p, q) = (0, 0, 0)`
  and `(k, p, q) = (1, 1, 1)` (since `H^1(𝔾_m) = ℂ · [dt/t]` has Hodge filtration `F^1 = ⊤`,
  `F^2 = ⊥` and shifted weight filtration `W_1 = Im(ℍ^1(Ω^•_{ℙ¹})) = ⊥`, `W_2 = ⊤`), and `0`
  otherwise, so the mixed Hodge polynomial is `H(u, v) = 1 - u v`.

Evaluating at `(u, v) = (1, 0)` gives `H(1, 0) = 1 ≠ 0 = L(1, 0)`, refuting `main`.
-/

/-! ## Section 1: Function field and coordinate rings of `ℙ¹_ℂ` -/

noncomputable abbrev I0 : Ideal (HomogPoly 1) := ⊥

instance instPrimeI0 : I0.IsPrime := Ideal.isPrime_bot

abbrev Q0 : Type := HomogPoly 1 ⧸ I0
abbrev F0 : Type := FractionRing Q0
abbrev K0 : Type := FuncField I0

noncomputable def mkQ0 : HomogPoly 1 →ₐ[ℂ] Q0 := Ideal.Quotient.mkₐ ℂ I0

noncomputable def toF0 : HomogPoly 1 →ₐ[ℂ] F0 :=
  (IsScalarTower.toAlgHom ℂ Q0 F0).comp mkQ0

lemma toF0_injective : Function.Injective toF0 := by
  intro a b hab
  have h1 : mkQ0 a = mkQ0 b := IsFractionRing.injective Q0 F0 hab
  have h2 : a - b ∈ I0 := Ideal.Quotient.eq.mp h1
  exact sub_eq_zero.mp h2

lemma toF0_eq_zero_iff (f : HomogPoly 1) : toF0 f = 0 ↔ f = 0 := by
  rw [← map_zero toF0]
  exact toF0_injective.eq_iff

noncomputable def qX0 : F0 := toF0 (MvPolynomial.X 0)
noncomputable def qX1 : F0 := toF0 (MvPolynomial.X 1)

lemma qX0_ne_zero : qX0 ≠ 0 := by
  rw [qX0, ne_eq, toF0_eq_zero_iff]
  exact MvPolynomial.X_ne_zero 0

lemma qX1_ne_zero : qX1 ≠ 0 := by
  rw [qX1, ne_eq, toF0_eq_zero_iff]
  exact MvPolynomial.X_ne_zero 1

lemma X0_not_mem_I0 : (MvPolynomial.X 0 : HomogPoly 1) ∉ I0 := by
  simp [I0, MvPolynomial.X_ne_zero]

lemma X1_not_mem_I0 : (MvPolynomial.X 1 : HomogPoly 1) ∉ I0 := by
  simp [I0, MvPolynomial.X_ne_zero]

lemma qX1_div_qX0_mem : qX1 / qX0 ∈ funcFieldSub I0 :=
  IntermediateField.subset_adjoin ℂ (funcFieldSet I0)
    ⟨1, MvPolynomial.X 1, MvPolynomial.X 0,
      MvPolynomial.isHomogeneous_X ℂ 1, MvPolynomial.isHomogeneous_X ℂ 0,
      X0_not_mem_I0, rfl⟩

noncomputable def tK : K0 := ⟨qX1 / qX0, qX1_div_qX0_mem⟩

lemma funcFieldVal_eq_iff (x y : K0) : funcFieldVal x = funcFieldVal y ↔ x = y :=
  Subtype.ext_iff.symm

lemma funcFieldVal_add (x y : K0) : funcFieldVal (x + y) = funcFieldVal x + funcFieldVal y := rfl
lemma funcFieldVal_mul (x y : K0) : funcFieldVal (x * y) = funcFieldVal x * funcFieldVal y := rfl
lemma funcFieldVal_div (x y : K0) : funcFieldVal (x / y) = funcFieldVal x / funcFieldVal y := rfl
lemma funcFieldVal_inv (x : K0) : funcFieldVal x⁻¹ = (funcFieldVal x)⁻¹ := rfl
lemma funcFieldVal_pow (x : K0) (n : ℕ) : funcFieldVal (x ^ n) = (funcFieldVal x) ^ n := rfl
lemma funcFieldVal_zpow (x : K0) (n : ℤ) : funcFieldVal (x ^ n) = (funcFieldVal x) ^ n := rfl
lemma funcFieldVal_zero : funcFieldVal (0 : K0) = 0 := rfl
lemma funcFieldVal_one : funcFieldVal (1 : K0) = 1 := rfl
lemma funcFieldVal_algebraMap (c : ℂ) :
    funcFieldVal (algebraMap ℂ K0 c) = algebraMap ℂ F0 c := rfl

lemma tK_val : funcFieldVal tK = qX1 / qX0 := rfl

lemma tK_ne_zero : tK ≠ 0 := by
  intro h
  have hv : qX1 / qX0 = 0 := congrArg funcFieldVal h
  exact div_ne_zero qX1_ne_zero qX0_ne_zero hv

lemma tK_inv_val : funcFieldVal tK⁻¹ = qX0 / qX1 := by
  rw [funcFieldVal_inv, tK_val, inv_div]

/-- Homogenization of `P : Polynomial ℂ` to degree `m` in `(X₀, X₁)` with `X₀` homogenizing. -/
noncomputable def homog0 (m : ℕ) (P : Polynomial ℂ) : HomogPoly 1 :=
  ∑ k ∈ Finset.range (m + 1),
    MvPolynomial.C (P.coeff k) * MvPolynomial.X 0 ^ (m - k) * MvPolynomial.X 1 ^ k

/-- Homogenization with `X₁` homogenizing (`t⁻¹ = X₀ / X₁`). -/
noncomputable def homog1 (m : ℕ) (P : Polynomial ℂ) : HomogPoly 1 :=
  ∑ k ∈ Finset.range (m + 1),
    MvPolynomial.C (P.coeff k) * MvPolynomial.X 1 ^ (m - k) * MvPolynomial.X 0 ^ k

noncomputable def dehom0 : HomogPoly 1 →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![1, Polynomial.X]

noncomputable def dehom1 : HomogPoly 1 →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X, 1]

lemma homog0_isHomogeneous (m : ℕ) (P : Polynomial ℂ) : (homog0 m P).IsHomogeneous m := by
  unfold homog0
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (MvPolynomial.C (P.coeff k) : HomogPoly 1).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h2 : (MvPolynomial.X 0 ^ (m - k) : HomogPoly 1).IsHomogeneous (m - k) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow (m - k)
  have h3 : (MvPolynomial.X 1 ^ k : HomogPoly 1).IsHomogeneous k := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow k
  have h12 := h1.mul h2
  have h123 := h12.mul h3
  rwa [zero_add, Nat.sub_add_cancel hkm] at h123

lemma homog1_isHomogeneous (m : ℕ) (P : Polynomial ℂ) : (homog1 m P).IsHomogeneous m := by
  unfold homog1
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (MvPolynomial.C (P.coeff k) : HomogPoly 1).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have h2 : (MvPolynomial.X 1 ^ (m - k) : HomogPoly 1).IsHomogeneous (m - k) := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow (m - k)
  have h3 : (MvPolynomial.X 0 ^ k : HomogPoly 1).IsHomogeneous k := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow k
  have h123 := (h1.mul h2).mul h3
  rwa [zero_add, Nat.sub_add_cancel hkm] at h123

lemma dehom0_homog0 (m : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ m) :
    dehom0 (homog0 m P) = P := by
  unfold homog0
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      dehom0 (MvPolynomial.C (P.coeff k) * MvPolynomial.X 0 ^ (m - k) * MvPolynomial.X 1 ^ k) =
        Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    intro k _
    simp [dehom0, MvPolynomial.aeval_X]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP)).symm

lemma dehom0_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    dehom0 (MvPolynomial.monomial d c) = Polynomial.C c * Polynomial.X ^ (d 1) := by
  simp [dehom0, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

lemma dehom1_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    dehom1 (MvPolynomial.monomial d c) = Polynomial.C c * Polynomial.X ^ (d 0) := by
  simp [dehom1, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

lemma homog0_dehom0 {m : ℕ} {f : HomogPoly 1} (hf : f.IsHomogeneous m) :
    homog0 m (dehom0 f) = f ∧ (dehom0 f).natDegree ≤ m := by
  have hdeg : ∀ d ∈ f.support, d 0 + d 1 = m := by
    intro d hd
    have h := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  have hdehom : dehom0 f = ∑ d ∈ f.support, Polynomial.C (MvPolynomial.coeff d f) *
      Polynomial.X ^ (d 1) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => dehom0_monomial d _
  have hnat : (dehom0 f).natDegree ≤ m := by
    rw [hdehom]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    calc (Polynomial.C (MvPolynomial.coeff d f) * Polynomial.X ^ (d 1)).natDegree
        ≤ (Polynomial.C (MvPolynomial.coeff d f)).natDegree + (Polynomial.X ^ (d 1)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + d 1 := by simp
      _ ≤ d 0 + d 1 := by omega
      _ = m := hdeg d hd
  refine ⟨?_, hnat⟩
  have hcoeff : ∀ k : ℕ, (dehom0 f).coeff k =
      ∑ d ∈ f.support, if d 1 = k then MvPolynomial.coeff d f else 0 := by
    intro k
    rw [hdehom, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]; simp [eq_comm]
  unfold homog0
  simp_rw [hcoeff, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : d 1 ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range]
    have := hdeg d hd
    omega
  rw [Finset.sum_eq_single (d 1)]
  · simp only [↓reduceIte]
    have h0 : m - d 1 = d 0 := by have := hdeg d hd; omega
    rw [h0]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  · intro k _ hk
    simp [hk.symm]
  · intro h; exact absurd hd1 h

lemma homog1_dehom1 {m : ℕ} {f : HomogPoly 1} (hf : f.IsHomogeneous m) :
    homog1 m (dehom1 f) = f ∧ (dehom1 f).natDegree ≤ m := by
  have hdeg : ∀ d ∈ f.support, d 0 + d 1 = m := by
    intro d hd
    have h := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  have hdehom : dehom1 f = ∑ d ∈ f.support, Polynomial.C (MvPolynomial.coeff d f) *
      Polynomial.X ^ (d 0) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => dehom1_monomial d _
  have hnat : (dehom1 f).natDegree ≤ m := by
    rw [hdehom]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    calc (Polynomial.C (MvPolynomial.coeff d f) * Polynomial.X ^ (d 0)).natDegree
        ≤ (Polynomial.C (MvPolynomial.coeff d f)).natDegree + (Polynomial.X ^ (d 0)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + d 0 := by simp
      _ ≤ d 0 + d 1 := by omega
      _ = m := hdeg d hd
  refine ⟨?_, hnat⟩
  have hcoeff : ∀ k : ℕ, (dehom1 f).coeff k =
      ∑ d ∈ f.support, if d 0 = k then MvPolynomial.coeff d f else 0 := by
    intro k
    rw [hdehom, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]; simp [eq_comm]
  unfold homog1
  simp_rw [hcoeff, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d 0 ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range]
    have := hdeg d hd
    omega
  rw [Finset.sum_eq_single (d 0)]
  · simp only [↓reduceIte]
    have h1 : m - d 0 = d 1 := by have := hdeg d hd; omega
    rw [h1]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    ring
  · intro k _ hk
    simp [hk.symm]
  · intro h; exact absurd hd0 h

lemma val_aeval_tK (m : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ m) :
    funcFieldVal (Polynomial.aeval tK P) =
      toF0 (homog0 m P) / toF0 (MvPolynomial.X 0 ^ m) := by
  have hq0 : toF0 (MvPolynomial.X 0 ^ m) = qX0 ^ m := map_pow toF0 _ _
  rw [hq0, eq_div_iff (pow_ne_zero m qX0_ne_zero)]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP)]
  rw [map_sum]
  have hvalsum : ∀ s : Finset ℕ, ∀ g : ℕ → K0,
      funcFieldVal (∑ k ∈ s, g k) = ∑ k ∈ s, funcFieldVal (g k) :=
    fun s g => map_sum (funcFieldSub I0).val g s
  rw [hvalsum, Finset.sum_mul, homog0, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    funcFieldVal_mul, funcFieldVal_algebraMap, funcFieldVal_pow, tK_val]
  have htoF0 : toF0 (MvPolynomial.C (P.coeff k) * MvPolynomial.X 0 ^ (m - k) *
      MvPolynomial.X 1 ^ k) =
      algebraMap ℂ F0 (P.coeff k) * qX0 ^ (m - k) * qX1 ^ k := by
    rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; rfl
  rw [htoF0, div_pow]
  have hpow : qX0 ^ m = qX0 ^ (m - k) * qX0 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  rw [hpow]
  have hne : qX0 ^ k ≠ 0 := pow_ne_zero k qX0_ne_zero
  field_simp [hne]

lemma val_aeval_tK_inv (m : ℕ) (P : Polynomial ℂ) (hP : P.natDegree ≤ m) :
    funcFieldVal (Polynomial.aeval tK⁻¹ P) =
      toF0 (homog1 m P) / toF0 (MvPolynomial.X 1 ^ m) := by
  have hq1 : toF0 (MvPolynomial.X 1 ^ m) = qX1 ^ m := map_pow toF0 _ _
  rw [hq1, eq_div_iff (pow_ne_zero m qX1_ne_zero)]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP)]
  rw [map_sum]
  have hvalsum : ∀ s : Finset ℕ, ∀ g : ℕ → K0,
      funcFieldVal (∑ k ∈ s, g k) = ∑ k ∈ s, funcFieldVal (g k) :=
    fun s g => map_sum (funcFieldSub I0).val g s
  rw [hvalsum, Finset.sum_mul, homog1, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    funcFieldVal_mul, funcFieldVal_algebraMap, funcFieldVal_pow, tK_inv_val]
  have htoF0 : toF0 (MvPolynomial.C (P.coeff k) * MvPolynomial.X 1 ^ (m - k) *
      MvPolynomial.X 0 ^ k) =
      algebraMap ℂ F0 (P.coeff k) * qX1 ^ (m - k) * qX0 ^ k := by
    rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; rfl
  rw [htoF0, div_pow]
  have hpow : qX1 ^ m = qX1 ^ (m - k) * qX1 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  rw [hpow]
  have hne : qX1 ^ k ≠ 0 := pow_ne_zero k qX1_ne_zero
  field_simp [hne]

noncomputable def polyToK0 : Polynomial ℂ →ₐ[ℂ] K0 := Polynomial.aeval tK

lemma polyToK0_injective : Function.Injective polyToK0 := by
  intro P Q hPQ
  have hsub : polyToK0 (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
  suffices h : P - Q = 0 from sub_eq_zero.mp h
  set R := P - Q
  have hv := val_aeval_tK R.natDegree R le_rfl
  change funcFieldVal (polyToK0 R) = _ at hv
  rw [hsub, funcFieldVal_zero] at hv
  have hnum : toF0 (homog0 R.natDegree R) = 0 := by
    have hden : toF0 (MvPolynomial.X 0 ^ R.natDegree) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ qX0_ne_zero
    exact (div_eq_zero_iff.mp hv.symm).resolve_right hden
  have hh0 : homog0 R.natDegree R = 0 := (toF0_eq_zero_iff _).mp hnum
  have hR := dehom0_homog0 R.natDegree R le_rfl
  rw [hh0, map_zero] at hR
  exact hR.symm

noncomputable def ratToK0 : RatFunc ℂ →ₐ[ℂ] K0 :=
  IsFractionRing.liftAlgHom polyToK0_injective

lemma ratToK0_algebraMap (P : Polynomial ℂ) :
    ratToK0 (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) = polyToK0 P :=
  IsLocalization.lift_eq (S := RatFunc ℂ) (M := nonZeroDivisors (Polynomial ℂ)) _ P

lemma ratToK0_X : ratToK0 RatFunc.X = tK := by
  rw [← RatFunc.algebraMap_X, ratToK0_algebraMap]
  simp [polyToK0]

lemma ratToK0_surjective : Function.Surjective ratToK0 := by
  let emb : RatFunc ℂ →ₐ[ℂ] F0 := (funcFieldSub I0).val.comp ratToK0
  have hle : funcFieldSub I0 ≤ emb.fieldRange := by
    rw [funcFieldSub, IntermediateField.adjoin_le_iff]
    rintro q ⟨m, f, h, hf, hh, hhI, rfl⟩
    have hf' := homog0_dehom0 hf
    have hh' := homog0_dehom0 hh
    have hdh_ne : dehom0 h ≠ 0 := by
      intro hz
      apply hhI
      have : h = 0 := by rw [← hh'.1, hz, homog0]; simp
      rw [this]; exact Ideal.zero_mem _
    refine ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (dehom0 f) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (dehom0 h), ?_⟩
    change funcFieldVal (ratToK0 _) = _
    rw [map_div₀, ratToK0_algebraMap, ratToK0_algebraMap, funcFieldVal_div]
    simp only [polyToK0]
    rw [val_aeval_tK m _ hf'.2, val_aeval_tK m _ hh'.2, hf'.1, hh'.1]
    have hden : toF0 (MvPolynomial.X 0 ^ m) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero _ qX0_ne_zero
    exact div_div_div_cancel_right₀ hden (toF0 f) (toF0 h)
  intro x
  obtain ⟨r, hr⟩ := hle x.2
  exact ⟨r, Subtype.ext hr⟩

noncomputable def ratEquiv : RatFunc ℂ ≃ₐ[ℂ] K0 :=
  AlgEquiv.ofBijective ratToK0 ⟨ratToK0.injective, ratToK0_surjective⟩

/-- Laurent polynomials `ℂ[t, t⁻¹]` modeled as `AddMonoidAlgebra ℂ ℤ`. -/
abbrev LPoly : Type := AddMonoidAlgebra ℂ ℤ

noncomputable def zpowMonoidHom : Multiplicative ℤ →* K0 where
  toFun z := tK ^ (Multiplicative.toAdd z)
  map_one' := zpow_zero tK
  map_mul' a b := zpow_add₀ tK_ne_zero (Multiplicative.toAdd a) (Multiplicative.toAdd b)

noncomputable def laurentToK0 : LPoly →ₐ[ℂ] K0 :=
  AddMonoidAlgebra.lift ℂ K0 ℤ zpowMonoidHom

lemma laurentToK0_single (n : ℤ) (c : ℂ) :
    laurentToK0 (AddMonoidAlgebra.single n c) = algebraMap ℂ K0 c * tK ^ n := by
  rw [laurentToK0, AddMonoidAlgebra.lift_single]
  simp [zpowMonoidHom, Algebra.smul_def]

lemma lpoly_coeff_single (a n : ℤ) (b : ℂ) :
    (AddMonoidAlgebra.single a b : LPoly).coeff n = if a = n then b else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma lpoly_coeff_single_of_ne {a n : ℤ} (h : a ≠ n) {b : ℂ} :
    (AddMonoidAlgebra.single a b : LPoly).coeff n = 0 := by
  rw [lpoly_coeff_single, if_neg h]

lemma lpoly_coeff_zero : (0 : LPoly).coeff = 0 := rfl
lemma lpoly_coeff_add (x y : LPoly) : (x + y).coeff = x.coeff + y.coeff := rfl
lemma lpoly_coeff_neg (x : LPoly) : (-x).coeff = -x.coeff := rfl
lemma lpoly_coeff_sub (x y : LPoly) : (x - y).coeff = x.coeff - y.coeff := rfl

lemma lpoly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LPoly) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lpoly_coeff_add, ih]

lemma lpoly_coeff_single_mul (a n : ℤ) (b : ℂ) (g : LPoly) :
    (AddMonoidAlgebra.single a b * g : LPoly).coeff n = b * g.coeff (n - a) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · rw [Finsupp.sum]
    by_cases hmem : n - a ∈ g.coeff.support
    · rw [Finset.sum_eq_single (n - a)]
      · simp [add_sub_cancel]
      · intro m _ hm; rw [if_neg (by omega)]
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
      exact Finset.sum_eq_zero fun m hm =>
        if_neg (fun heq : a + m = n => hmem ((show m = n - a by omega) ▸ hm))
  · simp

lemma lpoly_eq_sum_single (g : LPoly) :
    g = ∑ n ∈ g.coeff.support, AddMonoidAlgebra.single n (g.coeff n) := by
  apply AddMonoidAlgebra.ext
  rw [lpoly_coeff_sum]
  ext m
  rw [Finsupp.finsetSum_apply]
  by_cases hm : m ∈ g.coeff.support
  · rw [Finset.sum_eq_single m]
    · rw [lpoly_coeff_single, if_pos rfl]
    · intro n _ hnm; exact lpoly_coeff_single_of_ne hnm
    · intro h; exact absurd hm h
  · rw [Finsupp.notMem_support_iff.mp hm]
    exact (Finset.sum_eq_zero fun n hn =>
      lpoly_coeff_single_of_ne (fun heq : n = m => hm (heq ▸ hn))).symm

lemma laurentToK0_eq_sum (g : LPoly) :
    laurentToK0 g = ∑ n ∈ g.coeff.support, algebraMap ℂ K0 (g.coeff n) * tK ^ n := by
  conv_lhs => rw [lpoly_eq_sum_single g]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => laurentToK0_single n (g.coeff n)

lemma laurentToK0_injective : Function.Injective laurentToK0 := by
  intro g₁ g₂ h
  suffices h0 : ∀ g : LPoly, laurentToK0 g = 0 → g = 0 by
    exact sub_eq_zero.mp (h0 (g₁ - g₂) (by rw [map_sub, h, sub_self]))
  intro g hg
  set N : ℕ := g.coeff.support.sup Int.natAbs
  let P : Polynomial ℂ :=
    ∑ n ∈ g.coeff.support, Polynomial.C (g.coeff n) * Polynomial.X ^ (n + (N : ℤ)).toNat
  have hP : polyToK0 P = tK ^ (N : ℤ) * laurentToK0 g := by
    rw [laurentToK0_eq_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : -(N : ℤ) ≤ n := by
      have habs : n.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hn
      omega
    have hnn : ((n + (N : ℤ)).toNat : ℤ) = n + (N : ℤ) := Int.toNat_of_nonneg (by omega)
    simp only [polyToK0, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [← zpow_natCast tK, hnn, zpow_add₀ tK_ne_zero]
    ring
  rw [hg, mul_zero] at hP
  have hP0 : P = 0 := polyToK0_injective (by rw [hP, map_zero])
  apply AddMonoidAlgebra.ext
  ext n
  rw [lpoly_coeff_zero, Finsupp.zero_apply]
  by_cases hn : n ∈ g.coeff.support
  · have hle : -(N : ℤ) ≤ n := by
      have habs : n.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hn
      omega
    have hcoeff : P.coeff (n + (N : ℤ)).toNat = g.coeff n := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m hm hmn
        have hlem : -(N : ℤ) ≤ m := by
          have habs : m.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hm
          omega
        have hne : (m + (N : ℤ)).toNat ≠ (n + (N : ℤ)).toNat := by omega
        simp [hne.symm]
      · intro h; exact absurd hn h
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  · exact Finsupp.notMem_support_iff.mp hn

/-- Embed a polynomial `P : Polynomial ℂ` into `LPoly` on nonnegative degrees. -/
noncomputable def polyToLPoly (P : Polynomial ℂ) : LPoly :=
  ∑ k ∈ Finset.range (P.natDegree + 1), AddMonoidAlgebra.single (k : ℤ) (P.coeff k)

lemma polyToLPoly_apply (P : Polynomial ℂ) (n : ℤ) :
    (polyToLPoly P).coeff n = if 0 ≤ n then P.coeff n.toNat else 0 := by
  unfold polyToLPoly
  rw [lpoly_coeff_sum, Finsupp.finsetSum_apply]
  by_cases hn : (0 : ℤ) ≤ n
  · simp only [hn, ↓reduceIte]
    by_cases hlt : n.toNat < P.natDegree + 1
    · rw [Finset.sum_eq_single n.toNat]
      · rw [lpoly_coeff_single, if_pos (Int.toNat_of_nonneg hn)]
      · intro k _ hk; exact lpoly_coeff_single_of_ne (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr hlt) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      exact lpoly_coeff_single_of_ne (by omega)
  · simp only [hn, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ => lpoly_coeff_single_of_ne (by omega)

lemma laurentToK0_polyToLPoly (P : Polynomial ℂ) :
    laurentToK0 (polyToLPoly P) = polyToK0 P := by
  unfold polyToLPoly
  rw [map_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_self _)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [laurentToK0_single, zpow_natCast]
  simp [polyToK0]

/-- Embed a polynomial `P(s)` into `LPoly` on nonpositive degrees (`s = t⁻¹`). -/
noncomputable def polyInvToLPoly (P : Polynomial ℂ) : LPoly :=
  ∑ k ∈ Finset.range (P.natDegree + 1), AddMonoidAlgebra.single (-(k : ℤ)) (P.coeff k)

lemma polyInvToLPoly_apply (P : Polynomial ℂ) (n : ℤ) :
    (polyInvToLPoly P).coeff n = if n ≤ 0 then P.coeff (-n).toNat else 0 := by
  unfold polyInvToLPoly
  rw [lpoly_coeff_sum, Finsupp.finsetSum_apply]
  by_cases hn : n ≤ 0
  · simp only [hn, ↓reduceIte]
    by_cases hlt : (-n).toNat < P.natDegree + 1
    · rw [Finset.sum_eq_single (-n).toNat]
      · rw [lpoly_coeff_single, if_pos (by omega)]
      · intro k _ hk; exact lpoly_coeff_single_of_ne (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr hlt) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      exact lpoly_coeff_single_of_ne (by omega)
  · simp only [hn, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ => lpoly_coeff_single_of_ne (by omega)

lemma laurentToK0_polyInvToLPoly (P : Polynomial ℂ) :
    laurentToK0 (polyInvToLPoly P) = Polynomial.aeval tK⁻¹ P := by
  unfold polyInvToLPoly
  rw [map_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_self _)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [laurentToK0_single, zpow_neg, zpow_natCast, ← inv_pow]
  simp

lemma mem_coordRing_X0 (x : K0) :
    x ∈ coordRing I0 (MvPolynomial.X 0) 1 ↔
      ∃ g : LPoly, (∀ n < 0, g.coeff n = 0) ∧ laurentToK0 g = x := by
  constructor
  · intro hx
    let S0 : Subalgebra ℂ K0 := polyToK0.range
    have hle : coordRing I0 (MvPolynomial.X 0) 1 ≤ S0 := by
      rw [coordRing, Algebra.adjoin_le_iff]
      rintro q ⟨m, f, hf, hq⟩
      rw [mul_one] at hf
      have hf' := homog0_dehom0 hf
      refine ⟨dehom0 f, Subtype.ext ?_⟩
      change funcFieldVal (Polynomial.aeval tK (dehom0 f)) = funcFieldVal q
      rw [hq, val_aeval_tK m _ hf'.2, hf'.1]
      rfl
    obtain ⟨P, rfl⟩ := hle hx
    exact ⟨polyToLPoly P, fun n hn => by rw [polyToLPoly_apply]; simp [not_le.mpr hn],
      laurentToK0_polyToLPoly P⟩
  · rintro ⟨g, hg, rfl⟩
    rw [laurentToK0_eq_sum]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    have hnn : (0 : ℤ) ≤ n := by
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hn (hg n (not_le.mp hlt))
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    have ht0 : tK ∈ coordRing I0 (MvPolynomial.X 0) 1 := by
      refine Algebra.subset_adjoin ⟨1, MvPolynomial.X 1, ?_, ?_⟩
      · simpa using MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)
      · simp [tK_val, qX0, qX1, toF0, mkQ0]
    rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
    exact Subalgebra.pow_mem _ ht0 _

lemma mem_coordRing_X1 (x : K0) :
    x ∈ coordRing I0 (MvPolynomial.X 1) 1 ↔
      ∃ g : LPoly, (∀ n > 0, g.coeff n = 0) ∧ laurentToK0 g = x := by
  constructor
  · intro hx
    let S1 : Subalgebra ℂ K0 := (Polynomial.aeval tK⁻¹ : Polynomial ℂ →ₐ[ℂ] K0).range
    have hle : coordRing I0 (MvPolynomial.X 1) 1 ≤ S1 := by
      rw [coordRing, Algebra.adjoin_le_iff]
      rintro q ⟨m, f, hf, hq⟩
      rw [mul_one] at hf
      have hf' := homog1_dehom1 hf
      refine ⟨dehom1 f, Subtype.ext ?_⟩
      change funcFieldVal (Polynomial.aeval tK⁻¹ (dehom1 f)) = funcFieldVal q
      rw [hq, val_aeval_tK_inv m _ hf'.2, hf'.1]
      rfl
    obtain ⟨P, rfl⟩ := hle hx
    exact ⟨polyInvToLPoly P, fun n hn => by rw [polyInvToLPoly_apply]; simp [not_le.mpr hn],
      laurentToK0_polyInvToLPoly P⟩
  · rintro ⟨g, hg, rfl⟩
    rw [laurentToK0_eq_sum]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    have hnp : n ≤ (0 : ℤ) := by
      by_contra hgt
      exact Finsupp.mem_support_iff.mp hn (hg n (not_le.mp hgt))
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    have ht1 : tK⁻¹ ∈ coordRing I0 (MvPolynomial.X 1) 1 := by
      refine Algebra.subset_adjoin ⟨1, MvPolynomial.X 0, ?_, ?_⟩
      · simpa using MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)
      · simp [tK_inv_val, qX0, qX1, toF0, mkQ0]
    have hpow : tK ^ n = (tK⁻¹) ^ (-n).toNat := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1; omega
    rw [hpow]
    exact Subalgebra.pow_mem _ ht1 _

lemma mem_coordRing_X0X1 (x : K0) :
    x ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 ↔
      ∃ g : LPoly, laurentToK0 g = x := by
  constructor
  · intro hx
    have hle : coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 ≤ laurentToK0.range := by
      rw [coordRing, Algebra.adjoin_le_iff]
      rintro q ⟨m, f, hf, hq⟩
      have hf' := homog0_dehom0 hf
      have hqeq : q = polyToK0 (dehom0 f) * tK⁻¹ ^ m := by
        rw [← funcFieldVal_eq_iff]
        rw [funcFieldVal_mul, funcFieldVal_pow, tK_inv_val]
        simp only [polyToK0]
        rw [val_aeval_tK (m * 2) _ hf'.2, hf'.1, hq]
        change toF0 f / toF0 ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ m) =
          toF0 f / toF0 (MvPolynomial.X 0 ^ (m * 2)) * (qX0 / qX1) ^ m
        rw [mul_pow, map_mul, map_pow, map_pow, map_pow]
        change toF0 f / (qX0 ^ m * qX1 ^ m) = toF0 f / qX0 ^ (m * 2) * (qX0 / qX1) ^ m
        rw [div_pow, mul_two, pow_add]
        field_simp [pow_ne_zero m qX0_ne_zero, pow_ne_zero m qX1_ne_zero]
      rw [hqeq]
      refine Subalgebra.mul_mem _ ⟨polyToLPoly (dehom0 f), laurentToK0_polyToLPoly _⟩ ?_
      exact ⟨AddMonoidAlgebra.single (-(m : ℤ)) (1 : ℂ), by
        change laurentToK0 (AddMonoidAlgebra.single (-(m : ℤ)) (1 : ℂ)) = _
        rw [laurentToK0_single, map_one, one_mul, zpow_neg, zpow_natCast, inv_pow]⟩
    exact hle hx
  · rintro ⟨g, rfl⟩
    have ht01 : tK ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 := by
      refine Algebra.subset_adjoin ⟨1, MvPolynomial.X 1 ^ 2, ?_, ?_⟩
      · simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 2
      · rw [tK_val]
        change qX1 / qX0 = toF0 (MvPolynomial.X 1 ^ 2) /
          toF0 ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ 1)
        rw [pow_one, map_pow, map_mul]
        change qX1 / qX0 = qX1 ^ 2 / (qX0 * qX1)
        field_simp [qX0_ne_zero, qX1_ne_zero]
    have ht01_inv : tK⁻¹ ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 := by
      refine Algebra.subset_adjoin ⟨1, MvPolynomial.X 0 ^ 2, ?_, ?_⟩
      · simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 2
      · rw [tK_inv_val]
        change qX0 / qX1 = toF0 (MvPolynomial.X 0 ^ 2) /
          toF0 ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ 1)
        rw [pow_one, map_pow, map_mul]
        change qX0 / qX1 = qX0 ^ 2 / (qX0 * qX1)
        field_simp [qX0_ne_zero, qX1_ne_zero]
    rw [laurentToK0_eq_sum]
    refine Subalgebra.sum_mem _ fun n _ => ?_
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    by_cases hn : (0 : ℤ) ≤ n
    · rw [← Int.toNat_of_nonneg hn, zpow_natCast]
      exact Subalgebra.pow_mem _ ht01 _
    · have hpow : tK ^ n = (tK⁻¹) ^ (-n).toNat := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
      rw [hpow]
      exact Subalgebra.pow_mem _ ht01_inv _

/-! ## Section 2: Derivations and rational forms on `K0 ≃ₐ[ℂ] ℂ(t)` -/

noncomputable def ddtRatFun (x : RatFunc ℂ) : RatFunc ℂ :=
  (algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num.derivative *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom -
    algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom.derivative) /
    (algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom) ^ 2

lemma algebraMap_ratFunc_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) P ≠ 0 := by
  intro h
  exact hP (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) (by rwa [map_zero]))

lemma ddtRatFun_div (p q : Polynomial ℂ) (hq : q ≠ 0) :
    ddtRatFun (algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) p.derivative *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q -
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q.derivative) /
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) q) ^ 2 := by
  set x := algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q
  have hqd : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := algebraMap_ratFunc_ne_zero hq
  have hxd : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom ≠ 0 :=
    algebraMap_ratFunc_ne_zero (RatFunc.denom_ne_zero x)
  have heqF : algebraMap (Polynomial ℂ) (RatFunc ℂ) (x.num * q) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p * x.denom) := by
    rw [map_mul, map_mul]
    have hnd : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) p /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q := RatFunc.num_div_denom x
    exact (div_eq_div_iff hxd hqd).mp hnd
  have heq : x.num * q = p * x.denom :=
    IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) heqF
  have hder : x.num.derivative * q + x.num * q.derivative =
      p.derivative * x.denom + p * x.denom.derivative := by
    have := congrArg Polynomial.derivative heq
    simpa [Polynomial.derivative_mul] using this
  have hderF := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hder
  simp only [map_add, map_mul] at hderF
  simp only [map_mul] at heqF
  unfold ddtRatFun
  rw [div_eq_div_iff (pow_ne_zero 2 hxd) (pow_ne_zero 2 hqd)]
  linear_combination
    algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom *
        algebraMap (Polynomial ℂ) (RatFunc ℂ) q * hderF -
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q.derivative +
        algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom.derivative *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) q) * heqF

lemma ddtRatFun_add (x y : RatFunc ℂ) :
    ddtRatFun (x + y) = ddtRatFun x + ddtRatFun y := by
  obtain ⟨px, qx, hqx, rfl⟩ : ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q :=
    ⟨x.num, x.denom, RatFunc.denom_ne_zero x, (RatFunc.num_div_denom x).symm⟩
  obtain ⟨py, qy, hqy, rfl⟩ : ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      y = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q :=
    ⟨y.num, y.denom, RatFunc.denom_ne_zero y, (RatFunc.num_div_denom y).symm⟩
  have hqxF := algebraMap_ratFunc_ne_zero hqx
  have hqyF := algebraMap_ratFunc_ne_zero hqy
  have hsum : algebraMap (Polynomial ℂ) (RatFunc ℂ) px /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qx +
      algebraMap (Polynomial ℂ) (RatFunc ℂ) py /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qy =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (px * qy + py * qx) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (qx * qy) := by
    simp only [map_add, map_mul]; field_simp [hqxF, hqyF]
  rw [hsum, ddtRatFun_div _ _ (mul_ne_zero hqx hqy), ddtRatFun_div _ _ hqx, ddtRatFun_div _ _ hqy]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hqxF, hqyF]
  ring

lemma ddtRatFun_smul (c : ℂ) (x : RatFunc ℂ) :
    ddtRatFun (c • x) = c • ddtRatFun x := by
  obtain ⟨px, qx, hqx, rfl⟩ : ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q :=
    ⟨x.num, x.denom, RatFunc.denom_ne_zero x, (RatFunc.num_div_denom x).symm⟩
  have hsm : c • (algebraMap (Polynomial ℂ) (RatFunc ℂ) px /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qx) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c * px) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qx := by
    rw [Algebra.smul_def, map_mul, mul_div_assoc]; rfl
  rw [hsm, ddtRatFun_div _ _ hqx, ddtRatFun_div _ _ hqx]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    map_mul, Algebra.smul_def]
  have hc : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) =
      algebraMap ℂ (RatFunc ℂ) c := rfl
  rw [hc]
  ring

lemma ddtRatFun_one : ddtRatFun 1 = 0 := by
  have h1 : (1 : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by simp
  rw [h1, ddtRatFun_div 1 1 one_ne_zero]
  simp

lemma ddtRatFun_mul (x y : RatFunc ℂ) :
    ddtRatFun (x * y) = x • ddtRatFun y + y • ddtRatFun x := by
  obtain ⟨px, qx, hqx, rfl⟩ : ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      x = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q :=
    ⟨x.num, x.denom, RatFunc.denom_ne_zero x, (RatFunc.num_div_denom x).symm⟩
  obtain ⟨py, qy, hqy, rfl⟩ : ∃ p q : Polynomial ℂ, q ≠ 0 ∧
      y = algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) q :=
    ⟨y.num, y.denom, RatFunc.denom_ne_zero y, (RatFunc.num_div_denom y).symm⟩
  have hqxF := algebraMap_ratFunc_ne_zero hqx
  have hqyF := algebraMap_ratFunc_ne_zero hqy
  have hprod : (algebraMap (Polynomial ℂ) (RatFunc ℂ) px /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qx) *
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) py /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) qy) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (px * py) /
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (qx * qy) := by
    simp only [map_mul]; ring
  rw [hprod, ddtRatFun_div _ _ (mul_ne_zero hqx hqy),
    ddtRatFun_div _ _ hqx, ddtRatFun_div _ _ hqy]
  simp only [Polynomial.derivative_mul, map_add, map_mul, smul_eq_mul]
  field_simp [hqxF, hqyF]
  ring

noncomputable def ddtRat : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ) where
  toFun := ddtRatFun
  map_add' := ddtRatFun_add
  map_smul' := ddtRatFun_smul
  map_one_eq_zero' := ddtRatFun_one
  leibniz' := ddtRatFun_mul

lemma ddtRat_algebraMap (P : Polynomial ℂ) :
    ddtRat (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P.derivative := by
  change ddtRatFun (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) = _
  have h : algebraMap (Polynomial ℂ) (RatFunc ℂ) P =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    simp
  rw [h, ddtRatFun_div P 1 one_ne_zero]
  simp

noncomputable def ddt : Derivation ℂ K0 K0 where
  toFun x := ratEquiv (ddtRat (ratEquiv.symm x))
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

lemma ddt_polyToK0 (P : Polynomial ℂ) :
    ddt (polyToK0 P) = polyToK0 P.derivative := by
  have h : ratEquiv.symm (polyToK0 P) = algebraMap (Polynomial ℂ) (RatFunc ℂ) P := by
    apply ratEquiv.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (ratToK0_algebraMap P).symm
  change ratEquiv (ddtRat (ratEquiv.symm (polyToK0 P))) = _
  rw [h, ddtRat_algebraMap]
  exact ratToK0_algebraMap P.derivative

lemma ddt_tK : ddt tK = 1 := by
  have h := ddt_polyToK0 Polynomial.X
  simpa [polyToK0] using h

lemma der_pow_succ (V : Derivation ℂ K0 K0) (x : K0) (k : ℕ) :
    V (x ^ (k + 1)) = ((k + 1 : ℕ) : K0) * x ^ k * V x := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, V.leibniz, ih, smul_eq_mul, smul_eq_mul, pow_succ]
    push_cast; ring

lemma der_zpow (V : Derivation ℂ K0 K0) (x : K0) (hx : x ≠ 0) (n : ℤ) :
    V (x ^ n) = (n : K0) * x ^ (n - 1) * V x := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp
    | succ m =>
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, hsub]
      exact der_pow_succ V x m
  | negSucc k =>
    have hmul : x ^ (Int.negSucc k) * x ^ (k + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hx]
      have : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by omega
      rw [this, zpow_zero]
    have hder := congrArg V hmul
    rw [V.leibniz, V.map_one_eq_zero, smul_eq_mul, smul_eq_mul, der_pow_succ] at hder
    have hne : x ^ (k + 1) ≠ 0 := pow_ne_zero _ hx
    have h2 : x ^ (Int.negSucc k - 1) * x ^ (k + 1) = x ^ Int.negSucc k * x ^ k := by
      rw [← zpow_natCast x (k + 1), ← zpow_natCast x k, ← zpow_add₀ hx, ← zpow_add₀ hx]
      congr 1; omega
    have hcast : ((Int.negSucc k : ℤ) : K0) = -((k + 1 : ℕ) : K0) := by
      rw [Int.cast_negSucc]
    apply mul_right_cancel₀ hne
    calc V (x ^ Int.negSucc k) * x ^ (k + 1)
        = -(x ^ Int.negSucc k * (((k + 1 : ℕ) : K0) * x ^ k * V x)) := by linear_combination hder
      _ = -((k + 1 : ℕ) : K0) * (x ^ Int.negSucc k * x ^ k) * V x := by ring
      _ = -((k + 1 : ℕ) : K0) * (x ^ (Int.negSucc k - 1) * x ^ (k + 1)) * V x := by rw [← h2]
      _ = ((Int.negSucc k : ℤ) : K0) * x ^ (Int.negSucc k - 1) * V x * x ^ (k + 1) := by
          rw [hcast]; ring

/-- Euler derivation `g ↦ t g'(t)` on Laurent polynomials (`coeff n = n * g.coeff n`). -/
noncomputable def eulerDeriv (g : LPoly) : LPoly :=
  ∑ n ∈ g.coeff.support, AddMonoidAlgebra.single n ((n : ℂ) * g.coeff n)

lemma eulerDeriv_apply (g : LPoly) (n : ℤ) : (eulerDeriv g).coeff n = (n : ℂ) * g.coeff n := by
  unfold eulerDeriv
  rw [lpoly_coeff_sum, Finsupp.finsetSum_apply]
  by_cases hn : n ∈ g.coeff.support
  · rw [Finset.sum_eq_single n]
    · rw [lpoly_coeff_single, if_pos rfl]
    · intro m _ hmn; exact lpoly_coeff_single_of_ne hmn
    · intro h; exact absurd hn h
  · rw [Finsupp.notMem_support_iff.mp hn, mul_zero]
    exact Finset.sum_eq_zero fun m hm =>
      lpoly_coeff_single_of_ne (fun heq : m = n => hn (heq ▸ hm))

lemma tK_mul_ddt_laurent (g : LPoly) :
    tK * ddt (laurentToK0 g) = laurentToK0 (eulerDeriv g) := by
  rw [laurentToK0_eq_sum, map_sum, Finset.mul_sum, eulerDeriv, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [laurentToK0_single, ← Algebra.smul_def, ddt.map_smul, der_zpow ddt tK tK_ne_zero n,
    ddt_tK, mul_one, Algebra.smul_def, map_mul, map_intCast]
  have hpow : tK * tK ^ (n - 1) = tK ^ n := by
    nth_rw 1 [← zpow_one tK]
    rw [← zpow_add₀ tK_ne_zero]
    congr 1; omega
  calc tK * (algebraMap ℂ K0 (g.coeff n) * ((n : K0) * tK ^ (n - 1)))
      = algebraMap ℂ K0 (g.coeff n) * (n : K0) * (tK * tK ^ (n - 1)) := by ring
    _ = (n : K0) * algebraMap ℂ K0 (g.coeff n) * tK ^ n := by rw [hpow]; ring

lemma der_eq_smul_ddt (V : Derivation ℂ K0 K0) : V = V tK • ddt := by
  have hpoly : ∀ P : Polynomial ℂ, V (polyToK0 P) = V tK * ddt (polyToK0 P) := by
    intro P
    rw [ddt_polyToK0]
    induction P using Polynomial.induction_on with
    | C c =>
      have hc : polyToK0 (Polynomial.C c) = algebraMap ℂ K0 c := Polynomial.aeval_C _ _
      rw [hc, V.map_algebraMap, Polynomial.derivative_C, map_zero, mul_zero]
    | add p q hp hq =>
      simp only [map_add, hp, hq, mul_add]
    | monomial n c ih =>
      have hm : Polynomial.C c * Polynomial.X ^ (n + 1) =
          (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by ring
      rw [hm, map_mul, V.leibniz, ih]
      conv_rhs => rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add, map_mul]
      simp only [polyToK0, Polynomial.aeval_X, smul_eq_mul]
      ring
  ext x
  obtain ⟨r, rfl⟩ := ratToK0_surjective x
  have hr := RatFunc.num_div_denom r
  have hrd := RatFunc.denom_ne_zero r
  set P := r.num
  set Q := r.denom
  have hQne : polyToK0 Q ≠ 0 := by
    intro h; exact hrd (polyToK0_injective (by rw [h, map_zero]))
  have hrx : ratToK0 r = polyToK0 P / polyToK0 Q := by
    rw [← hr, map_div₀, ratToK0_algebraMap, ratToK0_algebraMap]
  rw [hrx]
  have hmul : (polyToK0 P / polyToK0 Q) * polyToK0 Q = polyToK0 P := div_mul_cancel₀ _ hQne
  have hV := congrArg V hmul
  have hD := congrArg ddt hmul
  rw [V.leibniz, hpoly P, hpoly Q, smul_eq_mul, smul_eq_mul] at hV
  rw [ddt.leibniz, smul_eq_mul, smul_eq_mul] at hD
  change V (polyToK0 P / polyToK0 Q) = V tK * ddt (polyToK0 P / polyToK0 Q)
  apply mul_right_cancel₀ hQne
  linear_combination hV - V tK * hD

lemma finrank_der_K0 : Module.finrank K0 (Derivation ℂ K0 K0) = 1 := by
  let e : Derivation ℂ K0 K0 ≃ₗ[K0] K0 :=
    { toFun := fun V => V tK
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => a • ddt
      left_inv := fun V => by
        change V tK • ddt = V
        exact (der_eq_smul_ddt V).symm
      right_inv := fun a => by
        change (a • ddt) tK = a
        simp [ddt_tK] }
  rw [e.finrank_eq, Module.finrank_self]

lemma lieBracket_apply {K : Type*} [Field K] [Algebra ℂ K]
    (V W : Derivation ℂ K K) (f : K) :
    lieBracket V W f = V (W f) - W (V f) := by
  have hex : ∃ D : Derivation ℂ K K, ⇑D = lieBracketFun V W := by
    refine ⟨{
      toFun := lieBracketFun V W
      map_add' := fun x y => by simp [lieBracketFun]; ring
      map_smul' := fun c x => by simp [lieBracketFun, smul_sub]
      map_one_eq_zero' := by simp [lieBracketFun]
      leibniz' := fun x y => by
        change lieBracketFun V W (x * y) = x • lieBracketFun V W y + y • lieBracketFun V W x
        simp only [lieBracketFun, Derivation.leibniz, smul_eq_mul, map_add]
        ring }, rfl⟩
  unfold lieBracket
  rw [dif_pos hex]
  exact congrFun (Classical.choose_spec hex) f

lemma lieBracket_smul_ddt (a b : K0) :
    lieBracket (a • ddt) (b • ddt) = (a * ddt b - b * ddt a) • ddt := by
  ext f
  rw [lieBracket_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, ddt.leibniz]
  ring

/-- The basis 1-form `dt` on `K0`: `dt(V) = V(t)`. -/
noncomputable def dtForm : RationalForm K0 1 :=
  { toFun := fun V => V 0 tK
    map_update_add' := fun _ i x y => by fin_cases i; simp
    map_update_smul' := fun _ i c x => by fin_cases i; simp
    map_eq_zero_of_eq' := fun _ i j _ hij => by fin_cases i; fin_cases j; exact absurd rfl hij }

lemma dtForm_apply (V : Fin 1 → Derivation ℂ K0 K0) : dtForm V = V 0 tK := rfl

lemma constForm_sub (a b : K0) : constForm a - constForm b = constForm (a - b) := by
  ext V; rfl

lemma dtForm_sub_smul (a b : K0) : a • dtForm - b • dtForm = (a - b) • dtForm :=
  (sub_smul a b dtForm).symm

lemma rationalForm_zero_eq (ω : RationalForm K0 0) : ω = constForm (ω Fin.elim0) := by
  ext V
  have hV : V = Fin.elim0 := funext fun i => i.elim0
  rw [hV]
  rfl

lemma rationalForm_one_eq (ω : RationalForm K0 1) : ω = (ω ![ddt]) • dtForm := by
  ext V
  have hV : V = fun _ => V 0 tK • ddt := by
    funext i; fin_cases i; exact der_eq_smul_ddt (V 0)
  rw [hV]
  have h1 : ω (fun _ => V 0 tK • ddt) = V 0 tK * ω ![ddt] := by
    have hu : (fun _ : Fin 1 => V 0 tK • ddt) = Function.update ![ddt] 0 (V 0 tK • ddt) := by
      funext i; fin_cases i; simp
    have hu' : Function.update ![ddt] 0 ddt = ![ddt] := by funext i; fin_cases i; simp
    rw [hu, ω.map_update_smul, hu', smul_eq_mul]
  rw [h1]
  change V 0 tK * ω ![ddt] = ω ![ddt] * ((V 0 tK • ddt) tK)
  simp [ddt_tK, mul_comm]

lemma rationalForm_eq_zero_of_two_le {p : ℕ} (hp : 2 ≤ p) (ω : RationalForm K0 p) : ω = 0 := by
  ext V
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  have hV0 : V i0 = (V i0 tK) • ddt := der_eq_smul_ddt (V i0)
  have hV1 : V i1 = (V i1 tK) • ddt := der_eq_smul_ddt (V i1)
  have hu0 : V = Function.update V i0 ((V i0 tK) • ddt) := by
    funext k; by_cases hk : k = i0
    · subst hk; rw [Function.update_self]; exact hV0
    · rw [Function.update_of_ne hk]
  let W := Function.update V i0 ddt
  have hW1 : W i1 = (V i1 tK) • ddt := by
    dsimp only [W]; rw [Function.update_of_ne hne.symm]; exact hV1
  have hu1 : W = Function.update W i1 ((V i1 tK) • ddt) := by
    funext k; by_cases hk : k = i1
    · subst hk; rw [Function.update_self]; exact hW1
    · rw [Function.update_of_ne hk]
  have hstep1 : ω V = (V i0 tK) * ω W := by
    conv_lhs => rw [hu0]
    rw [ω.map_update_smul, smul_eq_mul]
  have hstep2 : ω W = (V i1 tK) * ω (Function.update W i1 ddt) := by
    conv_lhs => rw [hu1]
    rw [ω.map_update_smul, smul_eq_mul]
  rw [hstep1, hstep2]
  have hsame : Function.update W i1 ddt i0 = Function.update W i1 ddt i1 := by
    rw [Function.update_of_ne hne, Function.update_self]
    dsimp only [W]; rw [Function.update_self]
  rw [ω.map_eq_zero_of_eq _ hsame hne, mul_zero, mul_zero]
  rfl

lemma extDerivLM_zero_apply (ω : RationalForm K0 0) :
    extDerivLM 0 ω = (ddt (ω Fin.elim0)) • dtForm := by
  have hex : ∃ L : RationalForm K0 0 →ₗ[ℂ] RationalForm K0 1,
      ∀ η V, L η V = extDerivFun η V := by
    refine ⟨{
      toFun := fun η => (ddt (η Fin.elim0)) • dtForm
      map_add' := fun η₁ η₂ => by
        ext V; simp [dtForm_apply, add_mul]
      map_smul' := fun c η => by
        ext V
        change ddt (c • η Fin.elim0) * V 0 tK = c • (ddt (η Fin.elim0) * V 0 tK)
        rw [ddt.map_smul, Algebra.smul_def, Algebra.smul_def]; ring }, fun η V => ?_⟩
    change ddt (η Fin.elim0) * V 0 tK = V 0 (η Fin.elim0)
    conv_rhs => rw [der_eq_smul_ddt (V 0)]
    simp [mul_comm]
  unfold extDerivLM
  rw [dif_pos hex]
  ext V
  rw [Classical.choose_spec hex ω V]
  change V 0 (ω Fin.elim0) = ddt (ω Fin.elim0) * V 0 tK
  conv_lhs => rw [der_eq_smul_ddt (V 0)]
  simp [mul_comm]

lemma extDerivLM_zero_constForm (f : K0) :
    extDerivLM 0 (constForm f) = (ddt f) • dtForm := by
  rw [extDerivLM_zero_apply]
  rfl

lemma extDerivLM_succ_eq_zero (p : ℕ) (ω : RationalForm K0 (p + 1)) :
    extDerivLM (p + 1) ω = 0 := by
  have hfun : ∀ (η : RationalForm K0 (p + 1)) (V : Fin (p + 2) → Derivation ℂ K0 K0),
      extDerivFun η V = 0 := by
    intro η V
    cases p with
    | zero =>
      rw [rationalForm_one_eq η]
      set c := η ![ddt]
      have h0 : V 0 = V 0 tK • ddt := der_eq_smul_ddt (V 0)
      have h1 : V 1 = V 1 tK • ddt := der_eq_smul_ddt (V 1)
      set a := V 0 tK
      set b := V 1 tK
      dsimp only [OMA.S_mo_131433.extDerivFun]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Fin.val_zero, Fin.val_one, le_refl, ↓reduceIte,
        zero_add, pow_zero, pow_one, one_mul, neg_one_mul]
      have hV01 : (fun k : Fin 1 => V (Fin.succAbove 0 k)) = ![V 1] := by
        funext k; fin_cases k; rfl
      have hV10 : (fun k : Fin 1 => V (Fin.succAbove 1 k)) = ![V 0] := by
        funext k; fin_cases k; rfl
      have hcons : Fin.cons (lieBracket (V 0) (V (Fin.succAbove 0 0)))
          (fun k : Fin 0 => V (Fin.succAbove 0 (Fin.succAbove 0 k))) =
          ![lieBracket (V 0) (V 1)] := by
        funext k; fin_cases k; rfl
      rw [hV01, hV10, hcons]
      change V 0 (c * V 1 tK) + -(V 1 (c * V 0 tK)) +
        (-(c * lieBracket (V 0) (V 1) tK) + 0) = 0
      rw [h0, h1, lieBracket_smul_ddt]
      simp only [Derivation.smul_apply, smul_eq_mul, ddt_tK, mul_one, ddt.leibniz]
      ring
    | succ q =>
      have hη : η = 0 := rationalForm_eq_zero_of_two_le (by omega) η
      rw [hη]
      dsimp only [OMA.S_mo_131433.extDerivFun]
      simp
  have hex : ∃ L : RationalForm K0 (p + 1) →ₗ[ℂ] RationalForm K0 (p + 2),
      ∀ η V, L η V = extDerivFun η V :=
    ⟨0, fun η V => by simp [hfun]⟩
  unfold extDerivLM
  rw [dif_pos hex]
  ext V
  rw [Classical.choose_spec hex ω V, hfun]
  rfl

lemma wedgeList_zero (f : Fin 0 → K0) : wedgeList f = constForm 1 := rfl

lemma wedgeList_one (f : Fin 1 → K0) :
    wedgeList f = (ddt (f 0)) • dtForm := by
  unfold wedgeList wedge
  ext V
  rw [extDerivLM_zero_constForm]
  change ((LinearMap.mul' K0 K0).compAlternatingMap
    ((constForm (1 : K0)).domCoprod (ddt (f 0) • dtForm))) (V ∘ finSumFinEquiv) =
    ddt (f 0) * V 0 tK
  rw [LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply]
  have hperm_sub : ∀ σ τ : Equiv.Perm (Fin 0 ⊕ Fin 1), σ = τ := by
    intro σ τ
    ext x
    rcases x with a | b
    · exact a.elim0
    · fin_cases b
      cases h1 : σ (Sum.inr 0) with
      | inl a => exact a.elim0
      | inr b1 =>
        fin_cases b1
        cases h2 : τ (Sum.inr 0) with
        | inl a => exact a.elim0
        | inr b2 => fin_cases b2; exact h1.trans h2.symm
  let q1 : Equiv.Perm.ModSumCongr (Fin 0) (Fin 1) := Quotient.mk'' (1 : Equiv.Perm (Fin 0 ⊕ Fin 1))
  have huniv : (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin 0) (Fin 1))) = {q1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn' x fun σ => ?_
    exact congrArg Quotient.mk'' (hperm_sub σ 1)
  rw [huniv, Finset.sum_singleton]
  change LinearMap.mul' K0 K0
    (AlternatingMap.domCoprod.summand (constForm (1 : K0)) (ddt (f 0) • dtForm) q1
      (V ∘ finSumFinEquiv)) = ddt (f 0) * V 0 tK
  simp only [q1, AlternatingMap.domCoprod.summand_mk'', Equiv.Perm.sign_one, one_smul,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, Equiv.Perm.coe_one,
    LinearMap.mul'_apply]
  change (1 : K0) * (ddt (f 0) * V 0 tK) = ddt (f 0) * V 0 tK
  rw [one_mul]

/-! ## Section 3: Regular and logarithmic forms on `(ℙ¹_ℂ, {0, ∞})` -/

lemma regularForms_zero_iff (g : HomogPoly 1) (e : ℕ) (ω : RationalForm K0 0) :
    ω ∈ regularForms I0 g e 0 ↔ ω Fin.elim0 ∈ coordRing I0 g e := by
  constructor
  · intro hω
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
    · rintro _ ⟨a, f, ha, _, rfl⟩
      rw [wedgeList_zero]
      change a * (1 : K0) ∈ coordRing I0 g e
      rwa [mul_one]
    · exact Subalgebra.zero_mem _
    · intro x y _ _ hx hy; exact Subalgebra.add_mem _ hx hy
    · intro c x _ hx
      change c • x Fin.elim0 ∈ coordRing I0 g e
      rw [Algebra.smul_def]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx
  · intro h
    rw [rationalForm_zero_eq ω]
    have hEq : constForm (ω Fin.elim0) = (ω Fin.elim0) • wedgeList (Fin.elim0 : Fin 0 → K0) := by
      ext V; simp [wedgeList_zero, constForm]
    rw [hEq]
    exact Submodule.subset_span ⟨ω Fin.elim0, Fin.elim0, h, fun i => i.elim0, rfl⟩

lemma regularForms_one_X0_iff (ω : RationalForm K0 1) :
    ω ∈ regularForms I0 (MvPolynomial.X 0) 1 1 ↔
      ∃ g : LPoly, (∀ n ≤ 0, g.coeff n = 0) ∧ laurentToK0 g = tK * ω ![ddt] := by
  have hiff : ω ∈ regularForms I0 (MvPolynomial.X 0) 1 1 ↔
      ω ![ddt] ∈ coordRing I0 (MvPolynomial.X 0) 1 := by
    constructor
    · intro hω
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
      · rintro _ ⟨a, f, ha, hf, rfl⟩
        rw [wedgeList_one]
        change a * (ddt (f 0) * ddt tK) ∈ coordRing I0 (MvPolynomial.X 0) 1
        rw [ddt_tK, mul_one]
        refine Subalgebra.mul_mem _ ha ?_
        obtain ⟨g, hg, hgf⟩ := (mem_coordRing_X0 (f 0)).mp (hf 0)
        rw [mem_coordRing_X0]
        let g' : LPoly := AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * eulerDeriv g
        refine ⟨g', fun n hn => ?_, ?_⟩
        · rw [lpoly_coeff_single_mul, one_mul, eulerDeriv_apply]
          have hsub : n - -1 = n + 1 := by omega
          rw [hsub]
          by_cases h0 : n + 1 = 0
          · simp [h0]
          · rw [hg (n + 1) (by omega), mul_zero]
        · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one,
            ← tK_mul_ddt_laurent, hgf, inv_mul_cancel_left₀ tK_ne_zero]
      · exact Subalgebra.zero_mem _
      · intro x y _ _ hx hy; exact Subalgebra.add_mem _ hx hy
      · intro c x _ hx
        change c • x ![ddt] ∈ coordRing I0 (MvPolynomial.X 0) 1
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx
    · intro h
      rw [rationalForm_one_eq ω]
      have ht0 : tK ∈ coordRing I0 (MvPolynomial.X 0) 1 :=
        (mem_coordRing_X0 tK).mpr ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ),
          fun n hn => lpoly_coeff_single_of_ne (by omega),
          by rw [laurentToK0_single, map_one, one_mul, zpow_one]⟩
      have hEq : (ω ![ddt]) • dtForm = (ω ![ddt]) • wedgeList ![tK] := by
        rw [wedgeList_one, Matrix.cons_val_zero, ddt_tK, one_smul]
      rw [hEq]
      exact Submodule.subset_span ⟨ω ![ddt], ![tK], h, fun i => by fin_cases i; exact ht0, rfl⟩
  rw [hiff, mem_coordRing_X0]
  constructor
  · rintro ⟨g, hg, hgx⟩
    refine ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g, fun n hn => ?_, ?_⟩
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg (n - 1) (by omega)
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, hgx]
  · rintro ⟨g, hg, hgx⟩
    refine ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g, fun n hn => ?_, ?_⟩
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg (n - -1) (by omega)
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, hgx,
        inv_mul_cancel_left₀ tK_ne_zero]

lemma regularForms_one_X1_iff (ω : RationalForm K0 1) :
    ω ∈ regularForms I0 (MvPolynomial.X 1) 1 1 ↔
      ∃ g : LPoly, (∀ n ≥ 0, g.coeff n = 0) ∧ laurentToK0 g = tK * ω ![ddt] := by
  have hdtinv : extDerivLM 0 (constForm tK⁻¹) = (-tK⁻¹ ^ 2) • dtForm := by
    rw [extDerivLM_zero_constForm]
    have hd : ddt tK⁻¹ = -tK⁻¹ ^ 2 := by
      have := der_zpow ddt tK tK_ne_zero (-1)
      rw [zpow_neg_one, ddt_tK, mul_one] at this
      rw [this]
      have h2 : tK ^ (-1 - 1 : ℤ) = tK⁻¹ ^ 2 := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
      rw [h2]; push_cast; ring
    rw [hd]
  have hiff : ω ∈ regularForms I0 (MvPolynomial.X 1) 1 1 ↔
      (-tK ^ 2) * ω ![ddt] ∈ coordRing I0 (MvPolynomial.X 1) 1 := by
    constructor
    · intro hω
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
      · rintro _ ⟨a, f, ha, hf, rfl⟩
        rw [wedgeList_one]
        change (-tK ^ 2) * (a * (ddt (f 0) * ddt tK)) ∈ coordRing I0 (MvPolynomial.X 1) 1
        rw [ddt_tK, mul_one]
        have hEq : (-tK ^ 2) * (a * ddt (f 0)) = a * ((-tK ^ 2) * ddt (f 0)) := by ring
        rw [hEq]
        refine Subalgebra.mul_mem _ ha ?_
        obtain ⟨g, hg, hgf⟩ := (mem_coordRing_X1 (f 0)).mp (hf 0)
        rw [mem_coordRing_X1]
        let g' : LPoly := AddMonoidAlgebra.single (1 : ℤ) (-1 : ℂ) * eulerDeriv g
        refine ⟨g', fun n hn => ?_, ?_⟩
        · rw [lpoly_coeff_single_mul, eulerDeriv_apply]
          by_cases h0 : n - 1 = 0
          · simp [h0]
          · rw [hg (n - 1) (by omega), mul_zero, mul_zero]
        · rw [map_mul, laurentToK0_single, map_neg, map_one, zpow_one,
            ← tK_mul_ddt_laurent, hgf]
          ring
      · change (-tK ^ 2) * 0 ∈ _
        rw [mul_zero]; exact Subalgebra.zero_mem _
      · intro x y _ _ hx hy
        change (-tK ^ 2) * (x ![ddt] + y ![ddt]) ∈ _
        rw [mul_add]; exact Subalgebra.add_mem _ hx hy
      · intro c x _ hx
        change (-tK ^ 2) * (c • x ![ddt]) ∈ _
        rw [Algebra.smul_def, ← mul_assoc, mul_comm (-tK ^ 2), mul_assoc]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx
    · intro h
      rw [rationalForm_one_eq ω]
      have ht1 : tK⁻¹ ∈ coordRing I0 (MvPolynomial.X 1) 1 :=
        (mem_coordRing_X1 tK⁻¹).mpr ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ),
          fun n hn => lpoly_coeff_single_of_ne (by omega),
          by rw [laurentToK0_single, map_one, one_mul, zpow_neg_one]⟩
      have hEq : (ω ![ddt]) • dtForm = ((-tK ^ 2) * ω ![ddt]) • wedgeList ![tK⁻¹] := by
        rw [wedgeList_one, Matrix.cons_val_zero]
        have hd : ddt tK⁻¹ = -tK⁻¹ ^ 2 := by
          have := der_zpow ddt tK tK_ne_zero (-1)
          rw [zpow_neg_one, ddt_tK, mul_one] at this
          rw [this]
          have h2 : tK ^ (-1 - 1 : ℤ) = tK⁻¹ ^ 2 := by
            rw [inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
          rw [h2]; push_cast; ring
        rw [hd, smul_smul]
        congr 1
        field_simp [tK_ne_zero]
      rw [hEq]
      exact Submodule.subset_span ⟨(-tK ^ 2) * ω ![ddt], ![tK⁻¹], h,
        fun i => by fin_cases i; exact ht1, rfl⟩
  rw [hiff, mem_coordRing_X1]
  constructor
  · rintro ⟨g, hg, hgx⟩
    refine ⟨AddMonoidAlgebra.single (-1 : ℤ) (-1 : ℂ) * g, fun n hn => ?_, ?_⟩
    · rw [lpoly_coeff_single_mul]
      rw [hg (n - -1) (by omega), mul_zero]
    · rw [map_mul, laurentToK0_single, map_neg, map_one, zpow_neg_one, hgx]
      field_simp [tK_ne_zero]
  · rintro ⟨g, hg, hgx⟩
    refine ⟨AddMonoidAlgebra.single (1 : ℤ) (-1 : ℂ) * g, fun n hn => ?_, ?_⟩
    · rw [lpoly_coeff_single_mul]
      rw [hg (n - 1) (by omega), mul_zero]
    · rw [map_mul, laurentToK0_single, map_neg, map_one, zpow_one, hgx]
      ring

lemma regularForms_one_X0X1_iff (ω : RationalForm K0 1) :
    ω ∈ regularForms I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 1 ↔
      ∃ g : LPoly, laurentToK0 g = tK * ω ![ddt] := by
  have hiff : ω ∈ regularForms I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 1 ↔
      ω ![ddt] ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 := by
    constructor
    · intro hω
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
      · rintro _ ⟨a, f, ha, hf, rfl⟩
        rw [wedgeList_one]
        change a * (ddt (f 0) * ddt tK) ∈ _
        rw [ddt_tK, mul_one]
        refine Subalgebra.mul_mem _ ha ?_
        obtain ⟨g, hgf⟩ := (mem_coordRing_X0X1 (f 0)).mp (hf 0)
        rw [mem_coordRing_X0X1]
        refine ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * eulerDeriv g, ?_⟩
        rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one,
          ← tK_mul_ddt_laurent, hgf, inv_mul_cancel_left₀ tK_ne_zero]
      · exact Subalgebra.zero_mem _
      · intro x y _ _ hx hy; exact Subalgebra.add_mem _ hx hy
      · intro c x _ hx
        change c • x ![ddt] ∈ _
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx
    · intro h
      rw [rationalForm_one_eq ω]
      have ht01 : tK ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 :=
        (mem_coordRing_X0X1 tK).mpr ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ),
          by rw [laurentToK0_single, map_one, one_mul, zpow_one]⟩
      have hEq : (ω ![ddt]) • dtForm = (ω ![ddt]) • wedgeList ![tK] := by
        rw [wedgeList_one, Matrix.cons_val_zero, ddt_tK, one_smul]
      rw [hEq]
      exact Submodule.subset_span ⟨ω ![ddt], ![tK], h, fun i => by fin_cases i; exact ht01, rfl⟩
  rw [hiff, mem_coordRing_X0X1]
  constructor
  · rintro ⟨g, hgx⟩
    exact ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g, by
      rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, hgx]⟩
  · rintro ⟨g, hgx⟩
    exact ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g, by
      rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, hgx,
        inv_mul_cancel_left₀ tK_ne_zero]⟩

/-- The counterexample `(ℙ¹_ℂ, {0} ∪ {∞})` as a `SmoothProjLogPair`. -/
noncomputable abbrev p1LogPair : SmoothProjLogPair where
  ambientDim := 1
  dim := 1
  dim_le := le_rfl
  ideal := I0
  ideal_homog := fun f hf n => by
    have h0 : f = 0 := hf
    rw [h0, map_zero]
    exact Ideal.zero_mem _
  ideal_prime := instPrimeI0
  nonempty := ⟨0, X0_not_mem_I0⟩
  smooth_jacobian := fun x _ _ => by
    have hset : { v : Fin 2 → ℂ |
        ∃ f ∈ I0, v = fun j => MvPolynomial.eval x (MvPolynomial.pderiv j f) } = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, hf, rfl⟩
        have h0 : f = 0 := hf
        funext j; simp [h0]
      · rintro rfl
        exact ⟨0, Ideal.zero_mem _, by funext j; simp⟩
    rw [hset, Submodule.span_zero_singleton, finrank_bot]
  trdeg_der := finrank_der_K0
  numCharts := 2
  numCharts_pos := Nat.zero_lt_two
  chartPoly := ![MvPolynomial.X 0, MvPolynomial.X 1]
  chartDeg := ![1, 1]
  chartDeg_pos := fun α => by fin_cases α <;> decide
  chartPoly_homog := fun α => by
    fin_cases α
    · exact MvPolynomial.isHomogeneous_X ℂ 0
    · exact MvPolynomial.isHomogeneous_X ℂ 1
  chartPoly_not_mem := fun α => by
    fin_cases α
    · exact X0_not_mem_I0
    · exact X1_not_mem_I0
  cover_radical := fun i => by
    apply Ideal.le_radical
    refine Ideal.mem_sup_right (Ideal.subset_span ?_)
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  chartCoords := fun α => match α with
    | ⟨0, _⟩ => ![tK]
    | ⟨1, _⟩ => ![tK⁻¹]
  chartCoords_mem := fun α j => by
    fin_cases α <;> fin_cases j
    · exact (mem_coordRing_X0 tK).mpr ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ),
        fun n hn => lpoly_coeff_single_of_ne (by omega),
        by rw [laurentToK0_single, map_one, one_mul, zpow_one]⟩
    · exact (mem_coordRing_X1 tK⁻¹).mpr ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ),
        fun n hn => lpoly_coeff_single_of_ne (by omega),
        by rw [laurentToK0_single, map_one, one_mul, zpow_neg_one]⟩
  chartCoords_indep := fun α => by
    fin_cases α
    · rw [Fintype.linearIndependent_iff]
      intro f hf i
      fin_cases i
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hf
      have h0 : (f 0 • extDerivLM 0 (constForm tK)) ![ddt] = 0 := by rw [hf]; rfl
      rw [extDerivLM_zero_constForm, ddt_tK, one_smul] at h0
      change f 0 * ddt tK = 0 at h0
      rwa [ddt_tK, mul_one] at h0
    · rw [Fintype.linearIndependent_iff]
      intro f hf i
      fin_cases i
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hf
      have h0 : (f 0 • extDerivLM 0 (constForm tK⁻¹)) ![ddt] = 0 := by rw [hf]; rfl
      rw [extDerivLM_zero_constForm] at h0
      have hd : ddt tK⁻¹ = -tK⁻¹ ^ 2 := by
        have := der_zpow ddt tK tK_ne_zero (-1)
        rw [zpow_neg_one, ddt_tK, mul_one] at this
        rw [this]
        have h2 : tK ^ (-1 - 1 : ℤ) = tK⁻¹ ^ 2 := by
          rw [inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
        rw [h2]; push_cast; ring
      change f 0 * (ddt tK⁻¹ * ddt tK) = 0 at h0
      rw [hd, ddt_tK, mul_one, mul_eq_zero] at h0
      refine h0.resolve_right ?_
      rw [neg_eq_zero, sq_eq_zero_iff, inv_eq_zero]
      exact tK_ne_zero
  chartCoords_span := fun α => by
    fin_cases α
    · ext ω
      constructor
      · intro hω
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
        · rintro _ ⟨a, j, ha, rfl⟩
          fin_cases j
          change a • extDerivLM 0 (constForm tK) ∈ regularForms I0 (MvPolynomial.X 0) 1 1
          rw [extDerivLM_zero_constForm, ddt_tK, one_smul, regularForms_one_X0_iff]
          obtain ⟨g, hg, rfl⟩ := (mem_coordRing_X0 a).mp ha
          refine ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g, fun n hn => ?_, ?_⟩
          · rw [lpoly_coeff_single_mul, one_mul]
            exact hg (n - 1) (by omega)
          · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one]
            change tK * laurentToK0 g = tK * (laurentToK0 g * ddt tK)
            rw [ddt_tK, mul_one]
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; exact Submodule.smul_mem _ c hx
      · intro hω
        change ω ∈ regularForms I0 (MvPolynomial.X 0) 1 1 at hω
        rw [regularForms_one_X0_iff] at hω
        obtain ⟨g, hg, hgx⟩ := hω
        have ha : ω ![ddt] ∈ coordRing I0 (MvPolynomial.X 0) 1 := by
          rw [mem_coordRing_X0]
          refine ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g, fun n hn => ?_, ?_⟩
          · rw [lpoly_coeff_single_mul, one_mul]
            exact hg (n - -1) (by omega)
          · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, hgx,
              inv_mul_cancel_left₀ tK_ne_zero]
        rw [rationalForm_one_eq ω]
        refine Submodule.subset_span ⟨ω ![ddt], 0, ha, ?_⟩
        change (ω ![ddt]) • dtForm = (ω ![ddt]) • extDerivLM 0 (constForm tK)
        rw [extDerivLM_zero_constForm, ddt_tK, one_smul]
    · ext ω
      have hd : ddt tK⁻¹ = -tK⁻¹ ^ 2 := by
        have := der_zpow ddt tK tK_ne_zero (-1)
        rw [zpow_neg_one, ddt_tK, mul_one] at this
        rw [this]
        have h2 : tK ^ (-1 - 1 : ℤ) = tK⁻¹ ^ 2 := by
          rw [inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
        rw [h2]; push_cast; ring
      constructor
      · intro hω
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
        · rintro _ ⟨a, j, ha, rfl⟩
          fin_cases j
          change a • extDerivLM 0 (constForm tK⁻¹) ∈ regularForms I0 (MvPolynomial.X 1) 1 1
          rw [extDerivLM_zero_constForm, hd, regularForms_one_X1_iff]
          obtain ⟨g, hg, rfl⟩ := (mem_coordRing_X1 a).mp ha
          refine ⟨AddMonoidAlgebra.single (-1 : ℤ) (-1 : ℂ) * g, fun n hn => ?_, ?_⟩
          · rw [lpoly_coeff_single_mul, hg (n - -1) (by omega), mul_zero]
          · rw [map_mul, laurentToK0_single, map_neg, map_one, zpow_neg_one]
            change (-1) * tK⁻¹ * laurentToK0 g = tK * (laurentToK0 g * (-tK⁻¹ ^ 2 * ddt tK))
            rw [ddt_tK, mul_one]
            field_simp [tK_ne_zero]
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; exact Submodule.smul_mem _ c hx
      · intro hω
        change ω ∈ regularForms I0 (MvPolynomial.X 1) 1 1 at hω
        rw [regularForms_one_X1_iff] at hω
        obtain ⟨g, hg, hgx⟩ := hω
        have ha : (-tK ^ 2) * ω ![ddt] ∈ coordRing I0 (MvPolynomial.X 1) 1 := by
          rw [mem_coordRing_X1]
          refine ⟨AddMonoidAlgebra.single (1 : ℤ) (-1 : ℂ) * g, fun n hn => ?_, ?_⟩
          · rw [lpoly_coeff_single_mul, hg (n - 1) (by omega), mul_zero]
          · rw [map_mul, laurentToK0_single, map_neg, map_one, zpow_one, hgx]; ring
        rw [rationalForm_one_eq ω]
        refine Submodule.subset_span ⟨(-tK ^ 2) * ω ![ddt], 0, ha, ?_⟩
        change (ω ![ddt]) • dtForm = ((-tK ^ 2) * ω ![ddt]) • extDerivLM 0 (constForm tK⁻¹)
        rw [extDerivLM_zero_constForm, hd, smul_smul]
        congr 1
        field_simp [tK_ne_zero]
  numComponents := 2
  compEq := ![![tK, 1], ![1, tK⁻¹]]
  compEq_mem := fun c α => by
    fin_cases c <;> fin_cases α
    · exact (mem_coordRing_X0 tK).mpr ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ),
        fun n hn => lpoly_coeff_single_of_ne (by omega),
        by rw [laurentToK0_single, map_one, one_mul, zpow_one]⟩
    · exact Subalgebra.one_mem _
    · exact Subalgebra.one_mem _
    · exact (mem_coordRing_X1 tK⁻¹).mpr ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ),
        fun n hn => lpoly_coeff_single_of_ne (by omega),
        by rw [laurentToK0_single, map_one, one_mul, zpow_neg_one]⟩
  compEq_ne_zero := fun c α => by
    fin_cases c <;> fin_cases α
    · exact tK_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
    · exact inv_ne_zero tK_ne_zero
  compEq_compat := fun c α β => by
    have ht01 : tK ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 :=
      (mem_coordRing_X0X1 tK).mpr ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ),
        by rw [laurentToK0_single, map_one, one_mul, zpow_one]⟩
    have ht01i : tK⁻¹ ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 :=
      (mem_coordRing_X0X1 tK⁻¹).mpr ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ),
        by rw [laurentToK0_single, map_one, one_mul, zpow_neg_one]⟩
    have hcomm : (MvPolynomial.X 1 * MvPolynomial.X 0 : HomogPoly 1) =
        MvPolynomial.X 0 * MvPolynomial.X 1 := mul_comm _ _
    fin_cases c <;> fin_cases α <;> fin_cases β
    · change tK / tK ∈ _ ∧ tK / tK ∈ _
      rw [div_self tK_ne_zero]; exact ⟨Subalgebra.one_mem _, Subalgebra.one_mem _⟩
    · change tK / 1 ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 ∧
        1 / tK ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2
      rw [div_one, one_div]; exact ⟨ht01, ht01i⟩
    · change 1 / tK ∈ coordRing I0 (MvPolynomial.X 1 * MvPolynomial.X 0) 2 ∧
        tK / 1 ∈ coordRing I0 (MvPolynomial.X 1 * MvPolynomial.X 0) 2
      rw [one_div, div_one, hcomm]; exact ⟨ht01i, ht01⟩
    · change (1 : K0) / 1 ∈ _ ∧ (1 : K0) / 1 ∈ _
      rw [div_one]; exact ⟨Subalgebra.one_mem _, Subalgebra.one_mem _⟩
    · change (1 : K0) / 1 ∈ _ ∧ (1 : K0) / 1 ∈ _
      rw [div_one]; exact ⟨Subalgebra.one_mem _, Subalgebra.one_mem _⟩
    · change 1 / tK⁻¹ ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 ∧
        tK⁻¹ / 1 ∈ coordRing I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2
      rw [one_div, inv_inv, div_one]; exact ⟨ht01, ht01i⟩
    · change tK⁻¹ / 1 ∈ coordRing I0 (MvPolynomial.X 1 * MvPolynomial.X 0) 2 ∧
        1 / tK⁻¹ ∈ coordRing I0 (MvPolynomial.X 1 * MvPolynomial.X 0) 2
      rw [div_one, one_div, inv_inv, hcomm]; exact ⟨ht01i, ht01⟩
    · change tK⁻¹ / tK⁻¹ ∈ _ ∧ tK⁻¹ / tK⁻¹ ∈ _
      rw [div_self (inv_ne_zero tK_ne_zero)]; exact ⟨Subalgebra.one_mem _, Subalgebra.one_mem _⟩
  compEq_snc := fun α => by
    fin_cases α
    · refine ⟨![some 0, none], ?_, ?_, ?_⟩
      · intro c hc; fin_cases c
        · simp at hc
        · simp
      · intro c j hc; fin_cases c <;> fin_cases j
        · exact ⟨1, Subalgebra.one_mem _, by rw [inv_one]; exact Subalgebra.one_mem _,
            by simp⟩
        · simp at hc
      · intro c₁ c₂ j h1 h2; fin_cases c₁ <;> fin_cases c₂ <;> simp_all
    · refine ⟨![none, some 0], ?_, ?_, ?_⟩
      · intro c hc; fin_cases c
        · simp
        · simp at hc
      · intro c j hc; fin_cases c <;> fin_cases j
        · simp at hc
        · exact ⟨1, Subalgebra.one_mem _, by rw [inv_one]; exact Subalgebra.one_mem _,
            by simp⟩
      · intro c₁ c₂ j h1 h2; fin_cases c₁ <;> fin_cases c₂ <;> simp_all

/-! ## Section 4: Ordered Čech tuples and exact `logForms` / `weightForms` on `p1LogPair` -/

def tup0 : OrderedTuple 2 0 := ⟨fun _ => 0, fun _ _ h => absurd h (by omega)⟩
def tup1 : OrderedTuple 2 0 := ⟨fun _ => 1, fun _ _ h => absurd h (by omega)⟩
def tup01 : OrderedTuple 2 1 := ⟨id, strictMono_id⟩

lemma orderedTuple_zero_cases (α : OrderedTuple 2 0) :
    α = tup0 ∨ α = tup1 := by
  rcases h : α.1 0 with ⟨v, hv⟩
  interval_cases v
  · left; apply Subtype.ext; funext i; fin_cases i; exact h
  · right; apply Subtype.ext; funext i; fin_cases i; exact h

lemma tup0_ne_tup1 : tup0 ≠ tup1 := by
  intro h
  have h0 : (tup0.1 0 : Fin 2) = tup1.1 0 := congrFun (congrArg Subtype.val h) 0
  exact Fin.zero_ne_one h0

lemma orderedTuple_one_eq (α : OrderedTuple 2 1) : α = tup01 := by
  apply Subtype.ext
  funext i
  have hlt : (α.1 0 : ℕ) < (α.1 1 : ℕ) := α.2 (by decide : (0 : Fin 2) < 1)
  have h1lt : (α.1 1 : ℕ) < 2 := (α.1 1).isLt
  have h0 : α.1 0 = 0 := Fin.ext (by omega)
  have h1 : α.1 1 = 1 := Fin.ext (by omega)
  fin_cases i
  · exact h0
  · exact h1

lemma orderedTuple_two_le_isEmpty {q : ℕ} (hq : 2 ≤ q) :
    IsEmpty (OrderedTuple 2 q) := by
  refine ⟨fun α => ?_⟩
  have h01 : (α.1 ⟨0, by omega⟩ : ℕ) < (α.1 ⟨1, by omega⟩ : ℕ) :=
    α.2 (by simp [Fin.lt_def])
  have h12 : (α.1 ⟨1, by omega⟩ : ℕ) < (α.1 ⟨2, by omega⟩ : ℕ) :=
    α.2 (by simp [Fin.lt_def])
  have hlt : (α.1 ⟨2, by omega⟩ : ℕ) < 2 := (α.1 ⟨2, by omega⟩).isLt
  omega

lemma overlap_tup0 :
    overlapPoly p1LogPair tup0 = (MvPolynomial.X 0 : HomogPoly 1) ∧
    overlapDeg p1LogPair tup0 = 1 ∧
    overlapDivEq p1LogPair tup0 = tK := by
  refine ⟨?_, ?_, ?_⟩
  · change ∏ j : Fin 1, ![MvPolynomial.X 0, MvPolynomial.X 1] (0 : Fin 2) = MvPolynomial.X 0
    simp
  · change ∑ j : Fin 1, ![1, 1] (0 : Fin 2) = 1
    simp
  · change ∏ c : Fin 2, ![![tK, 1], ![1, tK⁻¹]] c 0 = tK
    rw [Fin.prod_univ_two]; simp

lemma overlap_tup1 :
    overlapPoly p1LogPair tup1 = (MvPolynomial.X 1 : HomogPoly 1) ∧
    overlapDeg p1LogPair tup1 = 1 ∧
    overlapDivEq p1LogPair tup1 = tK⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · change ∏ j : Fin 1, ![MvPolynomial.X 0, MvPolynomial.X 1] (1 : Fin 2) = MvPolynomial.X 1
    simp
  · change ∑ j : Fin 1, ![1, 1] (1 : Fin 2) = 1
    simp
  · change ∏ c : Fin 2, ![![tK, 1], ![1, tK⁻¹]] c 1 = tK⁻¹
    rw [Fin.prod_univ_two]; simp

lemma overlap_tup01 :
    overlapPoly p1LogPair tup01 = (MvPolynomial.X 0 * MvPolynomial.X 1 : HomogPoly 1) ∧
    overlapDeg p1LogPair tup01 = 2 ∧
    overlapDivEq p1LogPair tup01 = tK := by
  refine ⟨?_, ?_, ?_⟩
  · change ∏ j : Fin 2, ![MvPolynomial.X 0, MvPolynomial.X 1] j =
      MvPolynomial.X 0 * MvPolynomial.X 1
    rw [Fin.prod_univ_two]; rfl
  · change ∑ j : Fin 2, ![1, 1] j = 2
    rw [Fin.sum_univ_two]; rfl
  · change ∏ c : Fin 2, ![![tK, 1], ![1, tK⁻¹]] c 0 = tK
    rw [Fin.prod_univ_two]; simp

lemma logForms_zero_tup0 (ω : RationalForm K0 0) :
    ω ∈ logForms p1LogPair 0 tup0 ↔
      ∃ g : LPoly, (∀ n < 0, g.coeff n = 0) ∧ laurentToK0 g = ω Fin.elim0 := by
  rcases overlap_tup0 with ⟨hp, hd, hdiv⟩
  have hmem : ω ∈ logForms p1LogPair 0 tup0 ↔
      tK • ω ∈ regularForms I0 (MvPolynomial.X 0) 1 0 ∧
      tK • extDerivLM 0 ω ∈ regularForms I0 (MvPolynomial.X 0) 1 1 := by
    unfold logForms
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap,
      LinearMap.comp_apply, hp, hd, hdiv]
    rfl
  rw [hmem]
  rw [regularForms_zero_iff, regularForms_one_X0_iff, extDerivLM_zero_apply, mem_coordRing_X0]
  constructor
  · rintro ⟨⟨g₁, hg₁, h1⟩, ⟨g₂, hg₂, h2⟩⟩
    change laurentToK0 g₁ = tK * ω Fin.elim0 at h1
    change laurentToK0 g₂ = tK * (tK * (ddt (ω Fin.elim0) * ddt tK)) at h2
    rw [ddt_tK, mul_one] at h2
    let g0 : LPoly := AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g₁
    have hg0 : laurentToK0 g0 = ω Fin.elim0 := by
      rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, h1,
        inv_mul_cancel_left₀ tK_ne_zero]
    have hcoeff_neg1 : g0.coeff (-1) = 0 := by
      have hmul : laurentToK0 (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * eulerDeriv g0) =
          laurentToK0 g₂ := by
        rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one,
          ← tK_mul_ddt_laurent, hg0, h2]
      have heq := laurentToK0_injective hmul
      have h0 := congrArg (fun f : LPoly => f.coeff 0) heq
      rw [lpoly_coeff_single_mul, one_mul, eulerDeriv_apply, hg₂ 0 (le_refl 0)] at h0
      simpa using h0
    refine ⟨g0, fun n hn => ?_, hg0⟩
    by_cases h1n : n = -1
    · exact h1n ▸ hcoeff_neg1
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg₁ (n - -1) (by omega)
  · rintro ⟨g, hg, hgw⟩
    refine ⟨⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g, fun n hn => ?_, ?_⟩,
      ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * eulerDeriv g, fun n hn => ?_, ?_⟩⟩
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg (n - 1) (by omega)
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, hgw]; rfl
    · rw [lpoly_coeff_single_mul, one_mul, eulerDeriv_apply]
      rw [hg (n - 1) (by omega), mul_zero]
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one,
        ← tK_mul_ddt_laurent, hgw]
      change tK * (tK * ddt (ω Fin.elim0)) = tK * (tK * (ddt (ω Fin.elim0) * ddt tK))
      rw [ddt_tK, mul_one]

lemma logForms_zero_tup1 (ω : RationalForm K0 0) :
    ω ∈ logForms p1LogPair 0 tup1 ↔
      ∃ g : LPoly, (∀ n > 0, g.coeff n = 0) ∧ laurentToK0 g = ω Fin.elim0 := by
  rcases overlap_tup1 with ⟨hp, hd, hdiv⟩
  have hmem : ω ∈ logForms p1LogPair 0 tup1 ↔
      tK⁻¹ • ω ∈ regularForms I0 (MvPolynomial.X 1) 1 0 ∧
      tK⁻¹ • extDerivLM 0 ω ∈ regularForms I0 (MvPolynomial.X 1) 1 1 := by
    unfold logForms
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap,
      LinearMap.comp_apply, hp, hd, hdiv]
    rfl
  rw [hmem]
  rw [regularForms_zero_iff, regularForms_one_X1_iff, extDerivLM_zero_apply, mem_coordRing_X1]
  constructor
  · rintro ⟨⟨g₁, hg₁, h1⟩, ⟨g₂, hg₂, h2⟩⟩
    change laurentToK0 g₁ = tK⁻¹ * ω Fin.elim0 at h1
    change laurentToK0 g₂ = tK * (tK⁻¹ * (ddt (ω Fin.elim0) * ddt tK)) at h2
    rw [ddt_tK, mul_one, mul_inv_cancel_left₀ tK_ne_zero] at h2
    let g0 : LPoly := AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g₁
    have hg0 : laurentToK0 g0 = ω Fin.elim0 := by
      rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, h1,
        mul_inv_cancel_left₀ tK_ne_zero]
    have hcoeff_1 : g0.coeff 1 = 0 := by
      have hmul : laurentToK0 (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * eulerDeriv g0) =
          laurentToK0 g₂ := by
        rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one,
          ← tK_mul_ddt_laurent, hg0, inv_mul_cancel_left₀ tK_ne_zero, h2]
      have heq := laurentToK0_injective hmul
      have h0 := congrArg (fun f : LPoly => f.coeff 0) heq
      rw [lpoly_coeff_single_mul, one_mul, eulerDeriv_apply,
        hg₂ 0 (le_refl 0)] at h0
      simpa using h0
    refine ⟨g0, fun n hn => ?_, hg0⟩
    by_cases h1n : n = 1
    · exact h1n ▸ hcoeff_1
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg₁ (n - 1) (by omega)
  · rintro ⟨g, hg, hgw⟩
    refine ⟨⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g, fun n hn => ?_, ?_⟩,
      ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * eulerDeriv g, fun n hn => ?_, ?_⟩⟩
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg (n - -1) (by omega)
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, hgw]; rfl
    · rw [lpoly_coeff_single_mul, one_mul, eulerDeriv_apply]
      rw [hg (n - -1) (by omega), mul_zero]
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one,
        ← tK_mul_ddt_laurent, hgw, inv_mul_cancel_left₀ tK_ne_zero]
      change ddt (ω Fin.elim0) = tK * (tK⁻¹ * (ddt (ω Fin.elim0) * ddt tK))
      rw [ddt_tK, mul_one, mul_inv_cancel_left₀ tK_ne_zero]

lemma logForms_zero_tup01 (ω : RationalForm K0 0) :
    ω ∈ logForms p1LogPair 0 tup01 ↔ ∃ g : LPoly, laurentToK0 g = ω Fin.elim0 := by
  rcases overlap_tup01 with ⟨hp, hd, hdiv⟩
  have hmem : ω ∈ logForms p1LogPair 0 tup01 ↔
      tK • ω ∈ regularForms I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 0 ∧
      tK • extDerivLM 0 ω ∈ regularForms I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 1 := by
    unfold logForms
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap,
      LinearMap.comp_apply, hp, hd, hdiv]
    rfl
  rw [hmem]
  rw [regularForms_zero_iff, regularForms_one_X0X1_iff, extDerivLM_zero_apply, mem_coordRing_X0X1]
  constructor
  · rintro ⟨⟨g₁, h1⟩, _⟩
    change laurentToK0 g₁ = tK * ω Fin.elim0 at h1
    exact ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g₁, by
      rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, h1,
        inv_mul_cancel_left₀ tK_ne_zero]⟩
  · rintro ⟨g, hgw⟩
    refine ⟨⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g, ?_⟩,
      ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * eulerDeriv g, ?_⟩⟩
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, hgw]; rfl
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, ← tK_mul_ddt_laurent, hgw]
      change tK * (tK * ddt (ω Fin.elim0)) = tK * (tK * (ddt (ω Fin.elim0) * ddt tK))
      rw [ddt_tK, mul_one]

lemma logForms_one_tup0 (ω : RationalForm K0 1) :
    ω ∈ logForms p1LogPair 1 tup0 ↔
      ∃ g : LPoly, (∀ n < 0, g.coeff n = 0) ∧ laurentToK0 g = tK * ω ![ddt] := by
  rcases overlap_tup0 with ⟨hp, hd, hdiv⟩
  have hmem : ω ∈ logForms p1LogPair 1 tup0 ↔
      tK • ω ∈ regularForms I0 (MvPolynomial.X 0) 1 1 := by
    unfold logForms
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap,
      LinearMap.comp_apply, hp, hd, hdiv]
    change (tK • ω ∈ regularForms I0 (MvPolynomial.X 0) 1 1 ∧
      tK • extDerivLM 1 ω ∈ regularForms I0 (MvPolynomial.X 0) 1 2) ↔ _
    rw [extDerivLM_succ_eq_zero, smul_zero]
    exact and_iff_left (Submodule.zero_mem _)
  rw [hmem]
  rw [regularForms_one_X0_iff]
  constructor
  · rintro ⟨g₁, hg₁, h1⟩
    change laurentToK0 g₁ = tK * (tK * ω ![ddt]) at h1
    refine ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g₁, fun n hn => ?_, ?_⟩
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg₁ (n - -1) (by omega)
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, h1,
        inv_mul_cancel_left₀ tK_ne_zero]
  · rintro ⟨g, hg, hgw⟩
    refine ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g, fun n hn => ?_, ?_⟩
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg (n - 1) (by omega)
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, hgw]; rfl

lemma logForms_one_tup1 (ω : RationalForm K0 1) :
    ω ∈ logForms p1LogPair 1 tup1 ↔
      ∃ g : LPoly, (∀ n > 0, g.coeff n = 0) ∧ laurentToK0 g = tK * ω ![ddt] := by
  rcases overlap_tup1 with ⟨hp, hd, hdiv⟩
  have hmem : ω ∈ logForms p1LogPair 1 tup1 ↔
      tK⁻¹ • ω ∈ regularForms I0 (MvPolynomial.X 1) 1 1 := by
    unfold logForms
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap,
      LinearMap.comp_apply, hp, hd, hdiv]
    change (tK⁻¹ • ω ∈ regularForms I0 (MvPolynomial.X 1) 1 1 ∧
      tK⁻¹ • extDerivLM 1 ω ∈ regularForms I0 (MvPolynomial.X 1) 1 2) ↔ _
    rw [extDerivLM_succ_eq_zero, smul_zero]
    exact and_iff_left (Submodule.zero_mem _)
  rw [hmem]
  rw [regularForms_one_X1_iff]
  constructor
  · rintro ⟨g₁, hg₁, h1⟩
    change laurentToK0 g₁ = tK * (tK⁻¹ * ω ![ddt]) at h1
    rw [mul_inv_cancel_left₀ tK_ne_zero] at h1
    refine ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g₁, fun n hn => ?_, ?_⟩
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg₁ (n - 1) (by omega)
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, h1]
  · rintro ⟨g, hg, hgw⟩
    refine ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g, fun n hn => ?_, ?_⟩
    · rw [lpoly_coeff_single_mul, one_mul]
      exact hg (n - -1) (by omega)
    · rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, hgw,
        inv_mul_cancel_left₀ tK_ne_zero]
      change ω ![ddt] = tK * (tK⁻¹ * ω ![ddt])
      rw [mul_inv_cancel_left₀ tK_ne_zero]

lemma logForms_one_tup01 (ω : RationalForm K0 1) :
    ω ∈ logForms p1LogPair 1 tup01 ↔ ∃ g : LPoly, laurentToK0 g = tK * ω ![ddt] := by
  rcases overlap_tup01 with ⟨hp, hd, hdiv⟩
  have hmem : ω ∈ logForms p1LogPair 1 tup01 ↔
      tK • ω ∈ regularForms I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 1 := by
    unfold logForms
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap,
      LinearMap.comp_apply, hp, hd, hdiv]
    change (tK • ω ∈ regularForms I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 1 ∧
      tK • extDerivLM 1 ω ∈ regularForms I0 (MvPolynomial.X 0 * MvPolynomial.X 1) 2 2) ↔ _
    rw [extDerivLM_succ_eq_zero, smul_zero]
    exact and_iff_left (Submodule.zero_mem _)
  rw [hmem]
  rw [regularForms_one_X0X1_iff]
  constructor
  · rintro ⟨g₁, h1⟩
    change laurentToK0 g₁ = tK * (tK * ω ![ddt]) at h1
    exact ⟨AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) * g₁, by
      rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_neg_one, h1,
        inv_mul_cancel_left₀ tK_ne_zero]⟩
  · rintro ⟨g, hgw⟩
    exact ⟨AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) * g, by
      rw [map_mul, laurentToK0_single, map_one, one_mul, zpow_one, hgw]; rfl⟩

/-! ## Section 5: Laurent splitting and `logHodgePoly p1LogPair = 1 - u` -/

/-- Split a Laurent polynomial `g` into nonpositive part `gNeg` (`n ≤ 0`) and strictly positive
part `gPos` (`n ≥ 1`), so `g = gNeg - (-gPos)`. -/
noncomputable def lpolyPos (g : LPoly) : LPoly :=
  ∑ n ∈ g.coeff.support, if 0 < n then AddMonoidAlgebra.single n (g.coeff n) else 0

noncomputable def lpolyNonpos (g : LPoly) : LPoly :=
  ∑ n ∈ g.coeff.support, if n ≤ 0 then AddMonoidAlgebra.single n (g.coeff n) else 0

lemma lpolyPos_apply (g : LPoly) (n : ℤ) :
    (lpolyPos g).coeff n = if 0 < n then g.coeff n else 0 := by
  unfold lpolyPos
  rw [lpoly_coeff_sum, Finsupp.finsetSum_apply]
  by_cases hn : n ∈ g.coeff.support
  · rw [Finset.sum_eq_single n]
    · split_ifs
      · rw [lpoly_coeff_single, if_pos rfl]
      · rfl
    · intro m _ hmn
      split_ifs
      · exact lpoly_coeff_single_of_ne hmn
      · rfl
    · intro h; exact absurd hn h
  · rw [Finsupp.notMem_support_iff.mp hn, ite_self]
    refine Finset.sum_eq_zero fun m hm => ?_
    split_ifs
    · exact lpoly_coeff_single_of_ne (fun heq : m = n => hn (heq ▸ hm))
    · rfl

lemma lpolyNonpos_apply (g : LPoly) (n : ℤ) :
    (lpolyNonpos g).coeff n = if n ≤ 0 then g.coeff n else 0 := by
  unfold lpolyNonpos
  rw [lpoly_coeff_sum, Finsupp.finsetSum_apply]
  by_cases hn : n ∈ g.coeff.support
  · rw [Finset.sum_eq_single n]
    · split_ifs
      · rw [lpoly_coeff_single, if_pos rfl]
      · rfl
    · intro m _ hmn
      split_ifs
      · exact lpoly_coeff_single_of_ne hmn
      · rfl
    · intro h; exact absurd hn h
  · rw [Finsupp.notMem_support_iff.mp hn, ite_self]
    refine Finset.sum_eq_zero fun m hm => ?_
    split_ifs
    · exact lpoly_coeff_single_of_ne (fun heq : m = n => hn (heq ▸ hm))
    · rfl

lemma lpoly_split (g : LPoly) : lpolyNonpos g - (-lpolyPos g) = g := by
  apply AddMonoidAlgebra.ext
  ext n
  rw [lpoly_coeff_sub, lpoly_coeff_neg, Finsupp.sub_apply, Finsupp.neg_apply, sub_neg_eq_add,
    lpolyNonpos_apply, lpolyPos_apply]
  by_cases hn : n ≤ 0
  · simp [hn, not_lt.mpr hn]
  · simp [hn, not_le.mp hn]

lemma cechDiff_zero_apply (p : ℕ) (c : CechAmb p1LogPair p 0) :
    cechDiff p1LogPair p 0 c tup01 = c tup1 - c tup0 := by
  unfold cechDiff
  rw [LinearMap.pi_apply, LinearMap.sum_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    LinearMap.smul_apply, LinearMap.proj_apply]
  have h0 : (⟨tup01.1 ∘ Fin.succAbove 0,
      tup01.2.comp (Fin.strictMono_succAbove 0)⟩ : OrderedTuple p1LogPair.numCharts 0) = tup1 := by
    apply Subtype.ext; funext i; fin_cases i; rfl
  have h1 : (⟨tup01.1 ∘ Fin.succAbove 1,
      tup01.2.comp (Fin.strictMono_succAbove 1)⟩ : OrderedTuple p1LogPair.numCharts 0) = tup0 := by
    apply Subtype.ext; funext i; fin_cases i; rfl
  rw [h0, h1, sub_eq_add_neg]

lemma cechAmb_subsingleton_of_two_le_p {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Subsingleton (CechAmb p1LogPair p q) :=
  ⟨fun c₁ c₂ => funext fun α => by
    rw [rationalForm_eq_zero_of_two_le hp (c₁ α), rationalForm_eq_zero_of_two_le hp (c₂ α)]⟩

lemma cechAmb_subsingleton_of_two_le_q (p : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (CechAmb p1LogPair p q) := by
  have := orderedTuple_two_le_isEmpty hq
  exact ⟨fun c₁ c₂ => funext fun α => isEmptyElim α⟩

lemma subQuot_subsingleton_of_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Z B : Submodule ℂ V} (h : Z ≤ B) : Subsingleton (SubQuot Z B) := by
  refine ⟨fun x y => ?_⟩
  refine Submodule.Quotient.induction_on _ x fun a => ?_
  refine Submodule.Quotient.induction_on _ y fun b => ?_
  rw [Submodule.Quotient.eq]
  exact h (Z.sub_mem a.2 b.2)

lemma finrank_subQuot_eq_zero_of_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Z B : Submodule ℂ V} (h : Z ≤ B) : Module.finrank ℂ (SubQuot Z B) = 0 := by
  have := subQuot_subsingleton_of_eq h
  exact Module.finrank_zero_of_subsingleton

lemma finrank_subQuot_top_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] ℂ) : Module.finrank ℂ (SubQuot (⊤ : Submodule ℂ V) ⊥) = 1 := by
  have e2 : SubQuot (⊤ : Submodule ℂ V) ⊥ ≃ₗ[ℂ] ℂ :=
    ((Submodule.quotEquivOfEqBot _ (by rw [Submodule.comap_bot, Submodule.ker_subtype])).trans
      Submodule.topEquiv).trans e
  rw [e2.finrank_eq, Module.finrank_self]

lemma finrank_gr_of_step {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] ℂ) (F : ℕ → Submodule ℂ V) (W : ℤ → Submodule ℂ V) (p0 q0 : ℕ)
    (hF : ∀ p : ℕ, F p = if p ≤ p0 then ⊤ else ⊥)
    (hW : ∀ m : ℤ, W m = if (p0 : ℤ) + (q0 : ℤ) ≤ m then ⊤ else ⊥) (p q : ℕ) :
    Module.finrank ℂ
      (SubQuot (F p ⊓ W ((p : ℤ) + (q : ℤ)))
        ((F (p + 1) ⊓ W ((p : ℤ) + (q : ℤ))) ⊔ (F p ⊓ W ((p : ℤ) + (q : ℤ) - 1)))) =
      if p = p0 ∧ q = q0 then 1 else 0 := by
  rw [hF p, hF (p + 1), hW ((p : ℤ) + (q : ℤ)), hW ((p : ℤ) + (q : ℤ) - 1)]
  by_cases hpq : p = p0 ∧ q = q0
  · rcases hpq with ⟨rfl, rfl⟩
    rw [if_pos (show p = p ∧ q = q from ⟨rfl, rfl⟩),
      if_pos (le_refl p), if_pos (le_refl ((p : ℤ) + (q : ℤ))),
      if_neg (show ¬(p + 1 ≤ p) by omega),
      if_neg (show ¬((p : ℤ) + (q : ℤ) ≤ (p : ℤ) + (q : ℤ) - 1) by omega),
      top_inf_eq, bot_inf_eq, inf_bot_eq, sup_bot_eq]
    exact finrank_subQuot_top_bot e
  · rw [if_neg hpq]
    by_cases hp : p ≤ p0
    · rw [if_pos hp]
      by_cases hm : (p0 : ℤ) + (q0 : ℤ) ≤ (p : ℤ) + (q : ℤ)
      · rw [if_pos hm, top_inf_eq]
        by_cases hlt : p + 1 ≤ p0
        · rw [if_pos hlt, top_inf_eq, top_sup_eq]
          exact finrank_subQuot_eq_zero_of_le le_rfl
        · have hm1 : (p0 : ℤ) + (q0 : ℤ) ≤ (p : ℤ) + (q : ℤ) - 1 := by omega
          rw [if_pos hm1, top_inf_eq, sup_top_eq]
          exact finrank_subQuot_eq_zero_of_le le_rfl
      · rw [if_neg hm, inf_bot_eq]
        exact finrank_subQuot_eq_zero_of_le bot_le
    · rw [if_neg hp, bot_inf_eq]
      exact finrank_subQuot_eq_zero_of_le bot_le

lemma logHodgeNumber_eq_zero_of_two_le_p {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    logHodgeNumber p1LogPair p q = 0 := by
  have := cechAmb_subsingleton_of_two_le_p hp q
  unfold logHodgeNumber
  exact Module.finrank_zero_of_subsingleton

lemma logHodgeNumber_eq_zero_of_two_le_q (p : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    logHodgeNumber p1LogPair p q = 0 := by
  have := cechAmb_subsingleton_of_two_le_q p hq
  unfold logHodgeNumber
  exact Module.finrank_zero_of_subsingleton

lemma logHodgeNumber_zero_zero : logHodgeNumber p1LogPair 0 0 = 1 := by
  unfold logHodgeNumber
  set Z := logCochains p1LogPair 0 0 ⊓ LinearMap.ker (cechDiff p1LogPair 0 0)
  have hB : logCoboundaries p1LogPair 0 0 = ⊥ := rfl
  let e : SubQuot Z (logCoboundaries p1LogPair 0 0) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEqBot _ (by rw [hB, Submodule.comap_bot, Submodule.ker_subtype])).trans
      { toFun := fun z =>
          (Classical.choose ((logForms_zero_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))).coeff 0
        map_add' := fun z₁ z₂ => by
          set g₁ := Classical.choose ((logForms_zero_tup0 (z₁.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z₁.2.1 tup0))
          set g₂ := Classical.choose ((logForms_zero_tup0 (z₂.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z₂.2.1 tup0))
          set g₃ := Classical.choose ((logForms_zero_tup0 ((z₁ + z₂).1 tup0)).mp
            ((Submodule.mem_iInf _).mp (z₁ + z₂).2.1 tup0))
          have h1 := (Classical.choose_spec ((logForms_zero_tup0 (z₁.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z₁.2.1 tup0))).2
          have h2 := (Classical.choose_spec ((logForms_zero_tup0 (z₂.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z₂.2.1 tup0))).2
          have h3 := (Classical.choose_spec ((logForms_zero_tup0 ((z₁ + z₂).1 tup0)).mp
            ((Submodule.mem_iInf _).mp (z₁ + z₂).2.1 tup0))).2
          have heq : laurentToK0 g₃ = laurentToK0 (g₁ + g₂) := by
            rw [map_add, h1, h2, h3]; rfl
          exact congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
        map_smul' := fun c z => by
          set g := Classical.choose ((logForms_zero_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))
          set gc := Classical.choose ((logForms_zero_tup0 ((c • z).1 tup0)).mp
            ((Submodule.mem_iInf _).mp (c • z).2.1 tup0))
          have h1 := (Classical.choose_spec ((logForms_zero_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))).2
          have h2 := (Classical.choose_spec ((logForms_zero_tup0 ((c • z).1 tup0)).mp
            ((Submodule.mem_iInf _).mp (c • z).2.1 tup0))).2
          have heq : laurentToK0 gc = laurentToK0 (c • g) := by
            rw [map_smul, h1, h2]; rfl
          exact congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
        invFun := fun c =>
          ⟨fun _ => constForm (algebraMap ℂ K0 c), by
            refine ⟨(Submodule.mem_iInf _).mpr fun α => ?_, ?_⟩
            · rcases orderedTuple_zero_cases α with rfl | rfl
              · exact (logForms_zero_tup0 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
                  fun n hn => lpoly_coeff_single_of_ne (by omega),
                  by rw [laurentToK0_single, zpow_zero, mul_one]; rfl⟩
              · exact (logForms_zero_tup1 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
                  fun n hn => lpoly_coeff_single_of_ne (by omega),
                  by rw [laurentToK0_single, zpow_zero, mul_one]; rfl⟩
            · rw [SetLike.mem_coe, LinearMap.mem_ker]
              funext α
              rw [orderedTuple_one_eq α, cechDiff_zero_apply, sub_self]
              rfl⟩
        left_inv := fun z => by
          apply Subtype.ext
          set g₀ := Classical.choose ((logForms_zero_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))
          have hg₀ := Classical.choose_spec ((logForms_zero_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))
          obtain ⟨g₁, hg₁_supp, hg₁_eq⟩ := (logForms_zero_tup1 (z.1 tup1)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup1)
          have hker : z.1 tup1 = z.1 tup0 := by
            have := congrFun (LinearMap.mem_ker.mp z.2.2) tup01
            rw [cechDiff_zero_apply] at this
            exact sub_eq_zero.mp this
          have hgeq : g₀ = g₁ := laurentToK0_injective (by rw [hg₀.2, hg₁_eq, hker])
          have hconst : g₀ = AddMonoidAlgebra.single (0 : ℤ) (g₀.coeff 0) := by
            apply AddMonoidAlgebra.ext; ext n
            by_cases hn : n = 0
            · simp [hn]
            · rw [lpoly_coeff_single_of_ne (Ne.symm hn)]
              by_cases hlt : n < 0
              · exact hg₀.1 n hlt
              · rw [hgeq]; exact hg₁_supp n (by omega)
          have hval : z.1 tup0 = constForm (algebraMap ℂ K0 (g₀.coeff 0)) := by
            rw [rationalForm_zero_eq (z.1 tup0), ← hg₀.2]
            change constForm (laurentToK0 g₀) = _
            conv_lhs => rw [hconst, laurentToK0_single, zpow_zero, mul_one]
          funext α
          rcases orderedTuple_zero_cases α with rfl | rfl
          · exact hval.symm
          · rw [hker]; exact hval.symm
        right_inv := fun c => by
          dsimp only
          have hmem0 : constForm (algebraMap ℂ K0 c) ∈ logForms p1LogPair 0 tup0 :=
            (logForms_zero_tup0 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
              fun n hn => lpoly_coeff_single_of_ne (by omega),
              by rw [laurentToK0_single, zpow_zero, mul_one]; rfl⟩
          set g := Classical.choose ((logForms_zero_tup0 (constForm (algebraMap ℂ K0 c))).mp hmem0)
          have hg := Classical.choose_spec
            ((logForms_zero_tup0 (constForm (algebraMap ℂ K0 c))).mp hmem0)
          have heq : laurentToK0 g = laurentToK0 (AddMonoidAlgebra.single (0 : ℤ) c) := by
            rw [hg.2, laurentToK0_single, zpow_zero, mul_one]; rfl
          have hc0 := congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
          change g.coeff 0 = c
          rwa [lpoly_coeff_single, if_pos rfl] at hc0 }
  rw [e.finrank_eq, Module.finrank_self]

lemma logHodgeNumber_zero_one : logHodgeNumber p1LogPair 0 1 = 0 := by
  classical
  unfold logHodgeNumber
  have hle : logCochains p1LogPair 0 1 ⊓ LinearMap.ker (cechDiff p1LogPair 0 1) ≤
      logCoboundaries p1LogPair 0 1 := by
    rintro c ⟨hc, _⟩
    obtain ⟨g, hgc⟩ := (logForms_zero_tup01 (c tup01)).mp ((Submodule.mem_iInf _).mp hc tup01)
    let c0 : CechAmb p1LogPair 0 0 := fun α =>
      if α = tup0 then constForm (laurentToK0 (-lpolyPos g))
      else constForm (laurentToK0 (lpolyNonpos g))
    refine ⟨c0, (Submodule.mem_iInf _).mpr fun α => ?_, ?_⟩
    · rcases orderedTuple_zero_cases α with rfl | rfl
      · change c0 tup0 ∈ logForms p1LogPair 0 tup0
        simp only [c0, ↓reduceIte]
        refine (logForms_zero_tup0 _).mpr ⟨-lpolyPos g, fun n hn => ?_, rfl⟩
        rw [lpoly_coeff_neg, Finsupp.neg_apply, lpolyPos_apply,
          if_neg (not_lt.mpr (le_of_lt hn)), neg_zero]
      · change c0 tup1 ∈ logForms p1LogPair 0 tup1
        simp only [c0, tup0_ne_tup1.symm, ↓reduceIte]
        refine (logForms_zero_tup1 _).mpr ⟨lpolyNonpos g, fun n hn => ?_, rfl⟩
        simp [lpolyNonpos_apply, not_le.mpr hn]
    · funext α
      rw [orderedTuple_one_eq α, cechDiff_zero_apply]
      simp only [c0, ↓reduceIte, tup0_ne_tup1.symm]
      rw [constForm_sub, ← map_sub, lpoly_split g, hgc, ← rationalForm_zero_eq]
  have := subQuot_subsingleton_of_eq hle
  exact Module.finrank_zero_of_subsingleton

lemma logHodgeNumber_one_zero : logHodgeNumber p1LogPair 1 0 = 1 := by
  unfold logHodgeNumber
  set Z := logCochains p1LogPair 1 0 ⊓ LinearMap.ker (cechDiff p1LogPair 1 0)
  have hB : logCoboundaries p1LogPair 1 0 = ⊥ := rfl
  let ω0 : RationalForm K0 1 := tK⁻¹ • dtForm
  have hω0 : tK * ω0 ![ddt] = 1 := by
    change tK * (tK⁻¹ * ddt tK) = 1
    rw [ddt_tK, mul_one, mul_inv_cancel₀ tK_ne_zero]
  let e : SubQuot Z (logCoboundaries p1LogPair 1 0) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEqBot _ (by rw [hB, Submodule.comap_bot, Submodule.ker_subtype])).trans
      { toFun := fun z =>
          (Classical.choose ((logForms_one_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))).coeff 0
        map_add' := fun z₁ z₂ => by
          set g₁ := Classical.choose ((logForms_one_tup0 (z₁.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z₁.2.1 tup0))
          set g₂ := Classical.choose ((logForms_one_tup0 (z₂.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z₂.2.1 tup0))
          set g₃ := Classical.choose ((logForms_one_tup0 ((z₁ + z₂).1 tup0)).mp
            ((Submodule.mem_iInf _).mp (z₁ + z₂).2.1 tup0))
          have h1 := (Classical.choose_spec ((logForms_one_tup0 (z₁.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z₁.2.1 tup0))).2
          have h2 := (Classical.choose_spec ((logForms_one_tup0 (z₂.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z₂.2.1 tup0))).2
          have h3 := (Classical.choose_spec ((logForms_one_tup0 ((z₁ + z₂).1 tup0)).mp
            ((Submodule.mem_iInf _).mp (z₁ + z₂).2.1 tup0))).2
          have heq : laurentToK0 g₃ = laurentToK0 (g₁ + g₂) := by
            rw [map_add, h1, h2, h3]; exact mul_add tK _ _
          exact congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
        map_smul' := fun c z => by
          set g := Classical.choose ((logForms_one_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))
          set gc := Classical.choose ((logForms_one_tup0 ((c • z).1 tup0)).mp
            ((Submodule.mem_iInf _).mp (c • z).2.1 tup0))
          have h1 := (Classical.choose_spec ((logForms_one_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))).2
          have h2 := (Classical.choose_spec ((logForms_one_tup0 ((c • z).1 tup0)).mp
            ((Submodule.mem_iInf _).mp (c • z).2.1 tup0))).2
          have heq : laurentToK0 gc = laurentToK0 (c • g) := by
            rw [map_smul, h1, h2, Algebra.smul_def]
            change tK * (c • (z.1 tup0) ![ddt]) = algebraMap ℂ K0 c * (tK * (z.1 tup0) ![ddt])
            rw [Algebra.smul_def]; ring
          exact congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
        invFun := fun c =>
          ⟨fun _ => c • ω0, by
            refine ⟨(Submodule.mem_iInf _).mpr fun α => ?_, ?_⟩
            · have hval : tK * (c • ω0) ![ddt] = algebraMap ℂ K0 c := by
                change tK * (c • ω0 ![ddt]) = _
                rw [Algebra.smul_def, ← mul_assoc, mul_comm tK, mul_assoc, hω0, mul_one]
              rcases orderedTuple_zero_cases α with rfl | rfl
              · change c • ω0 ∈ logForms p1LogPair 1 tup0
                exact (logForms_one_tup0 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
                  fun n hn => lpoly_coeff_single_of_ne (by omega),
                  by rw [laurentToK0_single, zpow_zero, mul_one, hval]⟩
              · change c • ω0 ∈ logForms p1LogPair 1 tup1
                exact (logForms_one_tup1 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
                  fun n hn => lpoly_coeff_single_of_ne (by omega),
                  by rw [laurentToK0_single, zpow_zero, mul_one, hval]⟩
            · rw [SetLike.mem_coe, LinearMap.mem_ker]
              funext α
              rw [orderedTuple_one_eq α, cechDiff_zero_apply, sub_self]
              rfl⟩
        left_inv := fun z => by
          apply Subtype.ext
          set g₀ := Classical.choose ((logForms_one_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))
          have hg₀ := Classical.choose_spec ((logForms_one_tup0 (z.1 tup0)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup0))
          obtain ⟨g₁, hg₁_supp, hg₁_eq⟩ := (logForms_one_tup1 (z.1 tup1)).mp
            ((Submodule.mem_iInf _).mp z.2.1 tup1)
          have hker : z.1 tup1 = z.1 tup0 := by
            have := congrFun (LinearMap.mem_ker.mp z.2.2) tup01
            rw [cechDiff_zero_apply] at this
            exact sub_eq_zero.mp this
          have hgeq : g₀ = g₁ := laurentToK0_injective (by rw [hg₀.2, hg₁_eq, hker])
          have hconst : g₀ = AddMonoidAlgebra.single (0 : ℤ) (g₀.coeff 0) := by
            apply AddMonoidAlgebra.ext; ext n
            by_cases hn : n = 0
            · simp [hn]
            · rw [lpoly_coeff_single_of_ne (Ne.symm hn)]
              by_cases hlt : n < 0
              · exact hg₀.1 n hlt
              · rw [hgeq]; exact hg₁_supp n (by omega)
          have hval : z.1 tup0 = (g₀.coeff 0) • ω0 := by
            rw [rationalForm_one_eq (z.1 tup0)]
            have hmul : z.1 tup0 ![ddt] = algebraMap ℂ K0 (g₀.coeff 0) * tK⁻¹ := by
              apply mul_left_cancel₀ tK_ne_zero
              rw [← hg₀.2]
              change laurentToK0 g₀ = _
              conv_lhs => rw [hconst, laurentToK0_single, zpow_zero, mul_one]
              field_simp [tK_ne_zero]
            rw [hmul]
            ext V
            simp [ω0, Algebra.smul_def, mul_assoc]
          funext α
          rcases orderedTuple_zero_cases α with rfl | rfl
          · exact hval.symm
          · rw [hker]; exact hval.symm
        right_inv := fun c => by
          dsimp only
          have hval : tK * (c • ω0) ![ddt] = algebraMap ℂ K0 c := by
            change tK * (c • ω0 ![ddt]) = _
            rw [Algebra.smul_def, ← mul_assoc, mul_comm tK, mul_assoc, hω0, mul_one]
          have hmem0 : c • ω0 ∈ logForms p1LogPair 1 tup0 :=
            (logForms_one_tup0 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
              fun n hn => lpoly_coeff_single_of_ne (by omega),
              by rw [laurentToK0_single, zpow_zero, mul_one, hval]⟩
          set g := Classical.choose ((logForms_one_tup0 (c • ω0)).mp hmem0)
          have hg := Classical.choose_spec ((logForms_one_tup0 (c • ω0)).mp hmem0)
          have heq : laurentToK0 g = laurentToK0 (AddMonoidAlgebra.single (0 : ℤ) c) := by
            rw [hg.2, hval, laurentToK0_single, zpow_zero, mul_one]
          have hc0 := congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
          change g.coeff 0 = c
          rwa [lpoly_coeff_single, if_pos rfl] at hc0 }
  rw [e.finrank_eq, Module.finrank_self]

lemma logHodgeNumber_one_one : logHodgeNumber p1LogPair 1 1 = 0 := by
  classical
  unfold logHodgeNumber
  have hle : logCochains p1LogPair 1 1 ⊓ LinearMap.ker (cechDiff p1LogPair 1 1) ≤
      logCoboundaries p1LogPair 1 1 := by
    rintro c ⟨hc, _⟩
    obtain ⟨g, hgc⟩ := (logForms_one_tup01 (c tup01)).mp ((Submodule.mem_iInf _).mp hc tup01)
    let c0 : CechAmb p1LogPair 1 0 := fun α =>
      if α = tup0 then (tK⁻¹ * laurentToK0 (-lpolyPos g)) • dtForm
      else (tK⁻¹ * laurentToK0 (lpolyNonpos g)) • dtForm
    refine ⟨c0, (Submodule.mem_iInf _).mpr fun α => ?_, ?_⟩
    · rcases orderedTuple_zero_cases α with rfl | rfl
      · change c0 tup0 ∈ logForms p1LogPair 1 tup0
        simp only [c0, ↓reduceIte]
        refine (logForms_one_tup0 _).mpr ⟨-lpolyPos g, fun n hn => ?_, ?_⟩
        · rw [lpoly_coeff_neg, Finsupp.neg_apply, lpolyPos_apply,
            if_neg (not_lt.mpr (le_of_lt hn)), neg_zero]
        · change _ = tK * (tK⁻¹ * laurentToK0 (-lpolyPos g) * ddt tK)
          rw [ddt_tK, mul_one, mul_inv_cancel_left₀ tK_ne_zero]
      · change c0 tup1 ∈ logForms p1LogPair 1 tup1
        simp only [c0, tup0_ne_tup1.symm, ↓reduceIte]
        refine (logForms_one_tup1 _).mpr ⟨lpolyNonpos g, fun n hn => ?_, ?_⟩
        · simp [lpolyNonpos_apply, not_le.mpr hn]
        · change _ = tK * (tK⁻¹ * laurentToK0 (lpolyNonpos g) * ddt tK)
          rw [ddt_tK, mul_one, mul_inv_cancel_left₀ tK_ne_zero]
    · funext α
      rw [orderedTuple_one_eq α, cechDiff_zero_apply]
      simp only [c0, ↓reduceIte, tup0_ne_tup1.symm]
      rw [rationalForm_one_eq (c tup01), dtForm_sub_smul, ← mul_sub, ← map_sub, lpoly_split g,
        hgc, inv_mul_cancel_left₀ tK_ne_zero]
  have := subQuot_subsingleton_of_eq hle
  exact Module.finrank_zero_of_subsingleton

lemma logHodgePoly_p1 :
    logHodgePoly p1LogPair = 1 - MvPolynomial.X 0 := by
  unfold logHodgePoly
  have hinner : ∀ k p : ℕ,
      (∑ᶠ q : ℕ, if p + q = k then
        ((-1 : ℤ) ^ k * (logHodgeNumber p1LogPair p q : ℤ)) •
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ p * MvPolynomial.X 1 ^ q) else 0) =
      if p ≤ k then
        ((-1 : ℤ) ^ k * (logHodgeNumber p1LogPair p (k - p) : ℤ)) •
          (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ (k - p))
      else 0 := by
    intro k p
    by_cases hpk : p ≤ k
    · simp only [hpk, ↓reduceIte]
      rw [finsum_eq_single _ (k - p)]
      · simp [Nat.add_sub_cancel' hpk]
      · intro q hq
        have hne : p + q ≠ k := by omega
        simp [hne]
    · simp only [hpk, ↓reduceIte]
      refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
      have hne : p + q ≠ k := by omega
      simp [hne]
  simp_rw [hinner]
  have hk_zero : ∀ k : ℕ, 2 ≤ k →
      (∑ᶠ p : ℕ, if p ≤ k then
        ((-1 : ℤ) ^ k * (logHodgeNumber p1LogPair p (k - p) : ℤ)) •
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ p * MvPolynomial.X 1 ^ (k - p))
        else 0) = 0 := by
    intro k hk
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    split_ifs with hpk
    · by_cases hp2 : 2 ≤ p
      · simp [logHodgeNumber_eq_zero_of_two_le_p hp2]
      · by_cases hq2 : 2 ≤ k - p
        · simp [logHodgeNumber_eq_zero_of_two_le_q p hq2]
        · have hp1 : p = 1 := by omega
          have hq1 : k - p = 1 := by omega
          rw [hq1, hp1, logHodgeNumber_one_one]; simp
    · rfl
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2) (by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hk (hk_zero k (not_lt.mp h)))]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hk0 : (∑ᶠ p : ℕ, if p ≤ 0 then
      ((-1 : ℤ) ^ 0 * (logHodgeNumber p1LogPair p (0 - p) : ℤ)) •
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ p * MvPolynomial.X 1 ^ (0 - p))
      else 0) = 1 := by
    rw [finsum_eq_single _ 0]
    · simp [logHodgeNumber_zero_zero]
    · intro p hp; simp [show ¬(p ≤ 0) by omega]
  have hk1 : (∑ᶠ p : ℕ, if p ≤ 1 then
      ((-1 : ℤ) ^ 1 * (logHodgeNumber p1LogPair p (1 - p) : ℤ)) •
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ p * MvPolynomial.X 1 ^ (1 - p))
      else 0) = -MvPolynomial.X 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2) (by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra h
      exact hp (by simp [show ¬(p ≤ 1) by omega]))]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [logHodgeNumber_zero_one, logHodgeNumber_one_zero]
  rw [hk0, hk1, sub_eq_add_neg]

/-! ## Section 6: Hypercohomology, Deligne filtrations, and `mixedHodgePoly p1LogPair = 1 - u v` -/

lemma totAmb_subsingleton_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    Subsingleton (TotAmb p1LogPair k) := by
  refine ⟨fun c₁ c₂ => funext fun p => ?_⟩
  by_cases hp : 2 ≤ (p : ℕ)
  · have := cechAmb_subsingleton_of_two_le_p hp (k - (p : ℕ))
    exact Subsingleton.elim _ _
  · have hq : 2 ≤ k - (p : ℕ) := by omega
    have := cechAmb_subsingleton_of_two_le_q (p : ℕ) hq
    exact Subsingleton.elim _ _

lemma mixedHodgeNumber_eq_zero_of_three_le {k : ℕ} (hk : 3 ≤ k) (p q : ℕ) :
    mixedHodgeNumber p1LogPair k p q = 0 := by
  have := totAmb_subsingleton_of_three_le hk
  unfold mixedHodgeNumber
  exact Module.finrank_zero_of_subsingleton

lemma totDiff_zero_apply_0 (c : TotAmb p1LogPair 0) :
    totDiff p1LogPair 0 c 0 = cechDiff p1LogPair 0 0 (c 0) := by
  unfold totDiff
  rw [LinearMap.pi_apply]
  simp [cechAmbCongr]

lemma totDiff_zero_apply_1 (c : TotAmb p1LogPair 0) :
    totDiff p1LogPair 0 c 1 = dRDiff p1LogPair 0 0 (c 0) := by
  unfold totDiff
  rw [LinearMap.pi_apply]
  simp [cechAmbCongr]

lemma totDiff_one_apply_1 (c : TotAmb p1LogPair 1) :
    totDiff p1LogPair 1 c 1 = cechDiff p1LogPair 1 0 (c 1) - dRDiff p1LogPair 0 1 (c 0) := by
  unfold totDiff
  rw [LinearMap.pi_apply]
  simp [cechAmbCongr, sub_eq_add_neg]

lemma hyperCoh_two_subsingleton : Subsingleton (HyperCoh p1LogPair 2) := by
  classical
  apply subQuot_subsingleton_of_eq
  rintro c ⟨hc, _⟩
  have hc1 : c 1 ∈ logCochains p1LogPair 1 1 := (Submodule.mem_iInf _).mp hc 1
  obtain ⟨g, hgc⟩ := (logForms_one_tup01 (c 1 tup01)).mp ((Submodule.mem_iInf _).mp hc1 tup01)
  let b : TotAmb p1LogPair 1 := fun i => match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => fun α =>
        if α = tup0 then (tK⁻¹ * laurentToK0 (-lpolyPos g)) • dtForm
        else (tK⁻¹ * laurentToK0 (lpolyNonpos g)) • dtForm
  refine ⟨b, (Submodule.mem_iInf _).mpr fun i => ?_, ?_⟩
  · fin_cases i <;> dsimp only
    · change (0 : CechAmb p1LogPair 0 1) ∈ logCochains p1LogPair 0 1
      exact Submodule.zero_mem _
    · refine (Submodule.mem_iInf _).mpr fun α => ?_
      rcases orderedTuple_zero_cases α with rfl | rfl
      · change b 1 tup0 ∈ logForms p1LogPair 1 tup0
        simp only [b, ↓reduceIte]
        refine (logForms_one_tup0 _).mpr ⟨-lpolyPos g, fun n hn => ?_, ?_⟩
        · rw [lpoly_coeff_neg, Finsupp.neg_apply, lpolyPos_apply,
            if_neg (not_lt.mpr (le_of_lt hn)), neg_zero]
        · change _ = tK * (tK⁻¹ * laurentToK0 (-lpolyPos g) * ddt tK)
          rw [ddt_tK, mul_one, mul_inv_cancel_left₀ tK_ne_zero]
      · change b 1 tup1 ∈ logForms p1LogPair 1 tup1
        simp only [b, tup0_ne_tup1.symm, ↓reduceIte]
        refine (logForms_one_tup1 _).mpr ⟨lpolyNonpos g, fun n hn => ?_, ?_⟩
        · simp [lpolyNonpos_apply, not_le.mpr hn]
        · change _ = tK * (tK⁻¹ * laurentToK0 (lpolyNonpos g) * ddt tK)
          rw [ddt_tK, mul_one, mul_inv_cancel_left₀ tK_ne_zero]
  · funext i
    fin_cases i <;> dsimp only
    · have := cechAmb_subsingleton_of_two_le_q 0 (le_refl 2)
      exact Subsingleton.elim _ _
    · change totDiff p1LogPair 1 b 1 = c 1
      rw [totDiff_one_apply_1]
      have hb0 : b 0 = 0 := rfl
      rw [hb0, map_zero, sub_zero]
      funext α
      rw [orderedTuple_one_eq α, cechDiff_zero_apply]
      change (tK⁻¹ * laurentToK0 (lpolyNonpos g)) • dtForm -
        (tK⁻¹ * laurentToK0 (-lpolyPos g)) • dtForm = c 1 tup01
      rw [rationalForm_one_eq (c 1 tup01), dtForm_sub_smul, ← mul_sub, ← map_sub, lpoly_split g,
        hgc, inv_mul_cancel_left₀ tK_ne_zero]
    · have := cechAmb_subsingleton_of_two_le_p (le_refl 2) 0
      exact Subsingleton.elim _ _

lemma mixedHodgeNumber_two (p q : ℕ) : mixedHodgeNumber p1LogPair 2 p q = 0 := by
  have := hyperCoh_two_subsingleton
  unfold mixedHodgeNumber
  exact Module.finrank_zero_of_subsingleton

lemma hyperCoh_zero_equiv :
    ∃ _ : HyperCoh p1LogPair 0 ≃ₗ[ℂ] ℂ,
      (∀ p : ℕ, hodgeFiltration p1LogPair 0 p = if p = 0 then ⊤ else ⊥) ∧
      (∀ m : ℤ, weightFiltration p1LogPair 0 m = if 0 ≤ m then ⊤ else ⊥) := by
  have hB : totLogB p1LogPair 0 = ⊥ := rfl
  let mkConst : ℂ → totLogZ p1LogPair 0 := fun c =>
    ⟨fun i => match i with | ⟨0, _⟩ => fun _ => constForm (algebraMap ℂ K0 c), by
      refine ⟨(Submodule.mem_iInf _).mpr fun i => ?_, ?_⟩
      · fin_cases i; dsimp only
        refine (Submodule.mem_iInf _).mpr fun α => ?_
        rcases orderedTuple_zero_cases α with rfl | rfl
        · exact (logForms_zero_tup0 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
            fun n hn => lpoly_coeff_single_of_ne (by omega),
            by rw [laurentToK0_single, zpow_zero, mul_one]; rfl⟩
        · exact (logForms_zero_tup1 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
            fun n hn => lpoly_coeff_single_of_ne (by omega),
            by rw [laurentToK0_single, zpow_zero, mul_one]; rfl⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        funext i
        fin_cases i <;> dsimp only
        · change totDiff p1LogPair 0 _ 0 = 0
          rw [totDiff_zero_apply_0]
          funext α
          rw [orderedTuple_one_eq α, cechDiff_zero_apply, sub_self]; rfl
        · change totDiff p1LogPair 0 _ 1 = 0
          rw [totDiff_zero_apply_1]
          funext α
          change extDerivLM 0 (constForm (algebraMap ℂ K0 c)) = 0
          rw [extDerivLM_zero_constForm, ddt.map_algebraMap, zero_smul]⟩
  have hz_eq : ∀ z : totLogZ p1LogPair 0, ∃ c : ℂ, z = mkConst c := by
    intro z
    have h0 : z.1 0 ∈ logCochains p1LogPair 0 0 := (Submodule.mem_iInf _).mp z.2.1 0
    obtain ⟨g₀, hg₀_s, hg₀_e⟩ := (logForms_zero_tup0 (z.1 0 tup0)).mp
      ((Submodule.mem_iInf _).mp h0 tup0)
    obtain ⟨g₁, hg₁_s, hg₁_e⟩ := (logForms_zero_tup1 (z.1 0 tup1)).mp
      ((Submodule.mem_iInf _).mp h0 tup1)
    have hker0 : z.1 0 tup1 = z.1 0 tup0 := by
      have := congrFun (congrFun (LinearMap.mem_ker.mp z.2.2) 0) tup01
      rw [totDiff_zero_apply_0, cechDiff_zero_apply] at this
      exact sub_eq_zero.mp this
    have hgeq : g₀ = g₁ := laurentToK0_injective (by rw [hg₀_e, hg₁_e, hker0])
    have hconst : g₀ = AddMonoidAlgebra.single (0 : ℤ) (g₀.coeff 0) := by
      apply AddMonoidAlgebra.ext; ext n
      by_cases hn : n = 0
      · simp [hn]
      · rw [lpoly_coeff_single_of_ne (Ne.symm hn)]
        by_cases hlt : n < 0
        · exact hg₀_s n hlt
        · rw [hgeq]; exact hg₁_s n (by omega)
    refine ⟨g₀.coeff 0, Subtype.ext ?_⟩
    funext i α
    fin_cases i
    dsimp only
    have hval : z.1 0 tup0 = constForm (algebraMap ℂ K0 (g₀.coeff 0)) := by
      rw [rationalForm_zero_eq (z.1 0 tup0), ← hg₀_e]
      conv_lhs => rw [hconst, laurentToK0_single, zpow_zero, mul_one]
    rcases orderedTuple_zero_cases α with rfl | rfl
    · exact hval
    · change z.1 0 tup1 = constForm (algebraMap ℂ K0 (g₀.coeff 0))
      rw [hker0]; exact hval
  have hmk_inj : Function.Injective mkConst := by
    intro c₁ c₂ h
    have hv := congrArg (fun z : totLogZ p1LogPair 0 => (z.1 0 tup0) Fin.elim0) h
    change algebraMap ℂ K0 c₁ = algebraMap ℂ K0 c₂ at hv
    exact (algebraMap ℂ K0).injective hv
  let eZ : ℂ ≃ₗ[ℂ] totLogZ p1LogPair 0 :=
    LinearEquiv.ofBijective
      { toFun := mkConst
        map_add' := fun c₁ c₂ => by
          apply Subtype.ext; funext i; fin_cases i; dsimp only; funext α; ext V
          change algebraMap ℂ K0 (c₁ + c₂) = algebraMap ℂ K0 c₁ + algebraMap ℂ K0 c₂
          exact map_add _ _ _
        map_smul' := fun c₁ c₂ => by
          apply Subtype.ext; funext i; fin_cases i; dsimp only; funext α; ext V
          change algebraMap ℂ K0 (c₁ * c₂) = c₁ • algebraMap ℂ K0 c₂
          rw [map_mul, Algebra.smul_def] }
      ⟨hmk_inj, fun z => let ⟨c, hc⟩ := hz_eq z; ⟨c, hc.symm⟩⟩
  let e : HyperCoh p1LogPair 0 ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEqBot _
      (by rw [hB, Submodule.comap_bot, Submodule.ker_subtype])).trans eZ.symm
  refine ⟨e, ?_, ?_⟩
  · intro p
    cases p with
    | zero =>
      simp only [↓reduceIte, eq_top_iff]
      intro x _
      refine Submodule.Quotient.induction_on _ x fun z => ?_
      refine ⟨z, ?_, rfl⟩
      refine ⟨z.2, (Submodule.mem_iInf _).mpr fun i => ?_⟩
      simp
    | succ p' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, eq_bot_iff]
      rintro x ⟨z, hz, rfl⟩
      have h0 : z.1 0 = 0 := by
        have := (Submodule.mem_iInf _).mp hz.2 0
        simpa [Nat.zero_lt_succ] using this
      have hz0 : z = 0 := Subtype.ext (funext fun i => by fin_cases i; exact h0)
      rw [hz0, map_zero]
      exact Submodule.zero_mem _
  · intro m
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte, eq_top_iff]
      intro x _
      refine Submodule.Quotient.induction_on _ x fun z => ?_
      obtain ⟨c, rfl⟩ := hz_eq z
      refine ⟨mkConst c, ⟨(Submodule.mem_iInf _).mpr fun i => ?_, (mkConst c).2.2⟩, rfl⟩
      fin_cases i; dsimp only
      refine (Submodule.mem_iInf _).mpr fun α => ?_
      change constForm (algebraMap ℂ K0 c) ∈ weightForms p1LogPair (m - 0) 0 α
      rw [sub_zero]
      unfold weightForms
      rw [if_neg (not_lt.mpr hm)]
      by_cases hm0 : m = 0
      · rw [if_pos hm0]
        rcases orderedTuple_zero_cases α with rfl | rfl
        · rw [overlap_tup0.1, overlap_tup0.2.1, regularForms_zero_iff]
          exact Subalgebra.algebraMap_mem _ c
        · rw [overlap_tup1.1, overlap_tup1.2.1, regularForms_zero_iff]
          exact Subalgebra.algebraMap_mem _ c
      · rw [if_neg hm0, if_pos (by omega)]
        exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (mkConst c).2.1 0) α
    · simp only [hm, ↓reduceIte, eq_bot_iff]
      rintro x ⟨z, hz, rfl⟩
      have h0 : z.1 0 = 0 := by
        have hw := (Submodule.mem_iInf _).mp hz.1 0
        funext α
        have hwα := (Submodule.mem_iInf _).mp hw α
        change z.1 0 α ∈ weightForms p1LogPair (m - 0) 0 α at hwα
        rw [sub_zero, weightForms, if_pos (not_le.mp hm)] at hwα
        exact hwα
      have hz0 : z = 0 := Subtype.ext (funext fun i => by fin_cases i; exact h0)
      rw [hz0, map_zero]
      exact Submodule.zero_mem _

lemma mixedHodgeNumber_zero (p q : ℕ) :
    mixedHodgeNumber p1LogPair 0 p q = if p = 0 ∧ q = 0 then 1 else 0 := by
  obtain ⟨e, hF, hW⟩ := hyperCoh_zero_equiv
  exact finrank_gr_of_step e (hodgeFiltration p1LogPair 0) (weightFiltration p1LogPair 0) 0 0
    (fun r => by rw [hF r]; simp)
    (fun m => by rw [hW m]; simp) p q

/-- Extract the constant term of `c 1 tup0` for a total 1-cocycle `z ∈ totLogZ p1LogPair 1`. -/
noncomputable def cocycle1Residue (z : totLogZ p1LogPair 1) : ℂ :=
  (Classical.choose ((logForms_one_tup0 (z.1 1 tup0)).mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z.2.1 1) tup0))).coeff 0

/-- The canonical generator `(0, (dt/t, dt/t))` of `ℍ^1(ℙ¹, Ω^•(log D))`. -/
noncomputable def gen1Cochain (c : ℂ) : TotAmb p1LogPair 1 := fun i => match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => fun _ => (algebraMap ℂ K0 c * tK⁻¹) • dtForm

lemma gen1Cochain_mem_totLogZ (c : ℂ) : gen1Cochain c ∈ totLogZ p1LogPair 1 := by
  refine ⟨(Submodule.mem_iInf _).mpr fun i => ?_, ?_⟩
  · fin_cases i <;> dsimp only
    · change (0 : CechAmb p1LogPair 0 1) ∈ logCochains p1LogPair 0 1
      exact Submodule.zero_mem _
    · refine (Submodule.mem_iInf _).mpr fun α => ?_
      have hv : tK * ((algebraMap ℂ K0 c * tK⁻¹) • dtForm) ![ddt] = algebraMap ℂ K0 c := by
        change tK * (algebraMap ℂ K0 c * tK⁻¹ * ddt tK) = _
        rw [ddt_tK, mul_one]; field_simp [tK_ne_zero]
      rcases orderedTuple_zero_cases α with rfl | rfl
      · change (algebraMap ℂ K0 c * tK⁻¹) • dtForm ∈ logForms p1LogPair 1 tup0
        exact (logForms_one_tup0 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
          fun n hn => lpoly_coeff_single_of_ne (by omega),
          by rw [laurentToK0_single, zpow_zero, mul_one, hv]⟩
      · change (algebraMap ℂ K0 c * tK⁻¹) • dtForm ∈ logForms p1LogPair 1 tup1
        exact (logForms_one_tup1 _).mpr ⟨AddMonoidAlgebra.single (0 : ℤ) c,
          fun n hn => lpoly_coeff_single_of_ne (by omega),
          by rw [laurentToK0_single, zpow_zero, mul_one, hv]⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext i
    fin_cases i <;> dsimp only
    · have := cechAmb_subsingleton_of_two_le_q 0 (le_refl 2)
      exact Subsingleton.elim _ _
    · change totDiff p1LogPair 1 (gen1Cochain c) 1 = 0
      rw [totDiff_one_apply_1]
      have h0 : gen1Cochain c 0 = 0 := rfl
      rw [h0, map_zero, sub_zero]
      funext α
      rw [orderedTuple_one_eq α, cechDiff_zero_apply]
      dsimp only [gen1Cochain]; rw [sub_self]; rfl
    · have := cechAmb_subsingleton_of_two_le_p (le_refl 2) 0
      exact Subsingleton.elim _ _

lemma cocycle1_sub_gen1_mem_totLogB (z : totLogZ p1LogPair 1) :
    z.1 - gen1Cochain (cocycle1Residue z) ∈ totLogB p1LogPair 1 := by
  classical
  have hz0 := (Submodule.mem_iInf _).mp z.2.1 0
  have hz1 := (Submodule.mem_iInf _).mp z.2.1 1
  obtain ⟨g, hgz⟩ := (logForms_zero_tup01 (z.1 0 tup01)).mp
    ((Submodule.mem_iInf _).mp hz0 tup01)
  set c0 := Classical.choose ((logForms_one_tup0 (z.1 1 tup0)).mp
    ((Submodule.mem_iInf _).mp hz1 tup0))
  have hc0 := Classical.choose_spec ((logForms_one_tup0 (z.1 1 tup0)).mp
    ((Submodule.mem_iInf _).mp hz1 tup0))
  obtain ⟨c1, hc1_s, hc1_e⟩ := (logForms_one_tup1 (z.1 1 tup1)).mp
    ((Submodule.mem_iInf _).mp hz1 tup1)
  have hker : c1 - c0 = eulerDeriv g := by
    apply laurentToK0_injective
    rw [map_sub, hc1_e, hc0.2, ← tK_mul_ddt_laurent, hgz]
    have hD1 := congrFun (congrFun (LinearMap.mem_ker.mp z.2.2) 1) tup01
    rw [totDiff_one_apply_1, Pi.sub_apply, cechDiff_zero_apply] at hD1
    have hD1' : (z.1 1 tup1 - z.1 1 tup0) ![ddt] =
        (extDerivLM 0 (z.1 0 tup01)) ![ddt] := by
      have := sub_eq_zero.mp hD1
      exact congrArg (fun ω : RationalForm K0 1 => ω ![ddt]) this
    rw [extDerivLM_zero_apply] at hD1'
    change z.1 1 tup1 ![ddt] - z.1 1 tup0 ![ddt] = ddt (z.1 0 tup01 Fin.elim0) * ddt tK at hD1'
    rw [ddt_tK, mul_one] at hD1'
    rw [← mul_sub, hD1']
  have hres_eq : c1.coeff 0 = c0.coeff 0 := by
    have := congrArg (fun f : LPoly => f.coeff 0) hker
    rw [lpoly_coeff_sub, Finsupp.sub_apply, eulerDeriv_apply, Int.cast_zero, zero_mul] at this
    exact sub_eq_zero.mp this
  let f0 : LPoly := -lpolyPos g
  let f1 : LPoly := lpolyNonpos g
  let b : TotAmb p1LogPair 0 := fun i => match i with
    | ⟨0, _⟩ => fun α =>
        if α = tup0 then constForm (laurentToK0 f0) else constForm (laurentToK0 f1)
  refine ⟨b, (Submodule.mem_iInf _).mpr fun i => ?_, ?_⟩
  · fin_cases i; dsimp only
    refine (Submodule.mem_iInf _).mpr fun α => ?_
    rcases orderedTuple_zero_cases α with rfl | rfl
    · change b 0 tup0 ∈ logForms p1LogPair 0 tup0
      simp only [b, ↓reduceIte]
      refine (logForms_zero_tup0 _).mpr ⟨f0, fun n hn => ?_, rfl⟩
      dsimp only [f0]
      rw [lpoly_coeff_neg, Finsupp.neg_apply, lpolyPos_apply,
        if_neg (not_lt.mpr (le_of_lt hn)), neg_zero]
    · change b 0 tup1 ∈ logForms p1LogPair 0 tup1
      simp only [b, tup0_ne_tup1.symm, ↓reduceIte]
      refine (logForms_zero_tup1 _).mpr ⟨f1, fun n hn => ?_, rfl⟩
      simp [f1, lpolyNonpos_apply, not_le.mpr hn]
  · funext i
    fin_cases i <;> dsimp only
    · change totDiff p1LogPair 0 b 0 = z.1 0 - gen1Cochain (cocycle1Residue z) 0
      rw [totDiff_zero_apply_0]
      funext α
      rw [orderedTuple_one_eq α, cechDiff_zero_apply]
      let z0 : RationalForm K0 0 := z.1 0 tup01
      change constForm (laurentToK0 f1) - constForm (laurentToK0 f0) = z0 - 0
      rw [sub_zero, constForm_sub, ← map_sub, lpoly_split g]
      have hz0eq : laurentToK0 g = z0 Fin.elim0 := hgz
      rw [hz0eq, ← rationalForm_zero_eq]
    · change totDiff p1LogPair 0 b 1 = z.1 1 - gen1Cochain (cocycle1Residue z) 1
      rw [totDiff_zero_apply_1]
      funext α
      rcases orderedTuple_zero_cases α with rfl | rfl
      · let z10 : RationalForm K0 1 := z.1 1 tup0
        change extDerivLM 0 (constForm (laurentToK0 f0)) =
          z10 - (algebraMap ℂ K0 (c0.coeff 0) * tK⁻¹) • dtForm
        rw [extDerivLM_zero_constForm, rationalForm_one_eq z10, dtForm_sub_smul]
        congr 1
        apply mul_left_cancel₀ tK_ne_zero
        rw [tK_mul_ddt_laurent, mul_sub, ← hc0.2]
        have hmul : tK * (algebraMap ℂ K0 (c0.coeff 0) * tK⁻¹) =
            laurentToK0 (AddMonoidAlgebra.single (0 : ℤ) (c0.coeff 0)) := by
          rw [laurentToK0_single, zpow_zero, mul_one]; field_simp [tK_ne_zero]
        rw [hmul, ← map_sub]
        congr 1
        apply AddMonoidAlgebra.ext; ext n
        have hn := congrArg (fun f : LPoly => f.coeff n) hker
        simp only [lpoly_coeff_sub, lpoly_coeff_neg, Finsupp.sub_apply, eulerDeriv_apply, f0,
          Finsupp.neg_apply, lpolyPos_apply] at hn ⊢
        by_cases hpos : 0 < n
        · simp only [hpos, ↓reduceIte, mul_neg]
          rw [hc1_s n hpos, zero_sub] at hn
          rw [lpoly_coeff_single_of_ne (by omega), sub_zero]
          change -((n : ℂ) * g.coeff n) = c0.coeff n
          linear_combination hn
        · simp only [hpos, ↓reduceIte, neg_zero, mul_zero]
          by_cases h0 : n = 0
          · subst h0
            rw [lpoly_coeff_single, if_pos rfl]
            change 0 = c0.coeff 0 - c0.coeff 0
            exact (sub_self _).symm
          · rw [lpoly_coeff_single_of_ne (Ne.symm h0), sub_zero]
            change 0 = c0.coeff n
            exact (hc0.1 n (by omega)).symm
      · let z11 : RationalForm K0 1 := z.1 1 tup1
        change extDerivLM 0 (constForm (laurentToK0 f1)) =
          z11 - (algebraMap ℂ K0 (c0.coeff 0) * tK⁻¹) • dtForm
        rw [extDerivLM_zero_constForm, rationalForm_one_eq z11, dtForm_sub_smul]
        congr 1
        apply mul_left_cancel₀ tK_ne_zero
        rw [tK_mul_ddt_laurent, mul_sub, ← hc1_e]
        have hmul : tK * (algebraMap ℂ K0 (c0.coeff 0) * tK⁻¹) =
            laurentToK0 (AddMonoidAlgebra.single (0 : ℤ) (c0.coeff 0)) := by
          rw [laurentToK0_single, zpow_zero, mul_one]; field_simp [tK_ne_zero]
        rw [hmul, ← map_sub]
        congr 1
        apply AddMonoidAlgebra.ext; ext n
        have hn := congrArg (fun f : LPoly => f.coeff n) hker
        simp only [lpoly_coeff_sub, Finsupp.sub_apply, eulerDeriv_apply, f1,
          lpolyNonpos_apply] at hn ⊢
        by_cases hle : n ≤ 0
        · simp only [hle, ↓reduceIte]
          by_cases h0 : n = 0
          · subst h0
            rw [lpoly_coeff_single, if_pos rfl, hres_eq, sub_self, Int.cast_zero, zero_mul]
          · have hc0n : c0.coeff n = 0 := hc0.1 n (by omega)
            rw [hc0n, sub_zero] at hn
            rw [lpoly_coeff_single_of_ne (Ne.symm h0), sub_zero, hn]
        · simp only [hle, ↓reduceIte, mul_zero]
          rw [hc1_s n (not_le.mp hle), lpoly_coeff_single_of_ne (by omega), sub_zero]

lemma cocycle1Residue_eq_zero_of_mem_B (z : totLogZ p1LogPair 1)
    (hz : z.1 ∈ totLogB p1LogPair 1) : cocycle1Residue z = 0 := by
  obtain ⟨b, hb, hbz⟩ := hz
  have hb0 := (Submodule.mem_iInf _).mp hb 0
  obtain ⟨f0, hf0_s, hf0_e⟩ := (logForms_zero_tup0 (b 0 tup0)).mp
    ((Submodule.mem_iInf _).mp hb0 tup0)
  set c0 := Classical.choose ((logForms_one_tup0 (z.1 1 tup0)).mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z.2.1 1) tup0))
  have hc0 := Classical.choose_spec ((logForms_one_tup0 (z.1 1 tup0)).mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z.2.1 1) tup0))
  have heq : laurentToK0 c0 = laurentToK0 (eulerDeriv f0) := by
    rw [hc0.2, ← tK_mul_ddt_laurent, hf0_e]
    have h1 := congrFun (congrFun hbz 1) tup0
    rw [totDiff_zero_apply_1] at h1
    have h2 : z.1 1 tup0 = extDerivLM 0 (b 0 tup0) := h1.symm
    rw [h2, extDerivLM_zero_apply]
    change tK * (ddt (b 0 tup0 Fin.elim0) * ddt tK) = _
    rw [ddt_tK, mul_one]
  have := congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
  simpa [cocycle1Residue, eulerDeriv_apply] using this

lemma hyperCoh_one_equiv :
    ∃ _ : HyperCoh p1LogPair 1 ≃ₗ[ℂ] ℂ,
      (∀ p : ℕ, hodgeFiltration p1LogPair 1 p = if p ≤ 1 then ⊤ else ⊥) ∧
      (∀ m : ℤ, weightFiltration p1LogPair 1 m = if 2 ≤ m then ⊤ else ⊥) := by
  let resZ : totLogZ p1LogPair 1 →ₗ[ℂ] ℂ :=
    { toFun := cocycle1Residue
      map_add' := fun z₁ z₂ => by
        unfold cocycle1Residue
        set g₁ := Classical.choose ((logForms_one_tup0 (z₁.1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z₁.2.1 1) tup0))
        set g₂ := Classical.choose ((logForms_one_tup0 (z₂.1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z₂.2.1 1) tup0))
        set g₃ := Classical.choose ((logForms_one_tup0 ((z₁ + z₂).1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (z₁ + z₂).2.1 1) tup0))
        have h1 := (Classical.choose_spec ((logForms_one_tup0 (z₁.1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z₁.2.1 1) tup0))).2
        have h2 := (Classical.choose_spec ((logForms_one_tup0 (z₂.1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z₂.2.1 1) tup0))).2
        have h3 := (Classical.choose_spec ((logForms_one_tup0 ((z₁ + z₂).1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (z₁ + z₂).2.1 1) tup0))).2
        have heq : laurentToK0 g₃ = laurentToK0 (g₁ + g₂) := by
          rw [map_add, h1, h2, h3]; exact mul_add tK _ _
        exact congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
      map_smul' := fun c z => by
        unfold cocycle1Residue
        set g := Classical.choose ((logForms_one_tup0 (z.1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z.2.1 1) tup0))
        set gc := Classical.choose ((logForms_one_tup0 ((c • z).1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (c • z).2.1 1) tup0))
        have h1 := (Classical.choose_spec ((logForms_one_tup0 (z.1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z.2.1 1) tup0))).2
        have h2 := (Classical.choose_spec ((logForms_one_tup0 ((c • z).1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (c • z).2.1 1) tup0))).2
        have heq : laurentToK0 gc = laurentToK0 (c • g) := by
          rw [map_smul, h1, h2, Algebra.smul_def]
          change tK * (c • (z.1 1 tup0) ![ddt]) = algebraMap ℂ K0 c * (tK * (z.1 1 tup0) ![ddt])
          rw [Algebra.smul_def]; ring
        exact congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq) }
  let resQ : HyperCoh p1LogPair 1 →ₗ[ℂ] ℂ :=
    Submodule.liftQ _ resZ (fun z hz => cocycle1Residue_eq_zero_of_mem_B z hz)
  have hgen_res : ∀ c : ℂ, cocycle1Residue ⟨gen1Cochain c, gen1Cochain_mem_totLogZ c⟩ = c := by
    intro c
    unfold cocycle1Residue
    have hmem1 : gen1Cochain c 1 tup0 ∈ logForms p1LogPair 1 tup0 :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp (gen1Cochain_mem_totLogZ c).1 1) tup0
    set g := Classical.choose ((logForms_one_tup0 (gen1Cochain c 1 tup0)).mp hmem1)
    have hg := Classical.choose_spec ((logForms_one_tup0 (gen1Cochain c 1 tup0)).mp hmem1)
    have heq : laurentToK0 g = laurentToK0 (AddMonoidAlgebra.single (0 : ℤ) c) := by
      rw [hg.2, laurentToK0_single, zpow_zero, mul_one]
      change tK * (algebraMap ℂ K0 c * tK⁻¹ * ddt tK) = _
      rw [ddt_tK, mul_one]; field_simp [tK_ne_zero]
    have hc0 := congrArg (fun f : LPoly => f.coeff 0) (laurentToK0_injective heq)
    change g.coeff 0 = c
    rwa [lpoly_coeff_single, if_pos rfl] at hc0
  have hmk_eq : ∀ z : totLogZ p1LogPair 1,
      hyperCohMk p1LogPair 1 z =
        hyperCohMk p1LogPair 1 ⟨gen1Cochain (cocycle1Residue z),
          gen1Cochain_mem_totLogZ (cocycle1Residue z)⟩ := by
    intro z
    change Submodule.Quotient.mk z = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    exact cocycle1_sub_gen1_mem_totLogB z
  have hbij : Function.Bijective resQ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      refine Submodule.Quotient.induction_on _ x (fun z₁ => ?_) hxy
      refine Submodule.Quotient.induction_on _ y (fun z₂ => ?_)
      intro h
      have hres : cocycle1Residue z₁ = cocycle1Residue z₂ := h
      change hyperCohMk p1LogPair 1 z₁ = hyperCohMk p1LogPair 1 z₂
      rw [hmk_eq z₁, hmk_eq z₂, hres]
    · intro c
      exact ⟨hyperCohMk p1LogPair 1 ⟨gen1Cochain c, gen1Cochain_mem_totLogZ c⟩, hgen_res c⟩
  let e : HyperCoh p1LogPair 1 ≃ₗ[ℂ] ℂ := LinearEquiv.ofBijective resQ hbij
  refine ⟨e, ?_, ?_⟩
  · intro p
    by_cases hp : p ≤ 1
    · simp only [hp, ↓reduceIte, eq_top_iff]
      intro x _
      refine Submodule.Quotient.induction_on _ x fun z => ?_
      change hyperCohMk p1LogPair 1 z ∈ _
      rw [hmk_eq z]
      refine ⟨⟨gen1Cochain (cocycle1Residue z), gen1Cochain_mem_totLogZ _⟩, ?_, rfl⟩
      refine ⟨gen1Cochain_mem_totLogZ _, (Submodule.mem_iInf _).mpr fun i => ?_⟩
      fin_cases i <;> dsimp only
      · split_ifs with h0
        · rw [LinearMap.mem_ker]; rfl
        · exact Submodule.mem_top
      · rw [if_neg (by omega)]; exact Submodule.mem_top
    · simp only [hp, ↓reduceIte, eq_bot_iff]
      rintro x ⟨z, hz, rfl⟩
      have h0 : z.1 0 = 0 := by
        have := (Submodule.mem_iInf _).mp hz.2 0
        simpa [show (0 : ℕ) < p by omega] using this
      have h1 : z.1 1 = 0 := by
        have := (Submodule.mem_iInf _).mp hz.2 1
        simpa [show (1 : ℕ) < p by omega] using this
      have hz0 : z = 0 := Subtype.ext (funext fun i => by fin_cases i; exacts [h0, h1])
      rw [hz0, map_zero]
      exact Submodule.zero_mem _
  · intro m
    by_cases hm : 2 ≤ m
    · simp only [hm, ↓reduceIte, eq_top_iff]
      intro x _
      refine Submodule.Quotient.induction_on _ x fun z => ?_
      change hyperCohMk p1LogPair 1 z ∈ _
      rw [hmk_eq z]
      refine ⟨⟨gen1Cochain (cocycle1Residue z), gen1Cochain_mem_totLogZ _⟩, ?_, rfl⟩
      refine ⟨(Submodule.mem_iInf _).mpr fun i => ?_, (gen1Cochain_mem_totLogZ _).2⟩
      fin_cases i <;> dsimp only
      · change (0 : CechAmb p1LogPair 0 1) ∈ weightCochains p1LogPair (m - 1) 0 1
        exact Submodule.zero_mem _
      · refine (Submodule.mem_iInf _).mpr fun α => ?_
        change gen1Cochain (cocycle1Residue z) 1 α ∈ weightForms p1LogPair (m - 1) 1 α
        unfold weightForms
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact (Submodule.mem_iInf _).mp
          ((Submodule.mem_iInf _).mp (gen1Cochain_mem_totLogZ (cocycle1Residue z)).1 1) α
    · simp only [hm, ↓reduceIte, eq_bot_iff]
      rintro x ⟨z, hz, rfl⟩
      have hres0 : cocycle1Residue z = 0 := by
        have hw1 := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz.1 1) tup0
        change z.1 1 tup0 ∈ weightForms p1LogPair (m - 1) 1 tup0 at hw1
        unfold weightForms at hw1
        set c0 := Classical.choose ((logForms_one_tup0 (z.1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z.2.1 1) tup0))
        have hc0 := Classical.choose_spec ((logForms_one_tup0 (z.1 1 tup0)).mp
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp z.2.1 1) tup0))
        by_cases hlt : m - 1 < 0
        · rw [if_pos hlt] at hw1
          have hz1 : z.1 1 tup0 = 0 := hw1
          have hlc0 : laurentToK0 c0 = 0 := by
            rw [hc0.2, hz1]; change tK * 0 = 0; exact mul_zero tK
          have hc00 : c0 = 0 := laurentToK0_injective (by rwa [map_zero])
          simpa [cocycle1Residue] using congrArg (fun f : LPoly => f.coeff 0) hc00
        · have hm1 : m - 1 = 0 := by omega
          rw [if_neg hlt, if_pos hm1, overlap_tup0.1, overlap_tup0.2.1,
            regularForms_one_X0_iff] at hw1
          obtain ⟨g, hg, hge⟩ := hw1
          have hc0g : c0 = g := laurentToK0_injective (by rw [hc0.2, hge])
          change c0.coeff 0 = 0
          rw [hc0g]; exact hg 0 (le_refl 0)
      rw [hmk_eq z, hres0]
      have hgen0 : gen1Cochain 0 = 0 := by
        funext i
        fin_cases i <;> dsimp only
        · rfl
        · funext α; change (algebraMap ℂ K0 0 * tK⁻¹) • dtForm = 0; simp
      have hz0 : (⟨gen1Cochain 0, gen1Cochain_mem_totLogZ 0⟩ : totLogZ p1LogPair 1) = 0 :=
        Subtype.ext hgen0
      rw [hz0, map_zero]
      exact Submodule.zero_mem _

lemma mixedHodgeNumber_one (p q : ℕ) :
    mixedHodgeNumber p1LogPair 1 p q = if p = 1 ∧ q = 1 then 1 else 0 := by
  obtain ⟨e, hF, hW⟩ := hyperCoh_one_equiv
  exact finrank_gr_of_step e (hodgeFiltration p1LogPair 1) (weightFiltration p1LogPair 1) 1 1
    hF (fun m => by rw [hW m]; norm_num) p q

lemma mixedHodgePoly_p1 :
    mixedHodgePoly p1LogPair = 1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
  unfold mixedHodgePoly
  have hk_zero : ∀ k : ℕ, 2 ≤ k →
      (∑ᶠ p : ℕ, ∑ᶠ q : ℕ,
        ((-1 : ℤ) ^ k * (mixedHodgeNumber p1LogPair k p q : ℤ)) •
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ p * MvPolynomial.X 1 ^ q)) = 0 := by
    intro k hk
    refine finsum_eq_zero_of_forall_eq_zero fun p =>
      finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_cases hk2 : k = 2
    · subst hk2; simp [mixedHodgeNumber_two]
    · rw [mixedHodgeNumber_eq_zero_of_three_le (k := k) (by omega)]; simp
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2) (by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hk (hk_zero k (not_lt.mp h)))]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hk0 : (∑ᶠ p : ℕ, ∑ᶠ q : ℕ,
      ((-1 : ℤ) ^ 0 * (mixedHodgeNumber p1LogPair 0 p q : ℤ)) •
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ p * MvPolynomial.X 1 ^ q)) = 1 := by
    rw [finsum_eq_single _ 0]
    · rw [finsum_eq_single _ 0]
      · simp [mixedHodgeNumber_zero]
      · intro q hq; simp [mixedHodgeNumber_zero, hq]
    · intro p hp
      exact finsum_eq_zero_of_forall_eq_zero fun q => by simp [mixedHodgeNumber_zero, hp]
  have hk1 : (∑ᶠ p : ℕ, ∑ᶠ q : ℕ,
      ((-1 : ℤ) ^ 1 * (mixedHodgeNumber p1LogPair 1 p q : ℤ)) •
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ p * MvPolynomial.X 1 ^ q)) =
      -(MvPolynomial.X 0 * MvPolynomial.X 1) := by
    rw [finsum_eq_single _ 1]
    · rw [finsum_eq_single _ 1]
      · simp [mixedHodgeNumber_one]
      · intro q hq; simp [mixedHodgeNumber_one, hq]
    · intro p hp
      exact finsum_eq_zero_of_forall_eq_zero fun q => by simp [mixedHodgeNumber_one, hp]
  rw [hk0, hk1, sub_eq_add_neg]

end OMA.P_mo_131433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131433.main) := by
  intro h
  have hp1 := h OMA.P_mo_131433.p1LogPair
  rw [OMA.P_mo_131433.mixedHodgePoly_p1, OMA.P_mo_131433.logHodgePoly_p1] at hp1
  have heval := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) hp1
  simp at heval
