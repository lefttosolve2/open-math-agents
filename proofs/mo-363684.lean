import OMAStatements.S_mo_363684

/-!
# Disproof of MO 363684

Source: https://mathoverflow.net/questions/363684

We refute the conjectured equality `m = mult_Z(X_0)` in general using the irreducible reduced
complex affine surface `X = {y² - t² x = 0} ⊆ ℂ² × ℂ` (a Whitney umbrella obtained by replacing
`t` with `t²` in the motivating family `y² - t x = 0`), with flat projection `π(x, y, t) = t`.

1. **Variety and flatness**: `A₀ = ℂ[x, y, t] / (y² - t² x) ≅ AdjoinRoot (Y² - t² x)` over
   `ℂ[t][x]` is free of rank 2 over `ℂ[t][x]` and hence free (therefore flat) over `ℂ[t]`. The
   normalization homomorphism `A₀ → ℂ[t][u]` (`x ↦ u²`, `y ↦ t u`, `t ↦ t`) is injective by
   `u`-degree parity, so `A₀` is an integral domain and `I₀ = (y² - t² x)` is prime.
2. **Unique special fiber component**: `P₀ = (ȳ, t̄) = ker(A₀ → ℂ[x])` is the unique minimal prime
   over `(t̄)` in `A₀`. Its zero locus `Z = {(x₀, 0, 0) : x₀ ∈ ℂ}` is smooth everywhere
   (`dim_ℂ T_p Z = 1 = ringKrullDim (ℂ[x, y, t] / (y, t))`).
3. **Algebraic multiplicity is 2**: Localizing `A₀ / (t̄)` at `P₀` yields an explicit
   `(A₀)_{P₀}`-linear isomorphism `(A₀)_{P₀} / (t̄) ≃ₗ DualNumber ℂ(x)`, giving
   `fiberMultiplicity I₀ P₀ = length_{(A₀)_{P₀}}((A₀)_{P₀} / (t̄)) = 1 + 1 = 2`.
4. **Analytic degree is 1**: For any Zariski-open `D(h) ⊆ Z` (`h ∉ (y, t)`), choose `x₀ ∈ ℂ \ {0}`
   with `h(x₀, 0, 0) ≠ 0` and `c ∈ ℂ` with `c² = x₀`. The smooth orthogonal holomorphic disk
   `γ(z) = (x₀, c z, z)` lies in `X`, maps `Δ` into `ℂ² × Δ`, passes through `p = (x₀, 0, 0)` at
   `z = 0`, meets `X_0` only at `z = 0`, is transversal to `Z` at `p`, and projects via
   `π ∘ γ = id`, so `analyticOrderAt (π ∘ γ) 0 = 1 ≠ 2`.
-/

namespace OMA.Mo363684Disproof

open OMA.S_mo_363684
open scoped Polynomial

/-- The defining polynomial `y² - t² x` in `ℂ[x, y, t]` (`x = X 0`, `y = X 1`, `t = X 2`). -/
private noncomputable def f₀ : Poly 2 :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0

/-- The principal ideal `(y² - t² x) ⊆ ℂ[x, y, t]`. -/
private noncomputable def I₀ : Ideal (Poly 2) :=
  Ideal.span {f₀}

private abbrev A₀ := Poly 2 ⧸ I₀
private abbrev Rt := Polynomial ℂ
private abbrev Rxt := Polynomial Rt

/-- Constant inclusion `ℂ →+* (ℂ[t][x])[y]`. -/
private noncomputable def constToPolyY : ℂ →+* Polynomial Rxt :=
  (Polynomial.C (R := Rxt)).comp ((Polynomial.C (R := Rt)).comp (Polynomial.C (R := ℂ)))

/-- Forward isomorphism `ℂ[x, y, t] →+* (ℂ[t][x])[y]`. -/
private noncomputable def toPolyY : Poly 2 →+* Polynomial Rxt :=
  @MvPolynomial.eval₂Hom ℂ (Polynomial Rxt) (Fin 3) _ _ constToPolyY
    ![Polynomial.C Polynomial.X, Polynomial.X, Polynomial.C (Polynomial.C Polynomial.X)]

/-- Inner evaluation `ℂ[t] →+* ℂ[x, y, t]` sending `t ↦ X 2`. -/
private noncomputable def fromRt : Rt →+* Poly 2 :=
  (Polynomial.aeval (MvPolynomial.X (2 : Fin 3) : Poly 2)).toRingHom

/-- Middle evaluation `ℂ[t][x] →+* ℂ[x, y, t]` sending `x ↦ X 0`, `t ↦ X 2`. -/
private noncomputable def fromRxt : Rxt →+* Poly 2 :=
  Polynomial.eval₂RingHom fromRt (MvPolynomial.X 0)

/-- Inverse isomorphism `(ℂ[t][x])[y] →+* ℂ[x, y, t]`. -/
private noncomputable def fromPolyY : Polynomial Rxt →+* Poly 2 :=
  Polynomial.eval₂RingHom fromRxt (MvPolynomial.X 1)

private lemma toPolyY_C (a : ℂ) :
    toPolyY (MvPolynomial.C a) = Polynomial.C (Polynomial.C (Polynomial.C a)) := by
  rw [toPolyY, MvPolynomial.eval₂Hom_C]
  rfl

private lemma toPolyY_X0 : toPolyY (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  rw [toPolyY, MvPolynomial.eval₂Hom_X']
  rfl

private lemma toPolyY_X1 : toPolyY (MvPolynomial.X 1) = Polynomial.X := by
  rw [toPolyY, MvPolynomial.eval₂Hom_X']
  rfl

private lemma toPolyY_X2 :
    toPolyY (MvPolynomial.X 2) = Polynomial.C (Polynomial.C Polynomial.X) := by
  rw [toPolyY, MvPolynomial.eval₂Hom_X']
  rfl

private lemma fromRt_C (a : ℂ) : fromRt (Polynomial.C a) = MvPolynomial.C a := by
  change Polynomial.aeval (MvPolynomial.X (2 : Fin 3) : Poly 2) (Polynomial.C a) = _
  rw [Polynomial.aeval_C]
  rfl

private lemma fromRt_X : fromRt Polynomial.X = MvPolynomial.X 2 := by
  change Polynomial.aeval (MvPolynomial.X (2 : Fin 3) : Poly 2) Polynomial.X = _
  exact Polynomial.aeval_X _

private lemma fromRxt_C (p : Rt) : fromRxt (Polynomial.C p) = fromRt p :=
  Polynomial.eval₂_C fromRt (MvPolynomial.X 0)

private lemma fromRxt_X : fromRxt Polynomial.X = MvPolynomial.X 0 :=
  Polynomial.eval₂_X fromRt (MvPolynomial.X 0)

private lemma fromPolyY_C (p : Rxt) : fromPolyY (Polynomial.C p) = fromRxt p :=
  Polynomial.eval₂_C fromRxt (MvPolynomial.X 1)

private lemma fromPolyY_X : fromPolyY Polynomial.X = MvPolynomial.X 1 :=
  Polynomial.eval₂_X fromRxt (MvPolynomial.X 1)

private lemma fromPolyY_toPolyY_X (i : Fin 3) :
    fromPolyY (toPolyY (MvPolynomial.X i)) = MvPolynomial.X i := by
  fin_cases i
  · dsimp only
    change fromPolyY (toPolyY (MvPolynomial.X 0)) = MvPolynomial.X 0
    rw [toPolyY_X0, fromPolyY_C, fromRxt_X]
  · dsimp only
    change fromPolyY (toPolyY (MvPolynomial.X 1)) = MvPolynomial.X 1
    rw [toPolyY_X1, fromPolyY_X]
  · dsimp only
    change fromPolyY (toPolyY (MvPolynomial.X 2)) = MvPolynomial.X 2
    rw [toPolyY_X2, fromPolyY_C, fromRxt_C, fromRt_X]

private lemma fromPolyY_toPolyY (g : Poly 2) : fromPolyY (toPolyY g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [toPolyY_C, fromPolyY_C, fromRxt_C, fromRt_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, fromPolyY_toPolyY_X]

private lemma toPolyY_fromRt (p : Rt) :
    toPolyY (fromRt p) = Polynomial.C (Polynomial.C p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    change toPolyY (Polynomial.aeval (MvPolynomial.X (2 : Fin 3) : Poly 2)
      (Polynomial.monomial n a)) = _
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    change toPolyY (MvPolynomial.C a) * toPolyY (MvPolynomial.X 2) ^ n = _
    rw [toPolyY_C, toPolyY_X2, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, map_mul, map_pow]

private lemma toPolyY_fromRxt (p : Rxt) :
    toPolyY (fromRxt p) = Polynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    rw [fromRxt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
      toPolyY_fromRt, toPolyY_X0, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]

private lemma toPolyY_fromPolyY (p : Polynomial Rxt) : toPolyY (fromPolyY p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    rw [fromPolyY, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
      toPolyY_fromRxt, toPolyY_X1, Polynomial.C_mul_X_pow_eq_monomial]

/-- The image `Y² - C (t² x)` of `f₀` in `(ℂ[t][x])[y]`. -/
private noncomputable def m₀ : Polynomial Rxt :=
  Polynomial.X ^ 2 - Polynomial.C (Polynomial.C (Polynomial.X ^ 2) * Polynomial.X)

private lemma toPolyY_f₀ : toPolyY f₀ = m₀ := by
  change toPolyY (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0) = m₀
  rw [map_sub, map_mul, map_pow, map_pow, toPolyY_X0, toPolyY_X1, toPolyY_X2,
    m₀, map_mul, map_pow, map_pow]

private lemma m₀_monic : m₀.Monic :=
  Polynomial.monic_X_pow_sub_C
    (Polynomial.C (Polynomial.X ^ 2 : Rt) * (Polynomial.X : Rxt)) (by norm_num)

private lemma m₀_natDegree : m₀.natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

/-- Forward map `A₀ →+* AdjoinRoot m₀`. -/
private noncomputable def toAdjoin : A₀ →+* AdjoinRoot m₀ :=
  Ideal.Quotient.lift I₀ ((AdjoinRoot.mk m₀).comp toPolyY) (fun g hg => by
    rw [I₀, Ideal.mem_span_singleton] at hg
    rcases hg with ⟨q, rfl⟩
    rw [RingHom.comp_apply, map_mul, map_mul, toPolyY_f₀, AdjoinRoot.mk_self, zero_mul])

/-- Inverse map `AdjoinRoot m₀ →+* A₀` via `AdjoinRoot.lift`. -/
private noncomputable def fromAdjoin : AdjoinRoot m₀ →+* A₀ :=
  AdjoinRoot.lift ((Ideal.Quotient.mk I₀).comp fromRxt)
    (Ideal.Quotient.mk I₀ (MvPolynomial.X 1)) (by
      rw [m₀, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have h1 : fromRxt (Polynomial.C (Polynomial.X ^ 2 : Rt) * (Polynomial.X : Rxt)) =
          MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0 := by
        rw [map_mul, fromRxt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
          map_pow, fromRt_X]
      rw [RingHom.comp_apply, h1, ← map_pow, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f₀)))

private lemma fromAdjoin_mk (p : Polynomial Rxt) :
    fromAdjoin (AdjoinRoot.mk m₀ p) = Ideal.Quotient.mk I₀ (fromPolyY p) := by
  rw [fromAdjoin, AdjoinRoot.lift_mk, fromPolyY, Polynomial.coe_eval₂RingHom,
    Polynomial.hom_eval₂]

/-- Ring equivalence `A₀ = ℂ[x, y, t] / (y² - t² x) ≃+* AdjoinRoot m₀`. -/
private noncomputable def eAdjoin : A₀ ≃+* AdjoinRoot m₀ :=
  { toFun := toAdjoin
    invFun := fromAdjoin
    left_inv := fun a => by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      change fromAdjoin (AdjoinRoot.mk m₀ (toPolyY g)) = Ideal.Quotient.mk I₀ g
      rw [fromAdjoin_mk, fromPolyY_toPolyY]
    right_inv := fun z => by
      induction z using AdjoinRoot.induction_on with
      | ih p =>
        rw [fromAdjoin_mk]
        change AdjoinRoot.mk m₀ (toPolyY (fromPolyY p)) = AdjoinRoot.mk m₀ p
        rw [toPolyY_fromPolyY]
    map_mul' := map_mul toAdjoin
    map_add' := map_add toAdjoin }

private lemma eAdjoin_base (p : Rt) :
    eAdjoin (baseRingHom I₀ p) = algebraMap Rt (AdjoinRoot m₀) p := by
  change AdjoinRoot.mk m₀ (toPolyY (fromRt p)) = _
  rw [toPolyY_fromRt]
  rfl

/-- `A₀ ≃ₗ[ℂ[t]] AdjoinRoot m₀` with the `baseRingHom I₀` action on `A₀`. -/
private noncomputable def eAdjoinLinear :
    let _ : Algebra Rt A₀ := (baseRingHom I₀).toAlgebra
    A₀ ≃ₗ[Rt] AdjoinRoot m₀ := by
  letI : Algebra Rt A₀ := (baseRingHom I₀).toAlgebra
  exact
    { toFun := eAdjoin
      invFun := eAdjoin.symm
      left_inv := eAdjoin.left_inv
      right_inv := eAdjoin.right_inv
      map_add' := map_add eAdjoin
      map_smul' := fun p a => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
        exact congr_arg (· * eAdjoin a) (eAdjoin_base p) }

/-- `A₀` is a flat `ℂ[t]`-module (in fact free). -/
private lemma flat_A₀ : IsFlatOverBase I₀ := by
  dsimp only [IsFlatOverBase]
  let _ : Algebra Rt A₀ := (baseRingHom I₀).toAlgebra
  have _ : Module.Free Rxt (AdjoinRoot m₀) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' m₀_monic).basis
  have _ : Module.Free Rt Rxt :=
    Module.Free.of_basis (Polynomial.basisMonomials Rt)
  have _ : Module.Free Rt (AdjoinRoot m₀) :=
    Module.Free.trans (R := Rt) (S := Rxt) (M := AdjoinRoot m₀)
  have _ : Module.Free Rt A₀ :=
    Module.Free.of_equiv eAdjoinLinear.symm
  exact Module.Flat.of_free

/-- Normalization homomorphism `AdjoinRoot m₀ →+* ℂ[t][u]` sending `x ↦ u²`, `y ↦ t u`, `t ↦ t`. -/
private noncomputable def baseSq : Rxt →+* Rxt :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

private lemma coeff_baseSq_even (a : Rxt) (i : ℕ) :
    (baseSq a).coeff (2 * i) = a.coeff i := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n c =>
    rw [baseSq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    rw [← pow_mul, mul_comm 2 n, Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.coeff_monomial]
    by_cases h : n = i
    · subst h; simp [mul_comm]
    · have h2 : n * 2 ≠ 2 * i := by omega
      simp [h, h2]

private lemma coeff_baseSq_odd (a : Rxt) (i : ℕ) :
    (baseSq a).coeff (2 * i + 1) = 0 := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n c =>
    rw [baseSq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    rw [← pow_mul, mul_comm 2 n, Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.coeff_monomial]
    have h2 : n * 2 ≠ 2 * i + 1 := by omega
    simp [h2]

private lemma coeff_baseSq_mul_ut_even (b : Rxt) (i : ℕ) :
    (baseSq b * (Polynomial.C Polynomial.X * Polynomial.X)).coeff (2 * i) = 0 := by
  have h1 :
      baseSq b * (Polynomial.C Polynomial.X * Polynomial.X) =
        Polynomial.C Polynomial.X * (baseSq b * Polynomial.X) := by ring
  rw [h1, Polynomial.coeff_C_mul]
  cases i with
  | zero => simp
  | succ k =>
    have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hk, Polynomial.coeff_mul_X, coeff_baseSq_odd, mul_zero]

private lemma coeff_baseSq_mul_ut_odd (b : Rxt) (i : ℕ) :
    (baseSq b * (Polynomial.C Polynomial.X * Polynomial.X)).coeff (2 * i + 1) =
      Polynomial.X * b.coeff i := by
  have h1 :
      baseSq b * (Polynomial.C Polynomial.X * Polynomial.X) =
        Polynomial.C Polynomial.X * (baseSq b * Polynomial.X) := by ring
  rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, coeff_baseSq_even]

private noncomputable def normHom : AdjoinRoot m₀ →+* Rxt :=
  AdjoinRoot.lift baseSq (Polynomial.C Polynomial.X * Polynomial.X) (by
    rw [m₀, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    have hb : baseSq (Polynomial.C (Polynomial.X ^ 2 : Rt) * (Polynomial.X : Rxt)) =
        Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 := by
      rw [map_mul, baseSq, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [hb, mul_pow, ← Polynomial.C_pow]
    ring)

private lemma normHom_injective : Function.Injective normHom := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    set r : Polynomial Rxt := p %ₘ m₀
    have hmk : AdjoinRoot.mk m₀ p = AdjoinRoot.mk m₀ r := by
      rw [← Polynomial.modByMonic_add_div p m₀]
      simp [r, AdjoinRoot.mk_self]
    have hr_deg : r.degree < m₀.degree :=
      Polynomial.degree_modByMonic_lt p m₀_monic
    have hr_coeff : ∀ k ≥ 2, r.coeff k = 0 := by
      intro k hk
      apply Polynomial.coeff_eq_zero_of_degree_lt
      have hmdeg : m₀.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree m₀_monic.ne_zero, m₀_natDegree]
        rfl
      rw [hmdeg] at hr_deg
      exact lt_of_lt_of_le hr_deg (by exact_mod_cast hk)
    have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
      apply Polynomial.ext
      intro k
      match k with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        rw [hr_coeff (k + 2) (by omega), Polynomial.coeff_add, Polynomial.coeff_C,
          Polynomial.coeff_C_mul_X]
        simp
    set a : Rxt := r.coeff 0
    set b : Rxt := r.coeff 1
    have hz_eq : AdjoinRoot.mk m₀ p =
        AdjoinRoot.of m₀ a + AdjoinRoot.of m₀ b * AdjoinRoot.root m₀ := by
      rw [hmk, hr_eq, map_add, map_mul]
      rfl
    rw [hz_eq] at hz
    have hnorm : normHom (AdjoinRoot.of m₀ a + AdjoinRoot.of m₀ b * AdjoinRoot.root m₀) =
        baseSq a + baseSq b * (Polynomial.C Polynomial.X * Polynomial.X) := by
      simp [normHom]
    rw [hnorm] at hz
    have ha : a = 0 := by
      apply Polynomial.ext
      intro i
      have h := congr_arg (fun q : Rxt => q.coeff (2 * i)) hz
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero, coeff_baseSq_even,
        coeff_baseSq_mul_ut_even, add_zero] at h
      exact h
    have hb : b = 0 := by
      apply Polynomial.ext
      intro i
      have h := congr_arg (fun q : Rxt => q.coeff (2 * i + 1)) hz
      simp only [Polynomial.coeff_add, Polynomial.coeff_zero, coeff_baseSq_odd,
        coeff_baseSq_mul_ut_odd, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
    rw [hz_eq, ha, hb, map_zero, zero_mul, add_zero]

private lemma isPrime_I₀ : I₀.IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  have _ : IsDomain (AdjoinRoot m₀) :=
    Function.Injective.isDomain normHom normHom_injective
  exact eAdjoin.toMulEquiv.isDomain (AdjoinRoot m₀)

/-- Evaluation `(x, y, t) ↦ (x, 0, 0)` from `ℂ[x, y, t]` onto `ℂ[x]`. -/
private noncomputable def evalX : Poly 2 →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]

private lemma evalX_f₀ : evalX f₀ = 0 := by
  simp [evalX, f₀]

private lemma evalX_aeval_X0 (p : Polynomial ℂ) :
    evalX (Polynomial.aeval (MvPolynomial.X 0 : Poly 2) p) = p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    simp [evalX, Polynomial.C_mul_X_pow_eq_monomial]

private lemma evalX_surjective : Function.Surjective evalX :=
  fun p => ⟨Polynomial.aeval (MvPolynomial.X 0 : Poly 2) p, evalX_aeval_X0 p⟩

/-- Induced homomorphism `ψ₀ : A₀ →+* ℂ[x]`. -/
private noncomputable def ψ₀ : A₀ →+* Polynomial ℂ :=
  Ideal.Quotient.lift I₀ evalX (fun g hg => by
    rw [I₀, Ideal.mem_span_singleton] at hg
    rcases hg with ⟨q, rfl⟩
    rw [map_mul, evalX_f₀, zero_mul])

private lemma ψ₀_surjective : Function.Surjective ψ₀ := by
  intro p
  rcases evalX_surjective p with ⟨g, rfl⟩
  exact ⟨Ideal.Quotient.mk I₀ g, rfl⟩

/-- The prime ideal `P₀ = (ȳ, t̄) = ker ψ₀` of `A₀`. -/
private noncomputable def P₀ : Ideal A₀ :=
  RingHom.ker ψ₀

private lemma isPrime_P₀ : P₀.IsPrime :=
  RingHom.ker_isPrime ψ₀

/-- The preimage `Q₀ = P₀.comap (Quotient.mk I₀) = ker evalX = (y, t)` in `ℂ[x, y, t]`. -/
private noncomputable def Q₀ : Ideal (Poly 2) :=
  P₀.comap (Ideal.Quotient.mk I₀)

private lemma Q₀_eq_ker_evalX : Q₀ = RingHom.ker evalX := by
  ext g
  simp [Q₀, P₀, ψ₀]

private lemma Q₀_eq_span : Q₀ = Ideal.span {MvPolynomial.X 1, MvPolynomial.X 2} := by
  apply le_antisymm
  · intro g hg
    rw [Q₀_eq_ker_evalX, RingHom.mem_ker] at hg
    have hsplit : ∀ p : Poly 2,
        p - Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX p) ∈
          Ideal.span {MvPolynomial.X (1 : Fin 3), MvPolynomial.X 2} := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        simp [evalX]
      | add p q hp hq =>
        have : p + q - Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX (p + q)) =
            (p - Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX p)) +
            (q - Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX q)) := by
          simp [map_add]; ring
        rw [this]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        fin_cases i
        · dsimp only
          change p * MvPolynomial.X 0 -
              Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX (p * MvPolynomial.X 0)) ∈ _
          have : p * MvPolynomial.X 0 -
              Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX (p * MvPolynomial.X 0)) =
              (p - Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX p)) *
                MvPolynomial.X 0 := by
            simp [evalX, map_mul]; ring
          rw [this]
          exact Ideal.mul_mem_right _ _ hp
        · dsimp only
          change p * MvPolynomial.X 1 -
              Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX (p * MvPolynomial.X 1)) ∈ _
          have h0 : evalX (p * MvPolynomial.X 1) = 0 := by simp [evalX]
          rw [h0, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · dsimp only
          change p * MvPolynomial.X 2 -
              Polynomial.aeval (MvPolynomial.X 0 : Poly 2) (evalX (p * MvPolynomial.X 2)) ∈ _
          have h0 : evalX (p * MvPolynomial.X 2) = 0 := by simp [evalX]
          rw [h0, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have h := hsplit g
    rw [hg, map_zero, sub_zero] at h
    exact h
  · rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl <;> simp [Q₀_eq_ker_evalX, evalX]

private lemma P₀_le_of_tBar_mem {P' : Ideal A₀} [P'.IsPrime]
    (ht : tBar I₀ ∈ P') : P₀ ≤ P' := by
  intro a ha
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hg : g ∈ Q₀ := ha
  rw [Q₀_eq_span] at hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have hy2 : (Ideal.Quotient.mk I₀ (MvPolynomial.X 1)) ^ 2 ∈ P' := by
        have heq : (Ideal.Quotient.mk I₀ (MvPolynomial.X 1)) ^ 2 =
            (tBar I₀) ^ 2 * Ideal.Quotient.mk I₀ (MvPolynomial.X 0) := by
          change (Ideal.Quotient.mk I₀ (MvPolynomial.X 1)) ^ 2 =
            (Ideal.Quotient.mk I₀ (MvPolynomial.X 2)) ^ 2 *
              Ideal.Quotient.mk I₀ (MvPolynomial.X 0)
          rw [← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq]
          exact Ideal.subset_span (Set.mem_singleton f₀)
        rw [heq, sq]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ht)
      exact (inferInstance : P'.IsPrime).mem_of_pow_mem 2 hy2
    · exact ht
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro r x _ hx
    change Ideal.Quotient.mk I₀ (r * x) ∈ P'
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hx

private lemma P₀_mem_minimalPrimes :
    P₀ ∈ (Ideal.span {tBar I₀}).minimalPrimes := by
  have _ : P₀.IsPrime := isPrime_P₀
  refine ⟨⟨isPrime_P₀, ?_⟩, ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    change ψ₀ (tBar I₀) = 0
    simp [ψ₀, tBar, tPoly, evalX]
  · intro P' ⟨hP', hle⟩ _
    have _ : P'.IsPrime := hP'
    exact P₀_le_of_tBar_mem (hle (Ideal.subset_span rfl))

private lemma unique_minimalPrime {P' : Ideal A₀}
    (hP' : P' ∈ (Ideal.span {tBar I₀}).minimalPrimes) : P' = P₀ := by
  have _ : P₀.IsPrime := isPrime_P₀
  have _ : P'.IsPrime := hP'.1.1
  have hle : P₀ ≤ P' := P₀_le_of_tBar_mem (hP'.1.2 (Ideal.subset_span rfl))
  have hge : P' ≤ P₀ := hP'.2 ⟨isPrime_P₀, P₀_mem_minimalPrimes.1.2⟩ hle
  exact le_antisymm hge hle

/-! ### Algebraic multiplicity `fiberMultiplicity I₀ P₀ = 2` -/

section Multiplicity

private abbrev Kx := FractionRing (Polynomial ℂ)

/-- Length of `Kx` over any ring `S` acting via a surjective ring homomorphism `Ψ : S →+* Kx`. -/
private lemma length_Kx_eq_one {S : Type*} [CommRing S]
    (Ψ : S →+* Kx) (hΨ : Function.Surjective Ψ) :
    @Module.length S Kx _ _ Ψ.toAlgebra.toModule = 1 := by
  let algK : Algebra S Kx := Ψ.toAlgebra
  have hΨ_alg : ∀ r, @algebraMap S Kx _ _ algK r = Ψ r := fun _ => rfl
  have hbt : (⊥ : Submodule S Kx) ≠ ⊤ := by
    intro h
    have h1 : (1 : Kx) ∈ (⊥ : Submodule S Kx) := by rw [h]; trivial
    exact one_ne_zero ((Submodule.mem_bot S).mp h1)
  have _ : IsSimpleOrder (Submodule S Kx) :=
    { exists_pair_ne := ⟨⊥, ⊤, hbt⟩
      eq_bot_or_eq_top := fun N => by
        by_cases hbot : N = ⊥
        · exact Or.inl hbot
        · right
          have hne : ∃ u ∈ N, u ≠ (0 : Kx) := by
            by_contra hall
            push Not at hall
            apply hbot
            rw [eq_bot_iff]
            intro u hu
            exact (Submodule.mem_bot S).mpr (hall u hu)
          rcases hne with ⟨u, hu, hu0⟩
          rw [eq_top_iff]
          intro v _
          obtain ⟨r, hr⟩ := hΨ (v * u⁻¹)
          have hsmul : r • u = v := by
            rw [@Algebra.smul_def S Kx _ _ algK r u, hΨ_alg, hr, mul_assoc,
              inv_mul_cancel₀ hu0, mul_one]
          rw [← hsmul]
          exact N.smul_mem r hu }
  have hsimple : IsSimpleModule S Kx := ⟨⟩
  exact Module.length_eq_one_iff.mpr hsimple

/-- Length of `DualNumber Kx` over any ring `S` acting via `Θ : S →+* DualNumber Kx`
whose first projection `Ψ : S →+* Kx` is surjective. -/
private lemma length_dualNumber_eq_two {S : Type*} [CommRing S]
    (Ψ : S →+* Kx) (hΨ : Function.Surjective Ψ)
    (Θ : S →+* DualNumber Kx) (hfst : ∀ r, TrivSqZeroExt.fst (Θ r) = Ψ r) :
    @Module.length S (DualNumber Kx) _ _ Θ.toAlgebra.toModule = 2 := by
  have hlenK : @Module.length S Kx _ _ Ψ.toAlgebra.toModule = 1 :=
    length_Kx_eq_one Ψ hΨ
  let f : @LinearMap S S _ _ (RingHom.id S) Kx (DualNumber Kx) _ _
      Ψ.toAlgebra.toModule Θ.toAlgebra.toModule :=
    @LinearMap.mk S S _ _ (RingHom.id S) Kx (DualNumber Kx) _ _
      Ψ.toAlgebra.toModule Θ.toAlgebra.toModule
      { toFun := TrivSqZeroExt.inr
        map_add' := TrivSqZeroExt.inr_add Kx }
      (fun r u => by
        change TrivSqZeroExt.inr (Ψ r * u) = Θ r * TrivSqZeroExt.inr u
        apply TrivSqZeroExt.ext
        · simp [TrivSqZeroExt.fst_mul]
        · simp [TrivSqZeroExt.snd_mul, hfst, mul_comm])
  let g : @LinearMap S S _ _ (RingHom.id S) (DualNumber Kx) Kx _ _
      Θ.toAlgebra.toModule Ψ.toAlgebra.toModule :=
    @LinearMap.mk S S _ _ (RingHom.id S) (DualNumber Kx) Kx _ _
      Θ.toAlgebra.toModule Ψ.toAlgebra.toModule
      { toFun := TrivSqZeroExt.fst
        map_add' := map_add (TrivSqZeroExt.fstHom Kx Kx Kx) }
      (fun r d => by
        change TrivSqZeroExt.fst (Θ r * d) = Ψ r * TrivSqZeroExt.fst d
        rw [TrivSqZeroExt.fst_mul, hfst])
  have hf : Function.Injective f := TrivSqZeroExt.inr_injective
  have hg : Function.Surjective g := fun u => ⟨TrivSqZeroExt.inl u, rfl⟩
  have hfg : Function.Exact f g := by
    intro d
    constructor
    · intro hd
      refine ⟨d.snd, ?_⟩
      change TrivSqZeroExt.inr d.snd = d
      have h0 : d.fst = 0 := hd
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq d, h0, TrivSqZeroExt.inl_zero, zero_add]
      simp
    · rintro ⟨u, rfl⟩
      rfl
  rw [@Module.length_eq_add_of_exact S (DualNumber Kx) _ _ Θ.toAlgebra.toModule
    Kx Kx _ _ Ψ.toAlgebra.toModule Ψ.toAlgebra.toModule f g hf hg hfg, hlenK]
  norm_num

/-- Length-2 conclusion from an explicit ring isomorphism `S / J ≅ DualNumber Kx`. -/
private lemma length_quot_eq_two_of_dual_iso {S : Type*} [CommRing S] (J : Ideal S)
    (Ψ : S →+* Kx) (hΨ : Function.Surjective Ψ)
    (Θ : S →+* DualNumber Kx) (hfst : ∀ r, TrivSqZeroExt.fst (Θ r) = Ψ r)
    (Θbar : S ⧸ J →+* DualNumber Kx)
    (hΘbar : ∀ r, Θbar (Ideal.Quotient.mk J r) = Θ r)
    (Ξ : DualNumber Kx →+* S ⧸ J)
    (hΘΞ : ∀ d, Θbar (Ξ d) = d)
    (hΞΘ : ∀ m, Ξ (Θbar m) = m) :
    Module.length S (S ⧸ J) = 2 := by
  let algD : Algebra S (DualNumber Kx) := Θ.toAlgebra
  have hΘ_alg : ∀ r, @algebraMap S (DualNumber Kx) _ _ algD r = Θ r := fun _ => rfl
  let e : @LinearEquiv S S _ _ (RingHom.id S) (RingHom.id S) _ _
      (S ⧸ J) (DualNumber Kx) _ _ _ algD.toModule :=
    { toFun := Θbar
      invFun := Ξ
      left_inv := hΞΘ
      right_inv := hΘΞ
      map_add' := map_add Θbar
      map_smul' := fun r m => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
        rw [RingHom.id_apply, @Algebra.smul_def S (DualNumber Kx) _ _ algD r, hΘ_alg]
        change Θbar (Ideal.Quotient.mk J (r * x)) = Θ r * Θbar (Ideal.Quotient.mk J x)
        rw [hΘbar, hΘbar, map_mul] }
  rw [e.length_eq]
  exact length_dualNumber_eq_two Ψ hΨ Θ hfst

/-- Generic length-2 computation for `orderOfVanishing P t` when `R_P / (t) ≅ DualNumber Kx`. -/
private lemma length_eq_two_of_dual_data {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime]
    (t : R)
    (ψ : R →+* Polynomial ℂ)
    (hψ_ker : ∀ a, a ∈ P ↔ ψ a = 0)
    (hψ_surj : Function.Surjective ψ)
    (dmap : R →+* DualNumber Kx)
    (hdmap_fst : ∀ a, TrivSqZeroExt.fst (dmap a) = algebraMap (Polynomial ℂ) Kx (ψ a))
    (hdmap_t : dmap t = 0)
    (xmap : Polynomial ℂ →+* R)
    (hxmap_ψ : ∀ p, ψ (xmap p) = p)
    (hxmap_dmap : ∀ p, dmap (xmap p) = TrivSqZeroExt.inl (algebraMap (Polynomial ℂ) Kx p))
    (y : R)
    (hy_sq : ∃ c : R, y * y = t * c)
    (hy_dmap : dmap y = DualNumber.eps)
    (hgen : ∀ (S : Type u) [CommRing S] (φ₁ φ₂ : R →+* S),
      (∀ p, φ₁ (xmap p) = φ₂ (xmap p)) → φ₁ y = φ₂ y → φ₁ t = φ₂ t → φ₁ = φ₂) :
    orderOfVanishing P t = 2 := by
  dsimp only [orderOfVanishing]
  have hΨ_units : ∀ s : P.primeCompl,
      IsUnit (((algebraMap (Polynomial ℂ) Kx).comp ψ) s.1) := by
    intro s
    have hne : algebraMap (Polynomial ℂ) Kx (ψ s.1) ≠ 0 := by
      intro h0
      exact s.2 ((hψ_ker s.1).mpr
        ((IsFractionRing.injective (Polynomial ℂ) Kx) (by rwa [map_zero])))
    exact IsUnit.mk0 _ hne
  let Ψ : Localization.AtPrime P →+* Kx :=
    IsLocalization.lift (M := P.primeCompl) hΨ_units
  have hΨ : Function.Surjective Ψ := by
    intro q
    obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℂ)) q
    obtain ⟨an, han⟩ := hψ_surj n
    obtain ⟨ad, had⟩ := hψ_surj d.1
    have had_mem : ad ∈ P.primeCompl := by
      intro hmem
      exact nonZeroDivisors.ne_zero d.2 (had ▸ (hψ_ker ad).mp hmem)
    refine ⟨IsLocalization.mk' (Localization.AtPrime P) an ⟨ad, had_mem⟩, ?_⟩
    have hspec : algebraMap (Polynomial ℂ) Kx (ψ an) =
        algebraMap (Polynomial ℂ) Kx (ψ ad) *
          Ψ (IsLocalization.mk' (Localization.AtPrime P) an ⟨ad, had_mem⟩) :=
      (IsLocalization.lift_mk'_spec hΨ_units an _ ⟨ad, had_mem⟩).mp rfl
    rw [han, had] at hspec
    have hdne : algebraMap (Polynomial ℂ) Kx d.1 ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero d.2
        ((IsFractionRing.injective (Polynomial ℂ) Kx) (by rwa [map_zero]))
    apply mul_left_cancel₀ hdne
    dsimp only
    rw [← hspec, IsLocalization.mk'_spec' Kx n d]
  have hΘ_units : ∀ s : P.primeCompl, IsUnit (dmap s.1) := by
    intro s
    have hu : TrivSqZeroExt.fst (dmap s.1) ≠ 0 := by
      rw [hdmap_fst]
      intro h0
      exact s.2 ((hψ_ker s.1).mpr
        ((IsFractionRing.injective (Polynomial ℂ) Kx) (by rwa [map_zero])))
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsUnit.mk0 _ hu)
  let Θ : Localization.AtPrime P →+* DualNumber Kx :=
    IsLocalization.lift (M := P.primeCompl) hΘ_units
  have hfst : ∀ r, TrivSqZeroExt.fst (Θ r) = Ψ r := by
    intro r
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
    have h1 : dmap a = dmap s.1 * Θ (IsLocalization.mk' (Localization.AtPrime P) a s) :=
      (IsLocalization.lift_mk'_spec hΘ_units a _ s).mp rfl
    have h2 : algebraMap (Polynomial ℂ) Kx (ψ a) =
        algebraMap (Polynomial ℂ) Kx (ψ s.1) *
          Ψ (IsLocalization.mk' (Localization.AtPrime P) a s) :=
      (IsLocalization.lift_mk'_spec hΨ_units a _ s).mp rfl
    have h1f := congr_arg TrivSqZeroExt.fst h1
    rw [TrivSqZeroExt.fst_mul, hdmap_fst, hdmap_fst] at h1f
    have hne : algebraMap (Polynomial ℂ) Kx (ψ s.1) ≠ 0 := by
      intro h0
      exact s.2 ((hψ_ker s.1).mpr
        ((IsFractionRing.injective (Polynomial ℂ) Kx) (by rwa [map_zero])))
    apply mul_left_cancel₀ hne
    rw [← h1f, h2]
  have hΘt : Θ (algebraMap R (Localization.AtPrime P) t) = 0 := by
    rw [show Θ = IsLocalization.lift (M := P.primeCompl) hΘ_units from rfl,
      IsLocalization.lift_eq, hdmap_t]
  let J : Ideal (Localization.AtPrime P) :=
    Ideal.span {algebraMap R (Localization.AtPrime P) t}
  let mkJ : Localization.AtPrime P →+* Localization.AtPrime P ⧸ J := Ideal.Quotient.mk J
  let Θbar : Localization.AtPrime P ⧸ J →+* DualNumber Kx :=
    Ideal.Quotient.lift J Θ (fun r hr => by
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨q, rfl⟩
      rw [map_mul, hΘt, zero_mul])
  let xToM : Polynomial ℂ →+* Localization.AtPrime P ⧸ J :=
    (mkJ.comp (algebraMap R (Localization.AtPrime P))).comp xmap
  have hα_units : ∀ s : nonZeroDivisors (Polynomial ℂ), IsUnit (xToM s.1) := by
    intro s
    have hmem : xmap s.1 ∈ P.primeCompl := by
      intro h0
      exact nonZeroDivisors.ne_zero s.2 (hxmap_ψ s.1 ▸ (hψ_ker _).mp h0)
    exact (IsLocalization.map_units (Localization.AtPrime P) ⟨xmap s.1, hmem⟩).map mkJ
  let α : Kx →+* Localization.AtPrime P ⧸ J :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ)) hα_units
  have ht0 : mkJ (algebraMap R (Localization.AtPrime P) t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let η : Localization.AtPrime P ⧸ J :=
    mkJ (algebraMap R (Localization.AtPrime P) y)
  have hη : η * η = 0 := by
    rcases hy_sq with ⟨c, hc⟩
    change mkJ (algebraMap R _ y) * mkJ (algebraMap R _ y) = 0
    rw [← map_mul, ← map_mul, hc, map_mul, map_mul, ht0, zero_mul]
  let Ξ : DualNumber Kx →+* Localization.AtPrime P ⧸ J :=
    { toFun := fun d => α d.fst + α d.snd * η
      map_one' := by simp
      map_mul' := fun d₁ d₂ => by
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, map_mul, map_add,
          smul_eq_mul, op_smul_eq_mul]
        have hring : (α d₁.fst + α d₁.snd * η) * (α d₂.fst + α d₂.snd * η) =
            α d₁.fst * α d₂.fst + (α d₁.fst * α d₂.snd + α d₁.snd * α d₂.fst) * η +
            α d₁.snd * α d₂.snd * (η * η) := by ring
        rw [hring, hη, mul_zero, add_zero]
      map_zero' := by simp
      map_add' := fun d₁ d₂ => by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
        ring }
  have hΘbar_α : ∀ q : Kx, Θbar (α q) = TrivSqZeroExt.inl q := by
    have hcomp : Θbar.comp α = TrivSqZeroExt.inlHom Kx Kx := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℂ))
      apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, α, IsLocalization.lift_eq, xToM, Θbar, mkJ,
        Ideal.Quotient.lift_mk, TrivSqZeroExt.inlHom_apply]
      rw [show Θ = IsLocalization.lift (M := P.primeCompl) hΘ_units from rfl,
        IsLocalization.lift_eq, hxmap_dmap]
    exact RingHom.congr_fun hcomp
  have hη_map : Θbar η = DualNumber.eps := by
    change Θ (algebraMap R (Localization.AtPrime P) y) = DualNumber.eps
    rw [show Θ = IsLocalization.lift (M := P.primeCompl) hΘ_units from rfl,
      IsLocalization.lift_eq, hy_dmap]
  have hΘΞ : ∀ d, Θbar (Ξ d) = d := by
    intro d
    change Θbar (α d.fst + α d.snd * η) = d
    rw [map_add, map_mul, hΘbar_α, hΘbar_α, hη_map, DualNumber.eps, TrivSqZeroExt.inl_mul_inr,
      smul_eq_mul, mul_one, TrivSqZeroExt.inl_fst_add_inr_snd_eq]
  have hΞΘ : ∀ m, Ξ (Θbar m) = m := by
    have hR : (Ξ.comp Θbar).comp mkJ = mkJ := by
      apply IsLocalization.ringHom_ext P.primeCompl
      apply hgen
      · intro p
        simp only [RingHom.comp_apply, Θbar, mkJ, Ideal.Quotient.lift_mk]
        rw [show Θ = IsLocalization.lift (M := P.primeCompl) hΘ_units from rfl,
          IsLocalization.lift_eq, hxmap_dmap]
        change α (algebraMap (Polynomial ℂ) Kx p) + α 0 * η = _
        rw [map_zero, zero_mul, add_zero,
          show α = IsLocalization.lift (M := nonZeroDivisors (Polynomial ℂ)) hα_units from rfl,
          IsLocalization.lift_eq]
        rfl
      · simp only [RingHom.comp_apply, Θbar, mkJ, Ideal.Quotient.lift_mk]
        rw [show Θ = IsLocalization.lift (M := P.primeCompl) hΘ_units from rfl,
          IsLocalization.lift_eq, hy_dmap]
        change α (TrivSqZeroExt.fst DualNumber.eps) +
          α (TrivSqZeroExt.snd DualNumber.eps) * η = η
        rw [DualNumber.eps, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          map_zero, map_one, zero_add, one_mul]
      · simp only [RingHom.comp_apply, Θbar, mkJ, Ideal.Quotient.lift_mk, hΘt, map_zero]
        exact ht0.symm
    intro m
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
    exact RingHom.congr_fun hR r
  exact length_quot_eq_two_of_dual_iso J Ψ hΨ Θ hfst Θbar (fun _ => rfl) Ξ hΘΞ hΞΘ

/-- Homomorphism `ℂ[x, y, t] →+* DualNumber Kx` sending `x ↦ inl X`, `y ↦ ε`, `t ↦ 0`. -/
private noncomputable def dualEval : Poly 2 →+* DualNumber Kx :=
  MvPolynomial.eval₂Hom
    ((TrivSqZeroExt.inlHom Kx Kx).comp
      ((algebraMap (Polynomial ℂ) Kx).comp Polynomial.C))
    ![TrivSqZeroExt.inl (algebraMap (Polynomial ℂ) Kx Polynomial.X),
      DualNumber.eps,
      0]

private lemma dualEval_C (c : ℂ) :
    dualEval (MvPolynomial.C c) =
      TrivSqZeroExt.inl (algebraMap (Polynomial ℂ) Kx (Polynomial.C c)) := by
  rw [dualEval, MvPolynomial.eval₂Hom_C]
  rfl

private lemma dualEval_X0 :
    dualEval (MvPolynomial.X 0) =
      TrivSqZeroExt.inl (algebraMap (Polynomial ℂ) Kx Polynomial.X) := by
  rw [dualEval, MvPolynomial.eval₂Hom_X']
  rfl

private lemma dualEval_X1 : dualEval (MvPolynomial.X 1) = DualNumber.eps := by
  rw [dualEval, MvPolynomial.eval₂Hom_X']
  rfl

private lemma dualEval_X2 : dualEval (MvPolynomial.X 2) = 0 := by
  rw [dualEval, MvPolynomial.eval₂Hom_X']
  rfl

private lemma dualEval_f₀ : dualEval f₀ = 0 := by
  simp [f₀, dualEval_X0, dualEval_X1, dualEval_X2]

private lemma fst_dualEval (g : Poly 2) :
    TrivSqZeroExt.fst (dualEval g) = algebraMap (Polynomial ℂ) Kx (evalX g) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [dualEval_C, TrivSqZeroExt.fst_inl]
    simp [evalX]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, TrivSqZeroExt.fst_mul, hp]
    congr 1
    fin_cases i
    · dsimp only
      change TrivSqZeroExt.fst (dualEval (MvPolynomial.X 0)) =
        algebraMap (Polynomial ℂ) Kx (evalX (MvPolynomial.X 0))
      rw [dualEval_X0, TrivSqZeroExt.fst_inl]
      simp [evalX]
    · dsimp only
      change TrivSqZeroExt.fst (dualEval (MvPolynomial.X 1)) =
        algebraMap (Polynomial ℂ) Kx (evalX (MvPolynomial.X 1))
      rw [dualEval_X1, DualNumber.eps, TrivSqZeroExt.fst_inr]
      simp [evalX]
    · dsimp only
      change TrivSqZeroExt.fst (dualEval (MvPolynomial.X 2)) =
        algebraMap (Polynomial ℂ) Kx (evalX (MvPolynomial.X 2))
      rw [dualEval_X2, TrivSqZeroExt.fst_zero]
      simp [evalX]

/-- Descended homomorphism `A₀ →+* DualNumber Kx`. -/
private noncomputable def dualA₀ : A₀ →+* DualNumber Kx :=
  Ideal.Quotient.lift I₀ dualEval (fun g hg => by
    rw [I₀, Ideal.mem_span_singleton] at hg
    rcases hg with ⟨q, rfl⟩
    rw [map_mul, dualEval_f₀, zero_mul])

private lemma fst_dualA₀ (a : A₀) :
    TrivSqZeroExt.fst (dualA₀ a) = algebraMap (Polynomial ℂ) Kx (ψ₀ a) := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact fst_dualEval g

private lemma fiberMultiplicity_eq_two :
    @fiberMultiplicity 2 I₀ P₀ isPrime_P₀ = 2 := by
  have _ : P₀.IsPrime := isPrime_P₀
  change orderOfVanishing P₀ (tBar I₀) = 2
  let xmap : Polynomial ℂ →+* A₀ :=
    (Ideal.Quotient.mk I₀).comp (Polynomial.aeval (MvPolynomial.X 0 : Poly 2)).toRingHom
  refine length_eq_two_of_dual_data P₀ (tBar I₀) ψ₀ (fun _ => Iff.rfl) ψ₀_surjective
    dualA₀ fst_dualA₀ ?_ xmap ?_ ?_ (Ideal.Quotient.mk I₀ (MvPolynomial.X 1)) ?_ ?_ ?_
  · exact dualEval_X2
  · intro p
    exact evalX_aeval_X0 p
  · intro p
    change dualEval (Polynomial.aeval (MvPolynomial.X 0 : Poly 2) p) = _
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, TrivSqZeroExt.inl_mul]
      change dualEval (MvPolynomial.C c) * dualEval (MvPolynomial.X 0) ^ n = _
      rw [dualEval_C, dualEval_X0]
      congr 1
      induction n with
      | zero => simp
      | succ k hk => rw [pow_succ, pow_succ, hk, TrivSqZeroExt.inl_mul]
  · refine ⟨tBar I₀ * Ideal.Quotient.mk I₀ (MvPolynomial.X 0), ?_⟩
    change Ideal.Quotient.mk I₀ (MvPolynomial.X 1) * Ideal.Quotient.mk I₀ (MvPolynomial.X 1) =
      Ideal.Quotient.mk I₀ (MvPolynomial.X 2) *
        (Ideal.Quotient.mk I₀ (MvPolynomial.X 2) * Ideal.Quotient.mk I₀ (MvPolynomial.X 0))
    rw [← sq, ← mul_assoc, ← sq, ← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton f₀)
  · exact dualEval_X1
  · intro S _ φ₁ φ₂ hx hy ht
    apply RingHom.ext
    intro a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction g using MvPolynomial.induction_on with
    | C c =>
      have h := hx (Polynomial.C c)
      simpa [xmap] using h
    | add p q hp hq =>
      simp only [map_add] at hp hq ⊢
      rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul] at hp ⊢
      rw [hp]
      congr 1
      fin_cases i
      · have h := hx Polynomial.X
        simpa [xmap] using h
      · exact hy
      · exact ht

end Multiplicity

/-! ### Smoothness of every point `p = ![x₀, 0, 0]` on `Z = V(Q₀)` -/

private lemma ringKrullDim_quot_Q₀ : ringKrullDim (Poly 2 ⧸ Q₀) = 1 := by
  have e : Poly 2 ⧸ Q₀ ≃+* Polynomial ℂ :=
    (Ideal.quotEquivOfEq Q₀_eq_ker_evalX).trans
      (RingHom.quotientKerEquivOfSurjective evalX_surjective)
  rw [ringKrullDim_eq_of_ringEquiv e]
  apply IsPrincipalIdealRing.ringKrullDim_eq_one
  intro hf
  have hX : Polynomial.X ≠ (0 : Polynomial ℂ) := Polynomial.X_ne_zero
  obtain ⟨q, hq⟩ := hf.mul_inv_cancel hX
  have hdeg := congr_arg Polynomial.natDegree hq
  rw [Polynomial.natDegree_one] at hdeg
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact zero_ne_one hq
  rw [Polynomial.natDegree_mul hX hq0, Polynomial.natDegree_X] at hdeg
  omega

private lemma mem_zeroLocus_Q₀ (x₀ : ℂ) : ![x₀, 0, 0] ∈ zeroLocus Q₀ := by
  intro g hg
  rw [Q₀_eq_span] at hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> simp
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro r a _ ha; change MvPolynomial.eval _ (r * a) = 0; simp [ha]

private lemma evalDiff_X (x₀ : ℂ) (k : Fin 3) (v : Fin 3 → ℂ) :
    evalDiff ![x₀, 0, 0] (MvPolynomial.X k) v = v k := by
  simp only [evalDiff, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [Pi.single_eq_of_ne hik.symm, map_zero, zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma mem_tangentSpace_Q₀_iff (x₀ : ℂ) (v : Fin 3 → ℂ) :
    v ∈ tangentSpace Q₀ ![x₀, 0, 0] ↔ v 1 = 0 ∧ v 2 = 0 := by
  simp only [tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hv
    have h1 := hv ⟨MvPolynomial.X 1, by rw [Q₀_eq_span]; exact Ideal.subset_span (by simp)⟩
    have h2 := hv ⟨MvPolynomial.X 2, by rw [Q₀_eq_span]; exact Ideal.subset_span (by simp)⟩
    dsimp only at h1 h2
    rw [evalDiff_X] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨hv1, hv2⟩ ⟨g, hg⟩
    dsimp only
    rw [Q₀_eq_span] at hg
    refine Submodule.span_induction (p := fun g _ => evalDiff ![x₀, 0, 0] g v = 0)
      ?_ ?_ ?_ ?_ hg
    · intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · rw [evalDiff_X, hv1]
      · rw [evalDiff_X, hv2]
    · simp [evalDiff]
    · intro a b _ _ ha hb
      simp only [evalDiff, map_add, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul] at ha hb ⊢
      simp only [add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
    · intro r a ha_mem ha
      have ha0 : MvPolynomial.eval ![x₀, 0, 0] a = 0 :=
        mem_zeroLocus_Q₀ x₀ a (by rwa [Q₀_eq_span])
      change evalDiff ![x₀, 0, 0] (r * a) v = 0
      simp only [evalDiff, Derivation.leibniz, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, map_add, map_mul,
        ha0, zero_mul, add_zero] at ha ⊢
      have hpull :
          (∑ i : Fin 3, MvPolynomial.eval ![x₀, 0, 0] r *
            MvPolynomial.eval ![x₀, 0, 0] (MvPolynomial.pderiv i a) * v i) =
          MvPolynomial.eval ![x₀, 0, 0] r *
            (∑ i : Fin 3, MvPolynomial.eval ![x₀, 0, 0] (MvPolynomial.pderiv i a) * v i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hpull, ha, mul_zero]

private lemma isSmoothPoint_Q₀ (x₀ : ℂ) : IsSmoothPoint Q₀ ![x₀, 0, 0] := by
  refine ⟨mem_zeroLocus_Q₀ x₀, ?_⟩
  rw [ringKrullDim_quot_Q₀]
  let e : tangentSpace Q₀ ![x₀, 0, 0] ≃ₗ[ℂ] ℂ :=
    { toFun := fun v => v.1 0
      invFun := fun c => ⟨![c, 0, 0], (mem_tangentSpace_Q₀_iff x₀ _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun v => by
        rcases (mem_tangentSpace_Q₀_iff x₀ v.1).mp v.2 with ⟨h1, h2⟩
        apply Subtype.ext
        ext i
        fin_cases i <;> simp [h1, h2]
      right_inv := fun c => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]
  rfl

/-! ### Explicit orthogonal transversal disk and disproof -/

private lemma eval_p_eq_evalX (x₀ : ℂ) (h : Poly 2) :
    MvPolynomial.eval ![x₀, 0, 0] h = (evalX h).eval x₀ := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [evalX]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    congr 1
    fin_cases i <;> simp [evalX]

private lemma exists_nonzero_eval (h : Poly 2) (hh : h ∉ Q₀) :
    ∃ x₀ : ℂ, x₀ ≠ 0 ∧ MvPolynomial.eval ![x₀, 0, 0] h ≠ 0 := by
  have hev : evalX h ≠ 0 := by
    intro h0
    exact hh (by rw [Q₀_eq_ker_evalX, RingHom.mem_ker]; exact h0)
  have hprod : Polynomial.X * evalX h ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hev
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (Polynomial.X * evalX h).roots.toFinset
  refine ⟨x₀, ?_, ?_⟩
  · intro hx
    apply hx₀
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod, Polynomial.IsRoot.def, hx,
      Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  · intro he
    apply hx₀
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod, Polynomial.IsRoot.def,
      Polynomial.eval_mul, ← eval_p_eq_evalX, he, mul_zero]

private def witnessDisk (x₀ c : ℂ) (z : ℂ) : Fin 3 → ℂ :=
  ![x₀, c * z, z]

private lemma hasDerivAt_witnessDisk (x₀ c z : ℂ) :
    HasDerivAt (witnessDisk x₀ c) ![0, c, 1] z := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [witnessDisk] using hasDerivAt_const z x₀
  · simpa [witnessDisk] using (hasDerivAt_id' z).const_mul c
  · simpa [witnessDisk] using hasDerivAt_id' z

private lemma isTransversalDisk_witness (x₀ c : ℂ) (hc : c ^ 2 = x₀) :
    IsTransversalDisk I₀ Q₀ ![x₀, 0, 0] (witnessDisk x₀ c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    exact (hasDerivAt_witnessDisk x₀ c z).differentiableAt.differentiableWithinAt
  · intro z hz
    simpa [witnessDisk, Fin.last, Metric.mem_ball, dist_zero_right] using hz
  · intro z _ g hg
    rw [I₀, Ideal.mem_span_singleton] at hg
    rcases hg with ⟨q, rfl⟩
    rw [map_mul]
    have hf : MvPolynomial.eval (witnessDisk x₀ c z) f₀ = 0 := by
      simp only [f₀, witnessDisk, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_pow, hc]
      ring
    rw [hf, zero_mul]
  · ext i
    fin_cases i <;> simp [witnessDisk]
  · intro z₁ _ z₂ _ h
    have h2 := congr_fun h 2
    simpa [witnessDisk] using h2
  · intro z _ h0
    rw [(hasDerivAt_witnessDisk x₀ c z).deriv] at h0
    have h2 := congr_fun h0 2
    simp at h2
  · intro z _ hz
    simpa [witnessDisk, Fin.last] using hz
  · rw [(hasDerivAt_witnessDisk x₀ c 0).deriv, mem_tangentSpace_Q₀_iff]
    simp

private lemma not_main_statement :
    ¬ (∀ (n : ℕ) (I : Ideal (Poly n)) [I.IsPrime],
      IsFlatOverBase I →
      ∀ (P : Ideal (Poly n ⧸ I)) [P.IsPrime],
        P ∈ (Ideal.span {tBar I}).minimalPrimes →
        ∃ (h : Poly n),
          h ∉ P.comap (Ideal.Quotient.mk I) ∧
          ∀ (p : Fin (n + 1) → ℂ),
            IsSmoothPoint (P.comap (Ideal.Quotient.mk I)) p →
            MvPolynomial.eval p h ≠ 0 →
            (∀ P' ∈ (Ideal.span {tBar I}).minimalPrimes,
              P' ≠ P → p ∉ zeroLocus (P'.comap (Ideal.Quotient.mk I))) →
            ∀ (γ : ℂ → (Fin (n + 1) → ℂ)),
              IsTransversalDisk I (P.comap (Ideal.Quotient.mk I)) p γ →
              analyticOrderAt (fun z => γ z (Fin.last n)) 0 = fiberMultiplicity I P) := by
  intro hmain
  have _ : I₀.IsPrime := isPrime_I₀
  have _ : P₀.IsPrime := isPrime_P₀
  obtain ⟨h, hh, hall⟩ := hmain 2 I₀ flat_A₀ P₀ P₀_mem_minimalPrimes
  obtain ⟨x₀, _, hhx₀⟩ := exists_nonzero_eval h hh
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self x₀
  have hc2 : c ^ 2 = x₀ := by rw [sq, ← hc]
  have huniq :
      ∀ P' ∈ (Ideal.span {tBar I₀}).minimalPrimes,
        P' ≠ P₀ → ![x₀, 0, 0] ∉ zeroLocus (P'.comap (Ideal.Quotient.mk I₀)) := by
    intro P' hP' hne
    exact absurd (unique_minimalPrime hP') hne
  have heq := hall ![x₀, 0, 0] (isSmoothPoint_Q₀ x₀) hhx₀ huniq
    (witnessDisk x₀ c) (isTransversalDisk_witness x₀ c hc2)
  have hfun : (fun z => witnessDisk x₀ c z (Fin.last 2)) = id := by
    ext z; rfl
  rw [hfun, analyticOrderAt_id, fiberMultiplicity_eq_two] at heq
  norm_num at heq

end OMA.Mo363684Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363684.main) :=
  OMA.Mo363684Disproof.not_main_statement
