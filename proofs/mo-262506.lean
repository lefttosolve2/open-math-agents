import OMAStatements.S_mo_262506
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic

/-!
# Disproof of MathOverflow 262506

The answer to MathOverflow 262506 is negative. Take the real quadratic number field `K = ℚ(√2)`
(realized as `QuadraticAlgebra ℚ 2 0`), which is totally real with ring of integers
`𝒪_K = ℤ[√2]`, together with the real embedding `σ(a + b √2) = a + b √2`. Consider the unit
`u = 99 + 70 √2 = (1 + √2)⁶ ∈ 𝒪_Kˣ` of norm `99² - 2 · 70² = 1`, with inverse `v = 99 - 70 √2`
and difference `u - v = 140 √2`, and define in `SL₂(𝒪_K)`:
* `A₀ = [[u, 1], [0, v]]`, which is hyperbolic of trace `198` and fixes `∞` and `-1 / (140 √2)`;
* `S = [[1, 0], [1, 1]] ∈ SL₂(𝒪_K)` with `S⁻¹ = [[1, 0], [-1, 1]]`;
* `A = S A₀ S⁻¹ = [[98 + 70 √2, 1], [-1 + 140 √2, 100 - 70 √2]] ∈ SL₂(𝒪_K)`.

Let `g ∈ PSL₂(𝒪_K)` be the class of `A`. Under `σ` (and likewise under the conjugate real
embedding), `g` is hyperbolic: it has no fixed point in the upper half-plane `ℍ` and fixes
precisely the two distinct finite points `x₁ = 1 ∈ K` and `x₂ = (-1 - 140 √2) / 39199 ∈ K` in
`ℝ ∪ {∞}`.

Conjugation by the class of `S` identifies `N_G(⟨g⟩)` with `N_G(⟨g₀⟩)` where `g₀` is the class of
`A₀`. Since `u > 1`, `g₀` has infinite order, so every `h = [H] ∈ N_G(⟨g₀⟩)` satisfies either
`h g₀ h⁻¹ = g₀` or `h g₀ h⁻¹ = g₀⁻¹`:
* If `h g₀ h⁻¹ = g₀⁻¹`, comparing matrix entries in `H A₀ = ± A₀⁻¹ H` yields `H 1 0 = (u - v) δ`
  and `H 0 0 = -δ` (where `δ = H 1 1`), so `1 = det H = -δ² - 140 √2 · (H 0 1) · δ`. Applying the
  ring homomorphism `φ : ℤ[√2] → ZMod 7`, `c + d √2 ↦ c + 4 d` (valid since `4² = 16 ≡ 2 (mod 7)`),
  kills `140 √2` and gives `φ(δ)² = -1` in `ZMod 7`, impossible because `-1` is a quadratic
  nonresidue modulo `7`.
* Thus `N_G(⟨g₀⟩) = C_G(⟨g₀⟩)`. For `H A₀ = ± A₀ H`, the `(1, 0)`-entry forces `H 1 0 = 0`, making
  `H` upper triangular over `𝒪_K ⊂ ℝ`, and any upper-triangular `H ∈ SL₂(𝒪_K)` with `H² = ± I₂`
  satisfies `H = ± I₂`, i.e. `h = 1`. Hence `N_G(⟨g₀⟩)` is torsion-free and contains no element of
  order `2`.
-/

open OMA.S_mo_262506

/-! ## Section 1: The totally real quadratic field `K = ℚ(√2)` and its ring of integers `ℤ[√2]` -/

private abbrev QSqrt2 : Type := QuadraticAlgebra ℚ 2 0

private lemma two_dvd_of_two_dvd_sq {m : ℤ} (h : (2 : ℤ) ∣ m ^ 2) : (2 : ℤ) ∣ m := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by ring⟩
  · exfalso
    rcases h with ⟨t, ht⟩
    have hodd : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    have hrem : (2 * (2 * k ^ 2 + 2 * k) + 1) % 2 = (2 * t) % 2 := congrArg (· % 2) (hodd ▸ ht)
    omega

private lemma two_not_rat_sq (r : ℚ) : r ^ 2 ≠ 2 := by
  intro hr
  have hmul : (r.num : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
    have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 2 := by rwa [Rat.num_div_den]
    have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hq' : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hd)] at hq
      exact hq
    exact_mod_cast hq'
  have heven_n : (2 : ℤ) ∣ r.num := two_dvd_of_two_dvd_sq ⟨(r.den : ℤ) ^ 2, hmul⟩
  have heven_d : (2 : ℤ) ∣ (r.den : ℤ) := by
    rcases heven_n with ⟨k, hk⟩
    exact two_dvd_of_two_dvd_sq ⟨k ^ 2, by rw [hk] at hmul; linarith⟩
  have hnd : 2 ∣ r.num.natAbs := Int.natCast_dvd.mp (by simpa using heven_n)
  have hdd : 2 ∣ r.den := Int.natCast_dvd_natCast.mp heven_d
  have h1 : 2 ∣ 1 := r.reduced ▸ Nat.dvd_gcd hnd hdd
  omega

private lemma fact_not_isSquare_two_rat : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) :=
  ⟨fun r => by simpa using two_not_rat_sq r⟩

private noncomputable abbrev qsqrt2Field : Field QSqrt2 :=
  let _ : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) := fact_not_isSquare_two_rat
  inferInstance

private lemma qsqrt2_natCast_re (m : ℕ) : (m : QSqrt2).re = (m : ℚ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Nat.cast_add, Nat.cast_one]
    change (m : QSqrt2).re + (1 : QSqrt2).re = (m : ℚ) + 1
    rw [ih]; rfl

private lemma qsqrt2_numberField : @NumberField QSqrt2 qsqrt2Field := by
  let _ : Field QSqrt2 := qsqrt2Field
  exact
    { to_charZero :=
        ⟨fun m n h => by
          have hre : (m : ℚ) = (n : ℚ) := by
            have := congrArg QuadraticAlgebra.re h
            rwa [qsqrt2_natCast_re, qsqrt2_natCast_re] at this
          exact Nat.cast_injective hre⟩
      to_finiteDimensional := by
        change Module.Finite ℚ (QuadraticAlgebra ℚ 2 0)
        infer_instance }

private lemma qsqrt2_ratCast (q : ℚ) :
    let _ : Field QSqrt2 := qsqrt2Field
    (algebraMap ℚ QSqrt2 q) = ⟨q, 0⟩ := by
  let _ : Field QSqrt2 := qsqrt2Field
  change (q : QSqrt2) = ⟨q, 0⟩
  have hden_ne : (q.den : QSqrt2) ≠ 0 := by
    intro h0
    have hre := congrArg QuadraticAlgebra.re h0
    rw [qsqrt2_natCast_re] at hre
    exact (Nat.cast_ne_zero.mpr q.pos.ne') hre
  have hnat : ∀ n : ℕ, (n : QSqrt2) = ⟨(n : ℚ), 0⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, ih]
      ext
      · change (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ); push_cast; rfl
      · change (0 : ℚ) + 0 = 0; norm_num
  have hnum : (q.num : QSqrt2) = ⟨(q.num : ℚ), 0⟩ := by
    rcases Int.eq_nat_or_neg q.num with ⟨n, hn | hn⟩
    · rw [hn, Int.cast_natCast, Int.cast_natCast]; exact hnat n
    · rw [hn, Int.cast_neg, Int.cast_natCast, Int.cast_neg, Int.cast_natCast, hnat n]
      ext
      · rfl
      · change -(0 : ℚ) = 0; norm_num
  have hden : (q.den : QSqrt2) = ⟨(q.den : ℚ), 0⟩ := hnat q.den
  have hmul : (q : QSqrt2) * (q.den : QSqrt2) = ⟨q, 0⟩ * (q.den : QSqrt2) := by
    have hlhs : (q : QSqrt2) * (q.den : QSqrt2) = (q.num : QSqrt2) := by
      rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num, Rat.cast_intCast]
    rw [hlhs, hnum, hden]
    ext
    · change (q.num : ℚ) = q * (q.den : ℚ) + 2 * 0 * 0
      simp [Rat.mul_den_eq_num]
    · change (0 : ℚ) = q * 0 + 0 * (q.den : ℚ) + 0 * 0 * 0; ring
  exact mul_right_cancel₀ hden_ne hmul

private lemma qsqrt2_isTotallyReal :
    @NumberField.IsTotallyReal QSqrt2 qsqrt2Field := by
  let _ : Field QSqrt2 := qsqrt2Field
  let _ : NumberField QSqrt2 := qsqrt2_numberField
  refine ⟨fun v => ?_⟩
  let φ : QSqrt2 →+* ℂ := v.embedding
  rw [← v.mk_embedding, NumberField.InfinitePlace.isReal_mk_iff,
    NumberField.ComplexEmbedding.isReal_iff]
  ext x
  let ω : QSqrt2 := ⟨0, 1⟩
  have hω_sq : ω ^ 2 = (2 : QSqrt2) := by
    rw [sq]
    ext
    · change (0 : ℚ) * 0 + 2 * 1 * 1 = 2; norm_num
    · change (0 : ℚ) * 1 + 1 * 0 + 0 * 1 * 1 = 0; norm_num
  have hx_eq : x = algebraMap ℚ QSqrt2 x.re + algebraMap ℚ QSqrt2 x.im * ω := by
    have h1 : algebraMap ℚ QSqrt2 x.re = ⟨x.re, 0⟩ := qsqrt2_ratCast x.re
    have h2 : algebraMap ℚ QSqrt2 x.im = ⟨x.im, 0⟩ := qsqrt2_ratCast x.im
    rw [h1, h2]
    ext
    · change x.re = x.re + (x.im * 0 + 2 * 0 * 1); ring
    · change x.im = 0 + (x.im * 1 + 0 * 0 + 0 * 0 * 1); ring
  have hvω_sq : (φ ω) ^ 2 = (2 : ℂ) := by
    simpa [map_pow, map_ofNat] using congrArg φ hω_sq
  have hvω_im : (φ ω).im = 0 := by
    have him : ((φ ω) ^ 2).im = 0 := by rw [hvω_sq]; simp
    have hre : ((φ ω) ^ 2).re = 2 := by rw [hvω_sq]; simp
    simp only [sq, Complex.mul_im, Complex.mul_re] at him hre
    have hprod : (φ ω).re * (φ ω).im = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hr0 | hi0
    · exfalso; rw [hr0] at hre; nlinarith [sq_nonneg (φ ω).im]
    · exact hi0
  have hconj_ω : (starRingEnd ℂ) (φ ω) = φ ω := Complex.conj_eq_iff_im.mpr hvω_im
  have hv_rat : ∀ q : ℚ, φ (algebraMap ℚ QSqrt2 q) = (q : ℂ) :=
    RingHom.map_rat_algebraMap φ
  change (starRingEnd ℂ) (φ x) = φ x
  rw [hx_eq, map_add, map_mul, hv_rat, hv_rat, map_add, map_mul, hconj_ω,
    map_ratCast, map_ratCast]

/-- Standard real embedding `σ : ℚ(√2) →+* ℝ` sending `a + b √2` to `a + b √2`. -/
private noncomputable def sigmaReal : @RingHom QSqrt2 ℝ qsqrt2Field.toNonAssocSemiring _ :=
  let _ : Field QSqrt2 := qsqrt2Field
  { toFun := fun x => (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2
    map_one' := by change ((1 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 = 1; simp
    map_mul' := fun x y => by
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      change (((x.re * y.re + 2 * x.im * y.im : ℚ) : ℝ) +
        ((x.re * y.im + x.im * y.re + 0 * x.im * y.im : ℚ) : ℝ) * Real.sqrt 2) = _
      push_cast
      calc (x.re : ℝ) * y.re + 2 * x.im * y.im +
              ((x.re : ℝ) * y.im + x.im * y.re + 0 * x.im * y.im) * Real.sqrt 2
          = (x.re : ℝ) * y.re + (x.im : ℝ) * y.im * (Real.sqrt 2 * Real.sqrt 2) +
              ((x.re : ℝ) * y.im + x.im * y.re) * Real.sqrt 2 := by rw [hs2]; ring
        _ = ((x.re : ℝ) + x.im * Real.sqrt 2) * ((y.re : ℝ) + y.im * Real.sqrt 2) := by ring
    map_zero' := by change ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 = 0; simp
    map_add' := fun x y => by
      change (((x.re + y.re : ℚ) : ℝ) + ((x.im + y.im : ℚ) : ℝ) * Real.sqrt 2) = _
      push_cast; ring }

private lemma qsqrt2_intCast (m : ℤ) : (m : QSqrt2) = ⟨(m : ℚ), 0⟩ := by
  have hnat : ∀ n : ℕ, (n : QSqrt2) = ⟨(n : ℚ), 0⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ih]
      ext
      · change (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ); push_cast; rfl
      · change (0 : ℚ) + 0 = 0; norm_num
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · rw [Int.cast_neg, Int.cast_natCast, hnat n]
    ext
    · change -(n : ℚ) = ((-↑n : ℤ) : ℚ); push_cast; rfl
    · change -(0 : ℚ) = 0; norm_num

/-- Every element `x ∈ 𝒪_{ℚ(√2)}` has integer coordinates `x.re, x.im ∈ ℤ`. -/
private lemma isIntegral_qsqrt2_coords {x : QSqrt2} (hx : @IsIntegral ℤ QSqrt2 _ _ _ x) :
    ∃ c d : ℤ, x.re = (c : ℚ) ∧ x.im = (d : ℚ) := by
  let _ : Field QSqrt2 := qsqrt2Field
  let conjHom : QSqrt2 →+* QSqrt2 :=
    { toFun := fun y => ⟨y.re, -y.im⟩
      map_one' := by
        ext
        · rfl
        · change -(0 : ℚ) = 0; norm_num
      map_mul' := fun y z => by
        ext
        · change y.re * z.re + 2 * y.im * z.im = y.re * z.re + 2 * (-y.im) * (-z.im); ring
        · change -(y.re * z.im + y.im * z.re + 0 * y.im * z.im) =
            y.re * (-z.im) + (-y.im) * z.re + 0 * (-y.im) * (-z.im); ring
      map_zero' := by
        ext
        · rfl
        · change -(0 : ℚ) = 0; norm_num
      map_add' := fun y z => by
        ext
        · rfl
        · change -(y.im + z.im) = -y.im + -z.im; ring }
  have hxc : IsIntegral ℤ (conjHom x) := by
    rcases hx with ⟨P, hPm, hPe⟩
    refine ⟨P, hPm, ?_⟩
    have hcomp : conjHom.comp (algebraMap ℤ QSqrt2) = algebraMap ℤ QSqrt2 :=
      RingHom.ext fun m => by
        change conjHom (m : QSqrt2) = (m : QSqrt2)
        rw [qsqrt2_intCast]
        ext
        · rfl
        · change -(0 : ℚ) = 0; norm_num
    have hmap : Polynomial.eval₂ (algebraMap ℤ QSqrt2) (conjHom x) P =
        conjHom (Polynomial.eval₂ (algebraMap ℤ QSqrt2) x P) := by
      rw [Polynomial.hom_eval₂, hcomp]
    rw [hmap, hPe, map_zero]
  have htr : IsIntegral ℤ (x + conjHom x) := hx.add hxc
  have hnm : IsIntegral ℤ (x * conjHom x) := hx.mul hxc
  have hrat_int : ∀ q : ℚ, IsIntegral ℤ (algebraMap ℚ QSqrt2 q) → ∃ m : ℤ, q = (m : ℚ) := by
    intro q hq
    have hq' : IsIntegral ℤ q := by
      rcases hq with ⟨P, hPm, hPeval⟩
      refine ⟨P, hPm, ?_⟩
      have hcomp : algebraMap ℤ QSqrt2 = (algebraMap ℚ QSqrt2).comp (algebraMap ℤ ℚ) :=
        RingHom.ext fun m => by
          have hm : algebraMap ℚ QSqrt2 (m : ℚ) = ⟨(m : ℚ), 0⟩ := qsqrt2_ratCast (m : ℚ)
          change (m : QSqrt2) = algebraMap ℚ QSqrt2 (m : ℚ)
          rw [qsqrt2_intCast, hm]
      rw [hcomp, ← Polynomial.hom_eval₂] at hPeval
      exact (algebraMap ℚ QSqrt2).injective (hPeval.trans (map_zero _).symm)
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
    exact ⟨m, hm.symm⟩
  have hsq_int : ∀ q : ℚ, ∀ k : ℤ, q ^ 2 = (k : ℚ) → ∃ m : ℤ, q = (m : ℚ) := by
    intro q k hqk
    have hint : IsIntegral ℤ q := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C k,
        Polynomial.monic_X_pow_sub_C k (by norm_num), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hqk]
      change (k : ℚ) - (k : ℚ) = 0
      exact sub_self _
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact ⟨m, hm.symm⟩
  have htr_eq : x + conjHom x = algebraMap ℚ QSqrt2 (2 * x.re) := by
    have h1 : algebraMap ℚ QSqrt2 (2 * x.re) = ⟨2 * x.re, 0⟩ := qsqrt2_ratCast (2 * x.re)
    rw [h1]
    ext
    · change x.re + x.re = 2 * x.re; ring
    · change x.im + -x.im = 0; ring
  have hnm_eq : x * conjHom x = algebraMap ℚ QSqrt2 (x.re ^ 2 - 2 * x.im ^ 2) := by
    have h1 : algebraMap ℚ QSqrt2 (x.re ^ 2 - 2 * x.im ^ 2) = ⟨x.re ^ 2 - 2 * x.im ^ 2, 0⟩ :=
      qsqrt2_ratCast (x.re ^ 2 - 2 * x.im ^ 2)
    rw [h1]
    ext
    · change x.re * x.re + 2 * x.im * (-x.im) = x.re ^ 2 - 2 * x.im ^ 2; ring
    · change x.re * (-x.im) + x.im * x.re + 0 * x.im * (-x.im) = 0; ring
  obtain ⟨A, hA⟩ := hrat_int (2 * x.re) (htr_eq ▸ htr)
  obtain ⟨N, hN⟩ := hrat_int (x.re ^ 2 - 2 * x.im ^ 2) (hnm_eq ▸ hnm)
  have h8im : (2 * x.im) ^ 2 * 2 = ((A ^ 2 - 4 * N : ℤ) : ℚ) := by
    push_cast; rw [← hA, ← hN]; ring
  have h4sq : (4 * x.im) ^ 2 = ((2 * (A ^ 2 - 4 * N) : ℤ) : ℚ) := by
    have : (4 * x.im) ^ 2 = 2 * ((2 * x.im) ^ 2 * 2) := by ring
    rw [this, h8im]; push_cast; ring
  obtain ⟨M, hM⟩ := hsq_int (4 * x.im) (2 * (A ^ 2 - 4 * N)) h4sq
  have h2dvd_A2 : (2 : ℤ) ∣ A ^ 2 - 4 * N := by
    have hM_eq : M ^ 2 = 2 * (A ^ 2 - 4 * N) := by
      have hq : (M : ℚ) ^ 2 = ((2 * (A ^ 2 - 4 * N) : ℤ) : ℚ) := by rw [← hM, h4sq]
      exact_mod_cast hq
    rcases two_dvd_of_two_dvd_sq ⟨A ^ 2 - 4 * N, hM_eq⟩ with ⟨K, hK⟩
    have h4K : 4 * K ^ 2 = 2 * (A ^ 2 - 4 * N) := by rw [hK] at hM_eq; linear_combination hM_eq
    exact ⟨K ^ 2, by linarith⟩
  have h2A : (2 : ℤ) ∣ A := by
    rcases h2dvd_A2 with ⟨k, hk⟩
    exact two_dvd_of_two_dvd_sq ⟨k + 2 * N, by linarith⟩
  rcases h2A with ⟨c, rfl⟩
  have hc : x.re = (c : ℚ) := by
    have hA' : 2 * x.re = 2 * (c : ℚ) := by push_cast at hA; exact hA
    linarith
  have him_sq : (2 * x.im) ^ 2 = ((2 * (c ^ 2 - N) : ℤ) : ℚ) := by
    rw [hc] at hN; push_cast; linarith
  obtain ⟨B, hB⟩ := hsq_int (2 * x.im) (2 * (c ^ 2 - N)) him_sq
  have hB_eq : B ^ 2 = 2 * (c ^ 2 - N) := by
    have hq : (B : ℚ) ^ 2 = ((2 * (c ^ 2 - N) : ℤ) : ℚ) := by rw [← hB, him_sq]
    exact_mod_cast hq
  rcases two_dvd_of_two_dvd_sq ⟨c ^ 2 - N, hB_eq⟩ with ⟨d, rfl⟩
  refine ⟨c, d, hc, ?_⟩
  have hB' : 2 * x.im = 2 * (d : ℚ) := by push_cast at hB; exact hB
  linarith

/-- Construct an element `c + d √2` in `𝒪_{ℚ(√2)}` from integers `c, d : ℤ`. -/
private noncomputable def mkInt (c d : ℤ) :
    @NumberField.RingOfIntegers QSqrt2 qsqrt2Field :=
  let _ : Field QSqrt2 := qsqrt2Field
  ⟨⟨(c : ℚ), (d : ℚ)⟩, by
    let ω : QSqrt2 := ⟨0, 1⟩
    have hω : IsIntegral ℤ ω := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C 2,
        Polynomial.monic_X_pow_sub_C 2 (by norm_num), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sq]
      change ω * ω - ((2 : ℤ) : QSqrt2) = 0
      rw [qsqrt2_intCast]
      ext
      · change (0 : ℚ) * 0 + 2 * 1 * 1 - ((2 : ℤ) : ℚ) = 0; norm_num
      · change (0 : ℚ) * 1 + 1 * 0 + 0 * 1 * 1 - 0 = 0; norm_num
    have hc_int : IsIntegral ℤ (algebraMap ℤ QSqrt2 c) := isIntegral_algebraMap
    have hd_int : IsIntegral ℤ (algebraMap ℤ QSqrt2 d) := isIntegral_algebraMap
    have heq : (⟨(c : ℚ), (d : ℚ)⟩ : QSqrt2) =
        algebraMap ℤ QSqrt2 c + algebraMap ℤ QSqrt2 d * ω := by
      change (⟨(c : ℚ), (d : ℚ)⟩ : QSqrt2) = (c : QSqrt2) + (d : QSqrt2) * ω
      rw [qsqrt2_intCast, qsqrt2_intCast]
      ext
      · change (c : ℚ) = (c : ℚ) + ((d : ℚ) * 0 + 2 * 0 * 1); ring
      · change (d : ℚ) = 0 + ((d : ℚ) * 1 + 0 * 0 + 0 * 0 * 1); ring
    rw [heq]
    exact hc_int.add (hd_int.mul hω)⟩

private abbrev OK : Type := @NumberField.RingOfIntegers QSqrt2 qsqrt2Field

private lemma ok_ext {x y : OK}
    (hre : (x.1 : QSqrt2).re = (y.1 : QSqrt2).re)
    (him : (x.1 : QSqrt2).im = (y.1 : QSqrt2).im) : x = y := by
  apply Subtype.ext
  ext
  · exact hre
  · exact him

/-- Ring homomorphism `φ : 𝒪_{ℚ(√2)} →+* ZMod 7` sending `c + d √2` to `c + 4 d (mod 7)`
(using `4² = 16 ≡ 2 (mod 7)`). -/
private noncomputable def mod7Hom : OK →+* ZMod 7 :=
  let _ : Field QSqrt2 := qsqrt2Field
  let coord : OK → ℤ × ℤ := fun x =>
    ((isIntegral_qsqrt2_coords x.2).choose,
     (isIntegral_qsqrt2_coords x.2).choose_spec.choose)
  have hspec : ∀ x : OK,
      (x.1 : QSqrt2).re = ((coord x).1 : ℚ) ∧ (x.1 : QSqrt2).im = ((coord x).2 : ℚ) :=
    fun x => (isIntegral_qsqrt2_coords x.2).choose_spec.choose_spec
  { toFun := fun x => ((coord x).1 : ZMod 7) + 4 * ((coord x).2 : ZMod 7)
    map_one' := by
      have ⟨hr, hi⟩ := hspec 1
      change (1 : ℚ) = ((coord 1).1 : ℚ) at hr
      change (0 : ℚ) = ((coord 1).2 : ℚ) at hi
      have hc : (coord 1).1 = 1 := by exact_mod_cast hr.symm
      have hd : (coord 1).2 = 0 := by exact_mod_cast hi.symm
      simp [hc, hd]
    map_zero' := by
      have ⟨hr, hi⟩ := hspec 0
      change (0 : ℚ) = ((coord 0).1 : ℚ) at hr
      change (0 : ℚ) = ((coord 0).2 : ℚ) at hi
      have hc : (coord 0).1 = 0 := by exact_mod_cast hr.symm
      have hd : (coord 0).2 = 0 := by exact_mod_cast hi.symm
      simp [hc, hd]
    map_add' := fun x y => by
      have ⟨hrx, hix⟩ := hspec x
      have ⟨hry, hiy⟩ := hspec y
      have ⟨hrz, hiz⟩ := hspec (x + y)
      have hc : (coord (x + y)).1 = (coord x).1 + (coord y).1 := by
        have hq : ((coord (x + y)).1 : ℚ) = (((coord x).1 + (coord y).1 : ℤ) : ℚ) := by
          push_cast; rw [← hrz, ← hrx, ← hry]; rfl
        exact_mod_cast hq
      have hd : (coord (x + y)).2 = (coord x).2 + (coord y).2 := by
        have hq : ((coord (x + y)).2 : ℚ) = (((coord x).2 + (coord y).2 : ℤ) : ℚ) := by
          push_cast; rw [← hiz, ← hix, ← hiy]; rfl
        exact_mod_cast hq
      simp only [hc, hd, Int.cast_add]; ring
    map_mul' := fun x y => by
      have ⟨hrx, hix⟩ := hspec x
      have ⟨hry, hiy⟩ := hspec y
      have ⟨hrz, hiz⟩ := hspec (x * y)
      have hc : (coord (x * y)).1 =
          (coord x).1 * (coord y).1 + 2 * (coord x).2 * (coord y).2 := by
        have hq : ((coord (x * y)).1 : ℚ) =
            (((coord x).1 * (coord y).1 + 2 * (coord x).2 * (coord y).2 : ℤ) : ℚ) := by
          push_cast; rw [← hrz, ← hrx, ← hry, ← hix, ← hiy]
          change (x.1 * y.1 : QSqrt2).re = _; simp [QuadraticAlgebra.re_mul]
        exact_mod_cast hq
      have hd : (coord (x * y)).2 =
          (coord x).1 * (coord y).2 + (coord x).2 * (coord y).1 := by
        have hq : ((coord (x * y)).2 : ℚ) =
            (((coord x).1 * (coord y).2 + (coord x).2 * (coord y).1 : ℤ) : ℚ) := by
          push_cast; rw [← hiz, ← hrx, ← hry, ← hix, ← hiy]
          change (x.1 * y.1 : QSqrt2).im = _; simp [QuadraticAlgebra.im_mul]
        exact_mod_cast hq
      have h16 : (16 : ZMod 7) = 2 := by
        have h7 : (7 : ZMod 7) = 0 := ZMod.natCast_self 7
        calc (16 : ZMod 7) = 2 * (7 : ZMod 7) + 2 := by ring
          _ = 2 := by rw [h7]; ring
      simp only [hc, hd, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      calc ((coord x).1 : ZMod 7) * (coord y).1 + 2 * (coord x).2 * (coord y).2 +
              4 * ((coord x).1 * (coord y).2 + (coord x).2 * (coord y).1)
          = ((coord x).1 : ZMod 7) * (coord y).1 + 16 * (coord x).2 * (coord y).2 +
              4 * ((coord x).1 * (coord y).2 + (coord x).2 * (coord y).1) := by rw [h16]
        _ = (((coord x).1 : ZMod 7) + 4 * (coord x).2) *
              (((coord y).1 : ZMod 7) + 4 * (coord y).2) := by ring }

private lemma mod7Hom_mkInt (c d : ℤ) :
    mod7Hom (mkInt c d) = (c : ZMod 7) + 4 * (d : ZMod 7) := by
  let _ : Field QSqrt2 := qsqrt2Field
  let a : ℤ := (isIntegral_qsqrt2_coords (mkInt c d).2).choose
  let b : ℤ := (isIntegral_qsqrt2_coords (mkInt c d).2).choose_spec.choose
  have hspec : ((mkInt c d).1 : QSqrt2).re = (a : ℚ) ∧ ((mkInt c d).1 : QSqrt2).im = (b : ℚ) :=
    (isIntegral_qsqrt2_coords (mkInt c d).2).choose_spec.choose_spec
  have hr : (c : ℚ) = (a : ℚ) := hspec.1
  have hi : (d : ℚ) = (b : ℚ) := hspec.2
  have ha : a = c := by exact_mod_cast hr.symm
  have hb : b = d := by exact_mod_cast hi.symm
  change (a : ZMod 7) + 4 * (b : ZMod 7) = (c : ZMod 7) + 4 * (d : ZMod 7)
  rw [ha, hb]

private lemma zmod7_sq_add_one_ne_zero (z : ZMod 7) : z ^ 2 + 1 ≠ 0 := by
  have hval : z = (z.val : ZMod 7) := (ZMod.natCast_zmod_val z).symm
  have _ : z.val < 7 := ZMod.val_lt z
  have hchk : ∀ k : ℕ, ¬ (7 ∣ k ^ 2 + 1) → ((k : ZMod 7) ^ 2 + 1) ≠ 0 := by
    intro k hk hc
    have hc' : ((k ^ 2 + 1 : ℕ) : ZMod 7) = 0 := by push_cast; exact hc
    exact hk ((ZMod.natCast_eq_zero_iff (k ^ 2 + 1) 7).mp hc')
  rw [hval]
  interval_cases z.val <;> exact hchk _ (by omega)

/-! ## Section 2: Center of `SL₂(R)` and counterexample matrices in `SL₂(ℤ[√2])` -/

private lemma center_sl2_eq_pm_one {R : Type} [CommRing R] [IsDomain R]
    (Z : Matrix.SpecialLinearGroup (Fin 2) R)
    (hZ : Z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R)) :
    Z = 1 ∨ Z = -1 := by
  rw [Subgroup.mem_center_iff] at hZ
  let E12 : Matrix.SpecialLinearGroup (Fin 2) R := ⟨!![1, 1; 0, 1], by simp⟩
  let E21 : Matrix.SpecialLinearGroup (Fin 2) R := ⟨!![1, 0; 1, 1], by simp⟩
  have h12 : E12.1 * Z.1 = Z.1 * E12.1 := congrArg Subtype.val (hZ E12)
  have h21 : E21.1 * Z.1 = Z.1 * E21.1 := congrArg Subtype.val (hZ E21)
  have hc : Z.1 1 0 = 0 := by
    have := congrFun (congrFun h12 0) 0
    simp [E12, Matrix.mul_apply] at this
    exact this
  have had : Z.1 0 0 = Z.1 1 1 := by
    have := congrFun (congrFun h12 0) 1
    simp [E12, Matrix.mul_apply] at this
    linear_combination -this
  have hb : Z.1 0 1 = 0 := by
    have := congrFun (congrFun h21 0) 0
    simp [E21, Matrix.mul_apply] at this
    exact this
  have hdet : Z.1 0 0 * Z.1 0 0 = 1 := by
    have hd := Z.2
    rw [Matrix.det_fin_two, ← had, hb, hc, mul_zero, sub_zero] at hd
    exact hd
  have hpm : Z.1 0 0 = 1 ∨ Z.1 0 0 = -1 := by
    have : (Z.1 0 0 - 1) * (Z.1 0 0 + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases hpm with ha | ha
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, ← had, hb, hc]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, ← had, hb, hc]

private lemma quotient_mk_eq_iff_pm {R : Type} [CommRing R] [IsDomain R]
    (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    (QuotientGroup.mk A : PSL2 R) = QuotientGroup.mk B ↔ A = B ∨ A = -B := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    rcases center_sl2_eq_pm_one (A⁻¹ * B) h with h1 | h2
    · left; exact inv_mul_eq_one.mp h1
    · right
      have : B = A * (-1) := eq_mul_of_inv_mul_eq h2
      ext i j
      have hij := congrFun (congrFun (congrArg Subtype.val this) i) j
      simp at hij
      simp [hij]
  · rintro (rfl | rfl)
    · simp
    · rw [Subgroup.mem_center_iff]
      intro M
      ext i j
      have hneg : ((-B)⁻¹ * B).1 = (-1 : Matrix (Fin 2) (Fin 2) R) := by
        have : (-B)⁻¹ * B = (-1 : Matrix.SpecialLinearGroup (Fin 2) R) := by
          apply mul_left_cancel (a := -B)
          rw [mul_inv_cancel_left]
          ext a b; simp
        rw [this]; rfl
      change (M.1 * ((-B)⁻¹ * B).1) i j = (((-B)⁻¹ * B).1 * M.1) i j
      rw [hneg]
      simp

private noncomputable def unitU : OK := mkInt 99 70

private noncomputable def unitV : OK := mkInt 99 (-70)

private lemma unitU_mul_unitV : unitU * unitV = 1 := by
  apply ok_ext
  · change (99 : ℚ) * 99 + 2 * 70 * (-70) = 1; norm_num
  · change (99 : ℚ) * (-70) + 70 * 99 + 0 * 70 * (-70) = 0; norm_num

private lemma unitU_sub_unitV : unitU - unitV = mkInt 0 140 := by
  apply ok_ext
  · change (99 : ℚ) - 99 = 0; norm_num
  · change (70 : ℚ) - (-70) = 140; norm_num

private lemma mkInt_add (a b c d : ℤ) : mkInt a b + mkInt c d = mkInt (a + c) (b + d) := by
  apply ok_ext
  · change (a : ℚ) + (c : ℚ) = ((a + c : ℤ) : ℚ); push_cast; rfl
  · change (b : ℚ) + (d : ℚ) = ((b + d : ℤ) : ℚ); push_cast; rfl

private lemma mkInt_mul (a b c d : ℤ) :
    mkInt a b * mkInt c d = mkInt (a * c + 2 * b * d) (a * d + b * c) := by
  apply ok_ext
  · change (a : ℚ) * c + 2 * b * d = ((a * c + 2 * b * d : ℤ) : ℚ); push_cast; rfl
  · change (a : ℚ) * d + b * c + 0 * b * d = ((a * d + b * c : ℤ) : ℚ); push_cast; ring

private lemma mkInt_neg (a b : ℤ) : -mkInt a b = mkInt (-a) (-b) := by
  apply ok_ext
  · change -(a : ℚ) = ((-a : ℤ) : ℚ); push_cast; rfl
  · change -(b : ℚ) = ((-b : ℤ) : ℚ); push_cast; rfl

private lemma ok_zero_eq : (0 : OK) = mkInt 0 0 := ok_ext rfl rfl

private lemma ok_one_eq : (1 : OK) = mkInt 1 0 := ok_ext rfl rfl

private lemma sigma_ok (c d : ℤ) :
    sigmaReal ((mkInt c d).1 : QSqrt2) = (c : ℝ) + (d : ℝ) * Real.sqrt 2 := by
  change (((c : ℤ) : ℚ) : ℝ) + (((d : ℤ) : ℚ) : ℝ) * Real.sqrt 2 = _
  simp

private lemma one_lt_sigma_unitU : (1 : ℝ) < sigmaReal (unitU.1 : QSqrt2) := by
  rw [unitU, sigma_ok]
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  push_cast
  linarith

private lemma matA0_det : Matrix.det !![unitU, (1 : OK); 0, unitV] = 1 := by
  simp [Matrix.det_fin_two, unitU_mul_unitV]

private noncomputable def matA0 : Matrix.SpecialLinearGroup (Fin 2) OK :=
  ⟨!![unitU, 1; 0, unitV], matA0_det⟩

private lemma matA0_inv_val : matA0⁻¹.1 = !![unitV, (-1 : OK); 0, unitU] := by
  let B : Matrix.SpecialLinearGroup (Fin 2) OK :=
    ⟨!![unitV, (-1 : OK); 0, unitU], by
      rw [Matrix.det_fin_two]
      simp [mul_comm unitV unitU, unitU_mul_unitV]⟩
  have hmul : matA0 * B = 1 := by
    apply Subtype.ext
    change matA0.1 * B.1 = (1 : Matrix (Fin 2) (Fin 2) OK)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA0, B, Matrix.mul_apply, unitU_mul_unitV, mul_comm unitV unitU]
  have hinv : matA0⁻¹ = B := mul_eq_one_iff_inv_eq.mp hmul
  exact congrArg Subtype.val hinv

private noncomputable def matS : Matrix.SpecialLinearGroup (Fin 2) OK :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

private lemma matS_inv_val : matS⁻¹.1 = !![(1 : OK), 0; -1, 1] := by
  let B : Matrix.SpecialLinearGroup (Fin 2) OK :=
    ⟨!![(1 : OK), 0; -1, 1], by simp [Matrix.det_fin_two]⟩
  have hmul : matS * B = 1 := by
    apply Subtype.ext
    change matS.1 * B.1 = (1 : Matrix (Fin 2) (Fin 2) OK)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matS, B, Matrix.mul_apply]
  have hinv : matS⁻¹ = B := mul_eq_one_iff_inv_eq.mp hmul
  exact congrArg Subtype.val hinv

private noncomputable def matA : Matrix.SpecialLinearGroup (Fin 2) OK := matS * matA0 * matS⁻¹

private lemma matA_val :
    matA.1 = !![mkInt 98 70, mkInt 1 0; mkInt (-1) 140, mkInt 100 (-70)] := by
  have hval : matA.1 = matS.1 * matA0.1 * matS⁻¹.1 := rfl
  rw [hval, matS_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matS, matA0, unitU, unitV, Matrix.mul_apply, ok_zero_eq, ok_one_eq, mkInt_neg,
      mkInt_mul, mkInt_add]

/-! ## Section 3: No element of order `2` in the normalizer `N_G(⟨g₀⟩)` -/

private lemma matA0_pow_entry (m : ℕ) : (matA0 ^ m).1 0 0 = unitU ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (matA0 ^ (m + 1)).1 0 0 = (matA0 ^ m).1 0 0 * matA0.1 0 0 +
        (matA0 ^ m).1 0 1 * matA0.1 1 0 := by
      change ((matA0 ^ m).1 * matA0.1) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, ih]
    simp [matA0, pow_succ]

private lemma g0_zpow_eq_one_iff (m : ℤ) :
    (QuotientGroup.mk matA0 : PSL2 OK) ^ m = 1 ↔ m = 0 := by
  let _ : Field QSqrt2 := qsqrt2Field
  have hu : (1 : ℝ) < sigmaReal (unitU.1 : QSqrt2) := one_lt_sigma_unitU
  have hpow_ne : ∀ k : ℕ, k ≠ 0 →
      (QuotientGroup.mk matA0 : PSL2 OK) ^ (k : ℤ) ≠ 1 := by
    intro k hk h1
    rw [zpow_natCast, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_one,
      quotient_mk_eq_iff_pm] at h1
    have hgt : (1 : ℝ) < (sigmaReal (unitU.1 : QSqrt2)) ^ k :=
      one_lt_pow₀ hu hk
    have hmap : sigmaReal (((matA0 ^ k).1 0 0).1 : QSqrt2) =
        (sigmaReal (unitU.1 : QSqrt2)) ^ k := by
      rw [matA0_pow_entry]
      have hsub : ∀ n : ℕ, ((unitU ^ n).1 : QSqrt2) = (unitU.1 : QSqrt2) ^ n := fun n => by
        induction n with
        | zero => rfl
        | succ r ihr =>
          rw [pow_succ, pow_succ]
          change (unitU ^ r).1 * unitU.1 = _
          rw [ihr]
      rw [hsub k, map_pow]
    rcases h1 with heq | heq
    · have h00 : (matA0 ^ k).1 0 0 = 1 := by rw [heq]; rfl
      rw [h00] at hmap
      change sigmaReal (1 : QSqrt2) = _ at hmap
      rw [map_one] at hmap
      linarith
    · have h00 : (matA0 ^ k).1 0 0 = -1 := by rw [heq]; rfl
      rw [h00] at hmap
      change sigmaReal (-(1 : QSqrt2)) = _ at hmap
      rw [map_neg, map_one] at hmap
      linarith
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · exfalso
    have hk : (-m).toNat ≠ 0 := by omega
    have hm_eq : m = -((-m).toNat : ℤ) := by omega
    rw [hm_eq, zpow_neg, inv_eq_one] at h
    exact hpow_ne (-m).toNat hk h
  · rfl
  · exfalso
    have hk : m.toNat ≠ 0 := by omega
    have hm_eq : m = (m.toNat : ℤ) := by omega
    rw [hm_eq] at h
    exact hpow_ne m.toNat hk h

private lemma no_involution_conjugating_matA0_inv
    (H : Matrix.SpecialLinearGroup (Fin 2) OK) (ε : OK) (hε : ε = 1 ∨ ε = -1) :
    H.1 * matA0.1 ≠ ε • (matA0⁻¹.1 * H.1) := by
  let _ : Field QSqrt2 := qsqrt2Field
  intro heq
  let α : OK := H.1 0 0
  let β : OK := H.1 0 1
  let γ : OK := H.1 1 0
  let δ : OK := H.1 1 1
  have hdet : α * δ - β * γ = 1 := by
    have hd := H.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  have he11 : α * unitU = ε * (unitV * α - γ) := by
    have := congrFun (congrFun heq 0) 0
    rw [matA0_inv_val] at this
    simp only [matA0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    change α * unitU + β * 0 = ε * (unitV * α + (-1) * γ) at this
    linear_combination this
  have he21 : γ * unitU = ε * (unitU * γ) := by
    have := congrFun (congrFun heq 1) 0
    rw [matA0_inv_val] at this
    simp only [matA0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    change γ * unitU + δ * 0 = ε * (0 * α + unitU * γ) at this
    linear_combination this
  have he22 : γ + δ * unitV = ε * (unitU * δ) := by
    have := congrFun (congrFun heq 1) 1
    rw [matA0_inv_val] at this
    simp only [matA0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    change γ * 1 + δ * unitV = ε * (0 * β + unitU * δ) at this
    linear_combination this
  have hu2_ne : unitU * unitU ≠ ε := by
    intro h2
    have hu := one_lt_sigma_unitU
    have hgt : (1 : ℝ) < sigmaReal (unitU.1 : QSqrt2) * sigmaReal (unitU.1 : QSqrt2) := by
      nlinarith
    have hmap : sigmaReal ((unitU * unitU).1 : QSqrt2) = sigmaReal (ε.1 : QSqrt2) :=
      congrArg (fun x : OK => sigmaReal (x.1 : QSqrt2)) h2
    have hmul : sigmaReal ((unitU * unitU).1 : QSqrt2) =
        sigmaReal (unitU.1 : QSqrt2) * sigmaReal (unitU.1 : QSqrt2) := map_mul sigmaReal _ _
    rw [hmul] at hmap
    rcases hε with rfl | rfl
    · have : sigmaReal ((1 : OK).1 : QSqrt2) = 1 := map_one sigmaReal
      linarith
    · have : sigmaReal ((-1 : OK).1 : QSqrt2) = -1 := by
        change sigmaReal (-(1 : QSqrt2)) = -1; simp
      linarith
  have hγ_ne : γ ≠ 0 := by
    intro hγ0
    rw [hγ0, sub_zero] at he11
    have hmul : α * (unitU * unitU - ε) = 0 := by
      calc α * (unitU * unitU - ε)
          = (α * unitU) * unitU - ε * α * (1 : OK) := by ring
        _ = (ε * (unitV * α)) * unitU - ε * α * (unitU * unitV) := by
            rw [he11, unitU_mul_unitV]
        _ = 0 := by ring
    have hα0 : α = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hu2_ne)
    rw [hα0, hγ0] at hdet
    simp at hdet
  have hε1 : ε = 1 := by
    have : γ * unitU * (1 - ε) = 0 := by
      calc γ * unitU * (1 - ε) = γ * unitU - ε * (unitU * γ) := by ring
        _ = 0 := by rw [he21, sub_self]
    have hu_ne : unitU ≠ 0 := fun h => by
      have := unitU_mul_unitV; rw [h, zero_mul] at this; exact zero_ne_one this
    have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero hγ_ne hu_ne)
    linear_combination -h0
  rw [hε1, one_mul] at he11 he22
  have hγ_eq : γ = (unitU - unitV) * δ := by linear_combination he22
  have huv_ne : unitU - unitV ≠ 0 := by
    rw [unitU_sub_unitV]
    intro h
    have : (140 : ℚ) = 0 := congrArg (fun x : OK => (x.1 : QSqrt2).im) h
    norm_num at this
  have hα_eq : α = -δ := by
    have : (unitU - unitV) * (α + δ) = 0 := by
      linear_combination he11 - he22
    have h0 := (mul_eq_zero.mp this).resolve_left huv_ne
    linear_combination h0
  rw [hα_eq, hγ_eq, unitU_sub_unitV] at hdet
  have hmod := congrArg mod7Hom hdet
  simp only [map_sub, map_mul, map_neg, map_one, mod7Hom_mkInt] at hmod
  have h140 : ((0 : ℤ) : ZMod 7) + 4 * ((140 : ℤ) : ZMod 7) = 0 := by
    have h7 : (7 : ZMod 7) = 0 := ZMod.natCast_self 7
    calc ((0 : ℤ) : ZMod 7) + 4 * ((140 : ℤ) : ZMod 7)
        = 80 * (7 : ZMod 7) := by push_cast; ring
      _ = 0 := by rw [h7, mul_zero]
  rw [h140] at hmod
  have hsq : (mod7Hom δ) ^ 2 + 1 = 0 := by linear_combination -hmod
  exact zmod7_sq_add_one_ne_zero (mod7Hom δ) hsq

private lemma no_order_two_commuting_matA0
    (H : Matrix.SpecialLinearGroup (Fin 2) OK) (ε : OK) (hε : ε = 1 ∨ ε = -1)
    (hcomm : H.1 * matA0.1 = ε • (matA0.1 * H.1))
    (η : OK) (hη : η = 1 ∨ η = -1) (hsq : H.1 * H.1 = η • (1 : Matrix (Fin 2) (Fin 2) OK)) :
    H = 1 ∨ H = -1 := by
  let _ : Field QSqrt2 := qsqrt2Field
  let α : OK := H.1 0 0
  let β : OK := H.1 0 1
  let γ : OK := H.1 1 0
  let δ : OK := H.1 1 1
  have he21 : γ * unitU = ε * (unitV * γ) := by
    have := congrFun (congrFun hcomm 1) 0
    simp only [matA0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    simpa [γ] using this
  have hu2_ne : unitU * unitU ≠ ε := by
    intro h2
    have hu := one_lt_sigma_unitU
    have hmap : sigmaReal (unitU.1 : QSqrt2) * sigmaReal (unitU.1 : QSqrt2) =
        sigmaReal (ε.1 : QSqrt2) := by
      have h0 := congrArg (fun x : OK => sigmaReal (x.1 : QSqrt2)) h2
      change sigmaReal (unitU.1 * unitU.1) = sigmaReal ε.1 at h0
      rwa [map_mul] at h0
    rcases hε with rfl | rfl
    · have : sigmaReal ((1 : OK).1 : QSqrt2) = 1 := map_one sigmaReal
      nlinarith
    · have : sigmaReal ((-1 : OK).1 : QSqrt2) = -1 := by
        change sigmaReal (-(1 : QSqrt2)) = -1; simp
      nlinarith
  have hγ0 : γ = 0 := by
    have hmul : γ * (unitU * unitU - ε) = 0 := by
      calc γ * (unitU * unitU - ε)
          = (γ * unitU) * unitU - ε * γ * (1 : OK) := by ring
        _ = (ε * (unitV * γ)) * unitU - ε * γ * (unitU * unitV) := by
            rw [he21, unitU_mul_unitV]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hu2_ne)
  have hdet : α * δ = 1 := by
    have hd := H.2
    rw [Matrix.det_fin_two] at hd
    change α * δ - β * γ = 1 at hd
    rw [hγ0, mul_zero, sub_zero] at hd
    exact hd
  have hα2 : α * α = η := by
    have := congrFun (congrFun hsq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one] at this
    change α * α + β * γ = η at this
    rwa [hγ0, mul_zero, add_zero] at this
  have hη1 : η = 1 := by
    rcases hη with rfl | rfl
    · rfl
    · exfalso
      have hmap : sigmaReal (α.1 : QSqrt2) * sigmaReal (α.1 : QSqrt2) = -1 := by
        have h0 := congrArg (fun x : OK => sigmaReal (x.1 : QSqrt2)) hα2
        change sigmaReal (α.1 * α.1) = sigmaReal (-(1 : QSqrt2)) at h0
        simpa [map_mul] using h0
      nlinarith [sq_nonneg (sigmaReal (α.1 : QSqrt2))]
  rw [hη1] at hα2
  have hα_pm : α = 1 ∨ α = -1 := by
    have : (α - 1) * (α + 1) = 0 := by linear_combination hα2
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hβ_eq : (α + δ) * β = 0 := by
    have := congrFun (congrFun hsq 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at this
    have h01 : (1 : Matrix (Fin 2) (Fin 2) OK) 0 1 = 0 := by simp
    rw [h01, mul_zero] at this
    change α * β + β * δ = 0 at this
    linear_combination this
  have htwo_ne : (2 : OK) ≠ 0 := fun h => by
    have : (2 : ℚ) = 0 := congrArg (fun x : OK => (x.1 : QSqrt2).re) h
    norm_num at this
  rcases hα_pm with hα1 | hα1
  · left
    have hδ1 : δ = 1 := by rw [hα1, one_mul] at hdet; exact hdet
    have hβ0 : β = 0 := by
      rw [hα1, hδ1] at hβ_eq
      exact (mul_eq_zero.mp (show (2 : OK) * β = 0 by linear_combination hβ_eq)).resolve_left
        htwo_ne
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact hα1
    · exact hβ0
    · exact hγ0
    · exact hδ1
  · right
    have hδ1 : δ = -1 := by rw [hα1] at hdet; linear_combination -hdet
    have hβ0 : β = 0 := by
      rw [hα1, hδ1] at hβ_eq
      have : (2 : OK) * β = 0 := by linear_combination -hβ_eq
      exact (mul_eq_zero.mp this).resolve_left htwo_ne
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact hα1
    · change β = -(0 : OK); rw [hβ0, neg_zero]
    · change γ = -(0 : OK); rw [hγ0, neg_zero]
    · exact hδ1

private lemma no_order_two_in_normalizer_g0 :
    ¬ ∃ h ∈ Subgroup.normalizer
          (Subgroup.zpowers (QuotientGroup.mk matA0 : PSL2 OK) : Set (PSL2 OK)),
        orderOf h = 2 := by
  let g₀ : PSL2 OK := QuotientGroup.mk matA0
  rintro ⟨h, hnorm, hord⟩
  obtain ⟨H, rfl⟩ := QuotientGroup.mk_surjective h
  have hnorm' := Subgroup.mem_normalizer_iff.mp hnorm
  have h1 : QuotientGroup.mk H * g₀ * (QuotientGroup.mk H)⁻¹ ∈ Subgroup.zpowers g₀ :=
    (hnorm' g₀).mp (Subgroup.mem_zpowers g₀)
  have hnorm_inv := Subgroup.mem_normalizer_iff.mp
    ((Subgroup.normalizer (Subgroup.zpowers g₀ : Set (PSL2 OK))).inv_mem hnorm)
  have h2 : (QuotientGroup.mk H)⁻¹ * g₀ * QuotientGroup.mk H ∈ Subgroup.zpowers g₀ := by
    simpa using (hnorm_inv g₀).mp (Subgroup.mem_zpowers g₀)
  rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨m, hm⟩
  rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨m', hm'⟩
  have hconj_pow : ∀ k : ℤ,
      QuotientGroup.mk H * g₀ ^ k * (QuotientGroup.mk H)⁻¹ = (g₀ ^ m) ^ k := fun k => by
    have hmul : (MulAut.conj (QuotientGroup.mk H)) (g₀ ^ k) =
        ((MulAut.conj (QuotientGroup.mk H)) g₀) ^ k := map_zpow _ g₀ k
    simpa [MulAut.conj_apply, hm.symm] using hmul
  have hmm' : m * m' = 1 := by
    have heq : g₀ ^ (m * m') = g₀ := by
      rw [zpow_mul, ← hconj_pow m', hm']
      group
    have h0 : g₀ ^ (m * m' - 1) = 1 := by
      rw [zpow_sub, zpow_one, heq, mul_inv_cancel]
    have := (g0_zpow_eq_one_iff (m * m' - 1)).mp h0
    omega
  have hm_pm : m = 1 ∨ m = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmm'
  rcases hm_pm with rfl | rfl
  · -- Commuting case: `H * matA0 = ± matA0 * H`.
    have hcomm_q : QuotientGroup.mk (H * matA0) = (QuotientGroup.mk (matA0 * H) : PSL2 OK) := by
      have : QuotientGroup.mk H * g₀ = g₀ * QuotientGroup.mk H :=
        eq_mul_of_mul_inv_eq (by simpa using hm.symm)
      simpa [g₀, QuotientGroup.mk_mul] using this
    have ⟨ε, hε, hcomm⟩ :
        ∃ ε : OK, (ε = 1 ∨ ε = -1) ∧ H.1 * matA0.1 = ε • (matA0.1 * H.1) := by
      rcases (quotient_mk_eq_iff_pm _ _).mp hcomm_q with hp | hn
      · exact ⟨1, Or.inl rfl, by simpa using congrArg Subtype.val hp⟩
      · exact ⟨-1, Or.inr rfl, by simpa using congrArg Subtype.val hn⟩
    have hsq_q : (QuotientGroup.mk (H * H) : PSL2 OK) = QuotientGroup.mk 1 := by
      have hp := pow_orderOf_eq_one (QuotientGroup.mk H : PSL2 OK)
      rw [hord] at hp
      simpa [sq, QuotientGroup.mk_mul, QuotientGroup.mk_one] using hp
    have ⟨η, hη, hsq⟩ :
        ∃ η : OK, (η = 1 ∨ η = -1) ∧ H.1 * H.1 = η • (1 : Matrix (Fin 2) (Fin 2) OK) := by
      rcases (quotient_mk_eq_iff_pm _ _).mp hsq_q with hp | hn
      · exact ⟨1, Or.inl rfl, by simpa using congrArg Subtype.val hp⟩
      · exact ⟨-1, Or.inr rfl, by simpa using congrArg Subtype.val hn⟩
    have hH1 : (QuotientGroup.mk H : PSL2 OK) = 1 := by
      rw [← QuotientGroup.mk_one, quotient_mk_eq_iff_pm]
      exact no_order_two_commuting_matA0 H ε hε hcomm η hη hsq
    rw [hH1, orderOf_one] at hord
    omega
  · -- Inverting case: `H * matA0 = ± matA0⁻¹ * H`, ruled out modulo `7`.
    have hinv_q : QuotientGroup.mk (H * matA0) = (QuotientGroup.mk (matA0⁻¹ * H) : PSL2 OK) := by
      have : QuotientGroup.mk H * g₀ = g₀⁻¹ * QuotientGroup.mk H :=
        eq_mul_of_mul_inv_eq (by simpa using hm.symm)
      simpa [g₀, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this
    rcases (quotient_mk_eq_iff_pm _ _).mp hinv_q with hp | hn
    · exact no_involution_conjugating_matA0_inv H 1 (Or.inl rfl)
        (by simpa using congrArg Subtype.val hp)
    · exact no_involution_conjugating_matA0_inv H (-1) (Or.inr rfl)
        (by simpa using congrArg Subtype.val hn)

/-! ## Section 4: Hyperbolicity and the two `K`-rational fixed points of `g = [S A₀ S⁻¹]` -/

private lemma mobiusComplex_neg_eq {K : Type} [Field K] [NumberField K] (σ : K →+* ℝ)
    (B : Matrix.SpecialLinearGroup (Fin 2) (NumberField.RingOfIntegers K)) (z : ℂ) :
    mobiusComplex σ (-B) z = mobiusComplex σ B z := by
  have hneg : ∀ a : NumberField.RingOfIntegers K,
      (σ ((-a : NumberField.RingOfIntegers K) : K) : ℂ) = -(σ (a : K) : ℂ) := fun a => by
    change (σ (-(a : K)) : ℂ) = _; simp
  unfold mobiusComplex
  change ((σ ((-B.1 0 0 : NumberField.RingOfIntegers K) : K) : ℂ) * z +
      (σ ((-B.1 0 1 : NumberField.RingOfIntegers K) : K) : ℂ)) /
      ((σ ((-B.1 1 0 : NumberField.RingOfIntegers K) : K) : ℂ) * z +
      (σ ((-B.1 1 1 : NumberField.RingOfIntegers K) : K) : ℂ)) = _
  rw [hneg, hneg, hneg, hneg]
  have hn : -(σ (B.1 0 0 : K) : ℂ) * z + -(σ (B.1 0 1 : K) : ℂ) =
      -((σ (B.1 0 0 : K) : ℂ) * z + (σ (B.1 0 1 : K) : ℂ)) := by ring
  have hd : -(σ (B.1 1 0 : K) : ℂ) * z + -(σ (B.1 1 1 : K) : ℂ) =
      -((σ (B.1 1 0 : K) : ℂ) * z + (σ (B.1 1 1 : K) : ℂ)) := by ring
  rw [hn, hd, neg_div_neg_eq]

private lemma mobiusBoundary_neg_eq {K : Type} [Field K] [NumberField K] (σ : K →+* ℝ)
    (B : Matrix.SpecialLinearGroup (Fin 2) (NumberField.RingOfIntegers K)) (p : Option ℝ) :
    mobiusBoundary σ (-B) p = mobiusBoundary σ B p := by
  have hneg : ∀ a : NumberField.RingOfIntegers K,
      σ ((-a : NumberField.RingOfIntegers K) : K) = -σ (a : K) := fun a => by
    change σ (-(a : K)) = _; simp
  cases p with
  | none =>
    simp only [mobiusBoundary]
    have h10 : (-B).1 1 0 = -B.1 1 0 := rfl
    have h00 : (-B).1 0 0 = -B.1 0 0 := rfl
    simp only [h10, h00, hneg, neg_eq_zero, neg_div_neg_eq]
  | some x =>
    simp only [mobiusBoundary]
    have h00 : (-B).1 0 0 = -B.1 0 0 := rfl
    have h01 : (-B).1 0 1 = -B.1 0 1 := rfl
    have h10 : (-B).1 1 0 = -B.1 1 0 := rfl
    have h11 : (-B).1 1 1 = -B.1 1 1 := rfl
    have hd : -σ (B.1 1 0 : K) * x + -σ (B.1 1 1 : K) =
        -(σ (B.1 1 0 : K) * x + σ (B.1 1 1 : K)) := by ring
    have hn : -σ (B.1 0 0 : K) * x + -σ (B.1 0 1 : K) =
        -(σ (B.1 0 0 : K) * x + σ (B.1 0 1 : K)) := by ring
    simp only [h00, h01, h10, h11, hneg, hd, hn, neg_eq_zero, neg_div_neg_eq]

private noncomputable def fixPt1 : QSqrt2 := ⟨1, 0⟩

private noncomputable def fixPt2 : QSqrt2 := ⟨-1 / 39199, -140 / 39199⟩

private lemma matA_real_entries :
    let _ : Field QSqrt2 := qsqrt2Field
    let _ : NumberField QSqrt2 := qsqrt2_numberField
    let s : ℝ := Real.sqrt 2
    sigmaReal (matA.1 0 0 : QSqrt2) = 98 + 70 * s ∧
    sigmaReal (matA.1 0 1 : QSqrt2) = 1 ∧
    sigmaReal (matA.1 1 0 : QSqrt2) = -1 + 140 * s ∧
    sigmaReal (matA.1 1 1 : QSqrt2) = 100 - 70 * s := by
  let _ : Field QSqrt2 := qsqrt2Field
  let _ : NumberField QSqrt2 := qsqrt2_numberField
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := sigma_ok 98 70
    rw [matA_val]; change sigmaReal (mkInt 98 70).1 = _; rw [h]; push_cast; ring
  · have h := sigma_ok 1 0
    rw [matA_val]; change sigmaReal (mkInt 1 0).1 = _; rw [h]; push_cast; ring
  · have h := sigma_ok (-1) 140
    rw [matA_val]; change sigmaReal (mkInt (-1) 140).1 = _; rw [h]; push_cast; ring
  · have h := sigma_ok 100 (-70)
    rw [matA_val]; change sigmaReal (mkInt 100 (-70)).1 = _; rw [h]; push_cast; ring

private lemma matA_c_pos : (0 : ℝ) < -1 + 140 * Real.sqrt 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma matA_quadratic_factor (x : ℝ) :
    let s : ℝ := Real.sqrt 2
    let x₂ : ℝ := (-1 - 140 * s) / 39199
    (-1 + 140 * s) * x ^ 2 + ((100 - 70 * s) - (98 + 70 * s)) * x - 1 =
      (-1 + 140 * s) * (x - 1) * (x - x₂) := by
  intro s x₂
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (-1 + 140 * s) * x₂ = -1 := by
    dsimp only [x₂]
    have : (-1 + 140 * s) * (-1 - 140 * s) = 1 - 19600 * s ^ 2 := by ring
    field_simp
    linarith
  calc (-1 + 140 * s) * x ^ 2 + ((100 - 70 * s) - (98 + 70 * s)) * x - 1
      = (-1 + 140 * s) * x ^ 2 - ((-1 + 140 * s) + (-1 + 140 * s) * x₂) * x +
          (-1 + 140 * s) * x₂ := by rw [hprod]; ring
    _ = (-1 + 140 * s) * (x - 1) * (x - x₂) := by ring

private lemma g_isHyperbolic_and_fixes :
    let _ : Field QSqrt2 := qsqrt2Field
    let _ : NumberField QSqrt2 := qsqrt2_numberField
    let g : PSL2 OK := QuotientGroup.mk matA
    IsHyperbolic sigmaReal g ∧
      fixPt1 ≠ fixPt2 ∧
      FixesBoundary sigmaReal g (some (sigmaReal fixPt1)) ∧
      FixesBoundary sigmaReal g (some (sigmaReal fixPt2)) := by
  let _ : Field QSqrt2 := qsqrt2Field
  let _ : NumberField QSqrt2 := qsqrt2_numberField
  let g : PSL2 OK := QuotientGroup.mk matA
  let s : ℝ := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨ha, hb, hc, hd⟩ := matA_real_entries
  have hc_pos : (0 : ℝ) < -1 + 140 * s := matA_c_pos
  have hc_ne : (-1 + 140 * s : ℝ) ≠ 0 := hc_pos.ne'
  have hdet_r : (98 + 70 * s) * (100 - 70 * s) - 1 * (-1 + 140 * s) = 1 := by
    calc (98 + 70 * s) * (100 - 70 * s) - 1 * (-1 + 140 * s)
        = 9801 - 4900 * s ^ 2 := by ring
      _ = 1 := by rw [hs2]; norm_num
  have hx1_val : sigmaReal fixPt1 = 1 := by
    change ((1 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * Real.sqrt 2 = 1; simp
  have hx2_val : sigmaReal fixPt2 = (-1 - 140 * s) / 39199 := by
    change ((-1 / 39199 : ℚ) : ℝ) + ((-140 / 39199 : ℚ) : ℝ) * s = (-1 - 140 * s) / 39199
    push_cast; ring
  have hfixB_iff : ∀ p : Option ℝ,
      FixesBoundary sigmaReal g p ↔
        p = some (sigmaReal fixPt1) ∨ p = some (sigmaReal fixPt2) := by
    intro p
    have hrep : FixesBoundary sigmaReal g p ↔ mobiusBoundary sigmaReal matA p = p := by
      refine ⟨?_, fun h => ⟨matA, rfl, h⟩⟩
      rintro ⟨B, hBg, hBp⟩
      rcases (quotient_mk_eq_iff_pm B matA).mp hBg with rfl | rfl
      · exact hBp
      · rwa [mobiusBoundary_neg_eq] at hBp
    rw [hrep, hx1_val, hx2_val]
    cases p with
    | none =>
      have hc_ne' : (-1 + 140 * Real.sqrt 2 : ℝ) ≠ 0 := hc_ne
      simp [mobiusBoundary, hc, if_neg hc_ne']
    | some x =>
      simp only [mobiusBoundary, ha, hb, hc, hd, Option.some.injEq]
      by_cases hden : (-1 + 140 * s) * x + (100 - 70 * s) = 0
      · have hden' : (-1 + 140 * Real.sqrt 2) * x + (100 - 70 * Real.sqrt 2) = 0 := hden
        rw [if_pos hden']
        simp only [reduceCtorEq, false_iff]
        intro hroot
        have hq0 : (-1 + 140 * s) * x ^ 2 + ((100 - 70 * s) - (98 + 70 * s)) * x - 1 = 0 := by
          rw [matA_quadratic_factor]
          rcases hroot with rfl | rfl <;> ring
        have hnum : (98 + 70 * s) * x + 1 = 0 := by
          calc (98 + 70 * s) * x + 1
              = x * ((-1 + 140 * s) * x + (100 - 70 * s)) -
                  ((-1 + 140 * s) * x ^ 2 + ((100 - 70 * s) - (98 + 70 * s)) * x - 1) := by ring
            _ = 0 := by rw [hden, hq0]; ring
        have h10 : (1 : ℝ) = 0 := by
          calc (1 : ℝ)
              = (98 + 70 * s) * (100 - 70 * s) - 1 * (-1 + 140 * s) := hdet_r.symm
            _ = (98 + 70 * s) * ((-1 + 140 * s) * x + (100 - 70 * s)) -
                  (-1 + 140 * s) * ((98 + 70 * s) * x + 1) := by ring
            _ = 0 := by rw [hden, hnum]; ring
        norm_num at h10
      · have hden' : (-1 + 140 * Real.sqrt 2) * x + (100 - 70 * Real.sqrt 2) ≠ 0 := hden
        rw [if_neg hden']
        simp only [Option.some.injEq, div_eq_iff hden']
        constructor
        · intro heq
          have hq0 : (-1 + 140 * s) * x ^ 2 + ((100 - 70 * s) - (98 + 70 * s)) * x - 1 = 0 := by
            linarith
          rw [matA_quadratic_factor] at hq0
          rcases mul_eq_zero.mp hq0 with h12 | h3
          · left
            have := (mul_eq_zero.mp h12).resolve_left hc_ne
            linarith
          · right; linarith
        · intro hroot
          have hq0 : (-1 + 140 * s) * x ^ 2 + ((100 - 70 * s) - (98 + 70 * s)) * x - 1 = 0 := by
            rw [matA_quadratic_factor]
            rcases hroot with rfl | rfl <;> ring
          linarith
  have hno_uhp : ∀ z : ℂ, 0 < z.im → ¬ FixesComplex sigmaReal g z := by
    intro z hzim ⟨B, hBg, hBz⟩
    have hAz : mobiusComplex sigmaReal matA z = z := by
      rcases (quotient_mk_eq_iff_pm B matA).mp hBg with rfl | rfl
      · exact hBz
      · rwa [mobiusComplex_neg_eq] at hBz
    unfold mobiusComplex at hAz
    rw [ha, hb, hc, hd] at hAz
    have hden_ne : ((-1 + 140 * s : ℝ) : ℂ) * z + ((100 - 70 * s : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at him
      exact (mul_ne_zero hc_ne hzim.ne') him
    rw [div_eq_iff hden_ne] at hAz
    let x₂ : ℝ := (-1 - 140 * s) / 39199
    have hprod_c : ((-1 + 140 * s : ℝ) : ℂ) * (x₂ : ℂ) = -1 := by
      have hr : (-1 + 140 * s) * x₂ = -1 := by
        dsimp only [x₂]
        have : (-1 + 140 * s) * (-1 - 140 * s) = 1 - 19600 * s ^ 2 := by ring
        field_simp; linarith
      exact_mod_cast hr
    have hfac : ((-1 + 140 * s : ℝ) : ℂ) * (z - 1) * (z - (x₂ : ℂ)) = 0 := by
      have hq : ((-1 + 140 * s : ℝ) : ℂ) * z ^ 2 +
          (((100 - 70 * s : ℝ) : ℂ) - ((98 + 70 * s : ℝ) : ℂ)) * z - 1 = 0 := by
        rw [Complex.ofReal_one] at hAz
        linear_combination -hAz
      have hid : ((-1 + 140 * s : ℝ) : ℂ) * (z - 1) * (z - (x₂ : ℂ)) =
          ((-1 + 140 * s : ℝ) : ℂ) * z ^ 2 +
            (((100 - 70 * s : ℝ) : ℂ) - ((98 + 70 * s : ℝ) : ℂ)) * z - 1 := by
        have h1 : (((100 - 70 * s : ℝ) : ℂ) - ((98 + 70 * s : ℝ) : ℂ)) =
            (2 : ℂ) - 140 * (s : ℂ) := by push_cast; ring
        have h2 : ((-1 + 140 * s : ℝ) : ℂ) = (-1 : ℂ) + 140 * (s : ℂ) := by push_cast; ring
        calc ((-1 + 140 * s : ℝ) : ℂ) * (z - 1) * (z - (x₂ : ℂ))
            = ((-1 + 140 * s : ℝ) : ℂ) * z ^ 2 -
                (((-1 + 140 * s : ℝ) : ℂ) + ((-1 + 140 * s : ℝ) : ℂ) * (x₂ : ℂ)) * z +
                ((-1 + 140 * s : ℝ) : ℂ) * (x₂ : ℂ) := by ring
          _ = ((-1 + 140 * s : ℝ) : ℂ) * z ^ 2 +
                (((100 - 70 * s : ℝ) : ℂ) - ((98 + 70 * s : ℝ) : ℂ)) * z - 1 := by
              rw [hprod_c, h1, h2]; ring
      rw [hid, hq]
    have hc_c : ((-1 + 140 * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
    rcases mul_eq_zero.mp hfac with h12 | h3
    · have hz1 : z = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hc_c)
      rw [hz1] at hzim; simp at hzim
    · have hz2 : z = (x₂ : ℂ) := sub_eq_zero.mp h3
      rw [hz2] at hzim; simp at hzim
  have hne_pts : fixPt1 ≠ fixPt2 := fun h => by
    have : (1 : ℚ) = -1 / 39199 := congrArg QuadraticAlgebra.re h
    norm_num at this
  have hne_opt : (some (sigmaReal fixPt1) : Option ℝ) ≠ some (sigmaReal fixPt2) := by
    intro h
    have hr : sigmaReal fixPt1 = sigmaReal fixPt2 := Option.some.inj h
    rw [hx1_val, hx2_val] at hr
    have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr (by norm_num)
    have : (-1 - 140 * s) / 39199 < (0 : ℝ) :=
      div_neg_of_neg_of_pos (by linarith) (by norm_num)
    linarith
  have hset : {p : Option ℝ | FixesBoundary sigmaReal g p} =
      {some (sigmaReal fixPt1), some (sigmaReal fixPt2)} := by
    ext p; simp [hfixB_iff]
  have hncard : {p : Option ℝ | FixesBoundary sigmaReal g p}.ncard = 2 := by
    rw [hset, Set.ncard_pair hne_opt]
  exact ⟨⟨hno_uhp, hncard⟩, hne_pts,
    (hfixB_iff _).mpr (Or.inl rfl), (hfixB_iff _).mpr (Or.inr rfl)⟩

/-- Disproof of MathOverflow 262506: in `PSL₂(ℤ[√2])`, the hyperbolic element `g = [S A₀ S⁻¹]`
fixes two distinct elements of `ℚ(√2)`, yet the normalizer of `⟨g⟩` contains no element of order
`2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262506.main) := by
  intro hmain
  let _ : Field QSqrt2 := qsqrt2Field
  let _ : NumberField QSqrt2 := qsqrt2_numberField
  let _ : NumberField.IsTotallyReal QSqrt2 := qsqrt2_isTotallyReal
  let g₀ : PSL2 OK := QuotientGroup.mk matA0
  let sG : PSL2 OK := QuotientGroup.mk matS
  let g : PSL2 OK := QuotientGroup.mk matA
  have hgs : g = sG * g₀ * sG⁻¹ := by
    simp [g, g₀, sG, matA, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  obtain ⟨hhyp, hne, hf1, hf2⟩ := g_isHyperbolic_and_fixes
  obtain ⟨h, hnorm, hord⟩ := hmain QSqrt2 sigmaReal g hhyp ⟨fixPt1, fixPt2, hne, hf1, hf2⟩
  refine no_order_two_in_normalizer_g0 ⟨sG⁻¹ * h * sG, ?_, ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro x
    have hnorm' := Subgroup.mem_normalizer_iff.mp hnorm (sG * x * sG⁻¹)
    have hmem : ∀ y : PSL2 OK, sG * y * sG⁻¹ ∈ Subgroup.zpowers g ↔ y ∈ Subgroup.zpowers g₀ := by
      intro y
      simp only [Subgroup.mem_zpowers_iff]
      have hpow : ∀ k : ℤ, g ^ k = sG * g₀ ^ k * sG⁻¹ := fun k => by
        have hm : (MulAut.conj sG) (g₀ ^ k) = ((MulAut.conj sG) g₀) ^ k := map_zpow _ g₀ k
        change sG * g₀ ^ k * sG⁻¹ = (sG * g₀ * sG⁻¹) ^ k at hm
        rw [← hgs] at hm
        exact hm.symm
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hpow] at hk
        calc g₀ ^ k = sG⁻¹ * (sG * g₀ ^ k * sG⁻¹) * sG := by group
          _ = sG⁻¹ * (sG * y * sG⁻¹) * sG := by rw [hk]
          _ = y := by group
      · rintro ⟨k, rfl⟩
        exact ⟨k, hpow k⟩
    have hconj : sG * ((sG⁻¹ * h * sG) * x * (sG⁻¹ * h * sG)⁻¹) * sG⁻¹ =
        h * (sG * x * sG⁻¹) * h⁻¹ := by group
    rw [← hmem x, ← hmem ((sG⁻¹ * h * sG) * x * (sG⁻¹ * h * sG)⁻¹), hconj]
    exact hnorm'
  · have heq : sG⁻¹ * h * sG = (MulAut.conj sG⁻¹).toMonoidHom h := by simp
    rw [heq, orderOf_injective (MulAut.conj sG⁻¹).toMonoidHom (MulAut.conj sG⁻¹).injective h]
    exact hord
