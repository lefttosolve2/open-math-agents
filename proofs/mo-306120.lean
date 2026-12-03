import OMAStatements.S_mo_306120

/- References:
Steffen Kionke, Rationality of power series whose coefficients are the ranks of a sequence of matrices, MathOverflow, 2018, https://mathoverflow.net/questions/306120
Coefficient extraction adapted from proofs/mo-431075.lean.
-/

open scoped BigOperators
open MvPolynomial

universe u

namespace MO306120

private theorem mul_mk_coeff (q : Polynomial ℚ) (f : ℕ → ℚ) {n : ℕ}
    (hn : q.natDegree ≤ n) :
    PowerSeries.coeff n (q.toPowerSeries * PowerSeries.mk f) =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * f (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro i hi hnot
  have hdeg : q.natDegree < i := by
    simp only [Finset.mem_range, not_lt] at hnot
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]

-- Subtract consecutive coefficient recurrences and isolate the leftmost step.
theorem no_rational_of_jumps (f : ℕ → ℚ) (C : ℕ → ℚ)
    (hj : ∀ D M : ℕ, ∃ q : ℕ, M ≤ q ∧ 0 < q ∧ f (q - 1) ≤ ((q : ℚ) - 1)^2 ∧
      f q = (q : ℚ)^2 ∧ ∀ j ≤ D, (q : ℚ)^2 ≤ f (q + j) ∧
         f (q + j) ≤ (q : ℚ)^2 + C D) :
    ¬ ∃ p q : Polynomial ℚ, q.coeff 0 ≠ 0 ∧
      q.toPowerSeries * PowerSeries.mk f = p.toPowerSeries := by
  rintro ⟨p, b, hb, heq⟩
  let d := b.natDegree
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (Polynomial.coeff_zero 0)
  have hbd : b.coeff d ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hb0
  let a (i : ℕ) := b.coeff i / b.coeff d
  have had : a d = 1 := div_self hbd
  have hrec (m : ℕ) (hm : p.natDegree < m) :
      ∑ i ∈ Finset.range (d + 1), a i * f (m + d - i) = 0 := by
    have h := congrArg (PowerSeries.coeff (m + d)) heq
    rw [mul_mk_coeff _ _ (show b.natDegree ≤ m + d by dsimp [d]; omega),
      Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h
    change (∑ i ∈ Finset.range (d + 1), b.coeff i * f (m + d - i)) = 0 at h
    simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, h, zero_div]
  let B := ∑ i ∈ Finset.range d, |a i| * C d
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨q, hq, hqpos, hleft, hmid, hright⟩ :=
    hj d (N + p.natDegree + 3)
  let m := q - 1
  have hm : p.natDegree < m := by dsimp [m]; omega
  have hq' : m + 1 = q := by dsimp [m]; omega
  have hstep (i : ℕ) (hi : i ∈ Finset.range d) :
      |f (m + 1 + d - i) - f (m + d - i)| ≤ C d := by
    have hi' := Finset.mem_range.mp hi
    have h1 : m + 1 + d - i = q + (d - i) := by omega
    have h2 : m + d - i = q + (d - i - 1) := by omega
    rw [h1, h2, abs_le]
    obtain ⟨hl₁, hu₁⟩ := hright (d - i) (by omega)
    obtain ⟨hl₂, hu₂⟩ := hright (d - i - 1) (by omega)
    constructor <;> linarith
  have hsum : ∑ i ∈ Finset.range (d + 1),
      a i * (f (m + 1 + d - i) - f (m + d - i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hrec (m + 1) (by omega),
      hrec m hm, sub_zero]
  rw [Finset.sum_range_succ, had, one_mul,
    show m + 1 + d - d = q by omega, show m + d - d = q - 1 by omega] at hsum
  have hbound : |∑ i ∈ Finset.range d,
      a i * (f (m + 1 + d - i) - f (m + d - i))| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hstep i hi) (abs_nonneg _)
  have hdif : f q - f (q - 1) ≤ B := by linarith [neg_abs_le (∑ i ∈ Finset.range d,
      a i * (f (m + 1 + d - i) - f (m + d - i)))]
  have hNq : (N : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast (show N + 1 ≤ q by omega)
  nlinarith


private theorem monomial_zero_of_le
    {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {σ : Type}
    (φ : MvPolynomial σ k →ₐ[k] A) {d e : σ →₀ ℕ} (hde : d ≤ e)
    (hd : φ (monomial d 1) = 0) : φ (monomial e 1) = 0 := by
  classical
  have hprod : monomial (e - d) (1 : k) * monomial d 1 = monomial e 1 := by
    rw [monomial_mul, tsub_add_cancel_of_le hde, one_mul]
  rw [← hprod, map_mul, hd, mul_zero]

private theorem span_monomials
    {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {σ : Type}
    {ι : Type} [Fintype ι]
    (φ : MvPolynomial σ k →ₐ[k] A) (hφ : Function.Surjective φ) (E : ι → σ →₀ ℕ)
    (hE : ∀ e, φ (monomial e 1) = 0 ∨ e ∈ Set.range E) :
    Module.Finite k A ∧ Module.finrank k A ≤ Fintype.card ι := by
  classical
  let v (i : ι) := φ (monomial (E i) 1)
  let L := Fintype.linearCombination k v
  have hL : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    apply top_unique
    intro x _
    clear ‹x ∈ ⊤›
    obtain ⟨p, rfl⟩ := hφ x
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
        exact (map_add φ p q).symm ▸ Submodule.add_mem _ hp hq
    | monomial e a =>
        have he : φ (monomial e a) = a • φ (monomial e 1) := by
          rw [Algebra.smul_def, ← φ.commutes a, ← map_mul]
          congr 1
          change monomial e a = C a * monomial e 1
          rw [C_mul_monomial, mul_one]
        rw [he]
        apply Submodule.smul_mem
        rcases hE e with hzero | ⟨j, rfl⟩
        · rw [hzero]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨j, rfl⟩
  exact ⟨Module.Finite.of_surjective L hL,
    (LinearMap.finrank_le_finrank_of_surjective hL).trans_eq
      (Module.finrank_fintype_fun_eq_card k)⟩

private noncomputable def powerIdeal (k : Type u) [Field k] (r n : ℕ) :
    Ideal (MvPolynomial (Fin r) k) :=
  Ideal.span (Set.range fun i => (X i : MvPolynomial (Fin r) k)^n)

private theorem pure_power_zero
    {k : Type u} [Field k] (r n : ℕ) (i : Fin r) :
    (Ideal.Quotient.mkₐ k (powerIdeal k r n) (X i))^n = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

private theorem finite_power_quotient (k : Type u) [Field k] (r n : ℕ) :
    Module.Finite k (MvPolynomial (Fin r) k ⧸ powerIdeal k r n) := by
  classical
  let φ := Ideal.Quotient.mkₐ k (powerIdeal k r n)
  let E (a : Fin r → Fin n) : Fin r →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => (a i).val
  refine (span_monomials φ (Ideal.Quotient.mkₐ_surjective _ _) E ?_).1
  intro e
  by_cases h : ∀ i, e i < n
  · exact Or.inr ⟨fun i => ⟨e i, h i⟩, Finsupp.equivFunOnFinite.symm_apply_apply e⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    left
    apply monomial_zero_of_le φ (Finsupp.single_le_iff.mpr hi)
    rw [← X_pow_eq_monomial, map_pow]
    exact pure_power_zero r n i

private abbrev K := ULift.{u} (ZMod 2)
private abbrev R := MvPolynomial (Fin 3) K.{u}

private noncomputable def g : R.{u} := X 0 + X 1 + X 2

private noncomputable def fullIdeal (n : ℕ) : Ideal R.{u} := powerIdeal K.{u} 3 n ⊔ Ideal.span {g.{u}}

private abbrev D (n : ℕ) := R.{u} ⧸ fullIdeal.{u} n

private noncomputable def xyz (n : ℕ) (i : Fin 3) : D.{u} n := Ideal.Quotient.mkₐ K.{u} (fullIdeal.{u} n) (X i)

private theorem xyz_pow (n : ℕ) (i : Fin 3) : xyz.{u} n i ^ n = 0 := by
  unfold xyz
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩ : X i ^ n ∈ powerIdeal K.{u} 3 n))

private theorem xyz_pow_of_le {n m : ℕ} (h : n ≤ m) (i : Fin 3) :
    xyz.{u} n i ^ m = 0 := by
  rw [← Nat.add_sub_of_le h, pow_add, xyz_pow.{u}, zero_mul]

private theorem xyz_add (n : ℕ) : xyz.{u} n 0 + xyz.{u} n 1 = xyz.{u} n 2 := by
  have hz : xyz.{u} n 0 + xyz.{u} n 1 + xyz.{u} n 2 = 0 := by
    have h : Ideal.Quotient.mkₐ K.{u} (fullIdeal.{u} n) g.{u} = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton g.{u})) : g.{u} ∈ fullIdeal.{u} n)
    simpa only [g, xyz, map_add] using h
  have hself (x : D.{u} n) : x + x = 0 := by
    rw [← two_mul, ← map_ofNat (algebraMap K.{u} (D.{u} n))]
    have hK : (2 : K.{u}) = 0 := by decide
    rw [hK, map_zero, zero_mul]
  calc
    xyz.{u} n 0 + xyz.{u} n 1 = (xyz.{u} n 0 + xyz.{u} n 1) + (xyz.{u} n 2 + xyz.{u} n 2) := by rw [hself, add_zero]
    _ = xyz.{u} n 2 := by rw [← add_assoc, hz, zero_add]

private abbrev P := MvPolynomial (Fin 2) K.{u}

private noncomputable def xyMap (n : ℕ) : P.{u} →ₐ[K.{u}] D.{u} n := aeval ![xyz.{u} n 0, xyz.{u} n 1]

private theorem xyMap_X0 (n : ℕ) : xyMap.{u} n (X 0) = xyz.{u} n 0 := by simp [xyMap]
private theorem xyMap_X1 (n : ℕ) : xyMap.{u} n (X 1) = xyz.{u} n 1 := by simp [xyMap]

private theorem xyMap_surjective (n : ℕ) : Function.Surjective (xyMap.{u} n) := by
  let liftZ : R.{u} →ₐ[K.{u}] P.{u} :=
    aeval ![(X 0 : P.{u}), X 1, X 0 + X 1]
  have hcomp : (xyMap.{u} n).comp liftZ = Ideal.Quotient.mkₐ K.{u} (fullIdeal.{u} n) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [liftZ, xyMap_X0, xyMap_X1, xyz]
    simpa [xyz] using xyz_add.{u} n
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K.{u} (fullIdeal.{u} n) z
  exact ⟨liftZ p, DFunLike.congr_fun hcomp p⟩

private noncomputable def xyExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem xyExp_apply_zero (a b : ℕ) : xyExp a b 0 = a := by simp [xyExp]
private theorem xyExp_apply_one (a b : ℕ) : xyExp a b 1 = b := by simp [xyExp]

private theorem xyExp_eta (e : Fin 2 →₀ ℕ) : xyExp (e 0) (e 1) = e := by
  ext i
  fin_cases i
  · exact xyExp_apply_zero _ _
  · exact xyExp_apply_one _ _

private theorem xyMap_monomial (n a b : ℕ) :
    xyMap.{u} n (monomial (xyExp a b) 1) = xyz.{u} n 0 ^ a * xyz.{u} n 1 ^ b := by
  conv_lhs => rw [xyExp, ← one_mul (1 : K.{u}), ← monomial_mul,
    ← X_pow_eq_monomial, ← X_pow_eq_monomial]
  rw [map_mul, map_pow, map_pow, xyMap_X0.{u}, xyMap_X1.{u}]

private theorem finite_dim_full (n : ℕ) :
    Module.Finite K.{u} (D.{u} n) ∧ Module.finrank K.{u} (D.{u} n) ≤ n ^ 2 := by
  let E (p : Fin n × Fin n) := xyExp p.1.val p.2.val
  have h := span_monomials.{u} (k := K.{u}) (A := D.{u} n) (xyMap.{u} n) (xyMap_surjective.{u} n) E ?_
  · simpa [pow_two] using h
  intro e
  rw [← xyExp_eta e]
  by_cases ha : e 0 < n
  · by_cases hb : e 1 < n
    · exact Or.inr ⟨(⟨e 0, ha⟩, ⟨e 1, hb⟩), rfl⟩
    · exact Or.inl (by rw [xyMap_monomial.{u}, xyz_pow_of_le.{u} (i := 1) (by omega : n ≤ e 1), mul_zero])
  · exact Or.inl (by rw [xyMap_monomial.{u}, xyz_pow_of_le.{u} (i := 0) (by omega : n ≤ e 0), zero_mul])


private theorem two_eq_zero (A : Type u) [CommRing A] [Algebra K.{u} A] : (2 : A) = 0 := by
  have h : (2 : K.{u}) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap K.{u} A) h

private theorem add_pow_two_pow {A : Type u} [CommRing A] [Algebra K.{u} A]
    (x y : A) (i : ℕ) : (x + y) ^ (2 ^ i : ℕ) = x ^ (2 ^ i : ℕ) + y ^ (2 ^ i : ℕ) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ (2 : ℕ), pow_mul (x + y), pow_mul x, pow_mul y, ih]
      calc
        (x ^ (2 ^ i : ℕ) + y ^ (2 ^ i : ℕ)) ^ 2 =
            (x ^ (2 ^ i : ℕ)) ^ 2 + (y ^ (2 ^ i : ℕ)) ^ 2 +
              2 * (x ^ (2 ^ i : ℕ) * y ^ (2 ^ i : ℕ)) := by ring
        _ = _ := by rw [two_eq_zero.{u} A, zero_mul, add_zero]

-- Two mixed monomials vanish near a power of two, cutting off the outer strips.
private theorem strip_zero (i j s : ℕ) (hs : s ≤ 2 ^ j) :
    let q := 2 ^ i
    let t := 2 ^ j
    let n := q + s
    (xyz.{u} n 0 ^ q * xyz.{u} n 1 ^ (2*t) = 0) ∧
      (xyz.{u} n 0 ^ (2*t) * xyz.{u} n 1 ^ q = 0) := by
  dsimp only
  let q := 2 ^ i
  let t := 2 ^ j
  let n := q + s
  let x := xyz.{u} n 0
  let y := xyz.{u} n 1
  change x ^ q * y ^ (2*t) = 0 ∧ x ^ (2*t) * y ^ q = 0
  have ht : n ≤ q + t := Nat.add_le_add_left hs q
  have hx : x ^ (q + t) = 0 := xyz_pow_of_le.{u} ht 0
  have hy : y ^ (q + t) = 0 := xyz_pow_of_le.{u} ht 1
  have hz : (x+y) ^ (q+t) = 0 := by
    rw [show x+y = xyz.{u} n 2 from xyz_add.{u} n]
    exact xyz_pow_of_le.{u} ht 2
  have hrel : x ^ q * y ^ t + y ^ q * x ^ t = 0 := by
    calc
      x ^ q * y ^ t + y ^ q * x ^ t =
          (x ^ q + y ^ q) * (x ^ t + y ^ t) - (x ^ (q+t) + y ^ (q+t)) := by
        rw [pow_add, pow_add]
        ring
      _ = 0 := by
        rw [← add_pow_two_pow.{u} x y i, ← add_pow_two_pow.{u} x y j, ← pow_add, hz, hx, hy]
        simp
  have hx' : x ^ q * x ^ t = 0 := by rw [← pow_add, hx]
  have hy' : y ^ q * y ^ t = 0 := by rw [← pow_add, hy]
  constructor
  · calc
      x ^ q * y ^ (2*t) = (x ^ q * y ^ t + y ^ q * x ^ t) * y ^ t := by
        rw [two_mul, pow_add, add_mul]
        have hz' : y ^ q * x ^ t * y ^ t = 0 := by
          rw [mul_right_comm (y ^ q) (x ^ t) (y ^ t), hy', zero_mul]
        rw [hz', add_zero, mul_assoc]
      _ = 0 := by rw [hrel, zero_mul]
  · calc
      x ^ (2*t) * y ^ q = (x ^ q * y ^ t + y ^ q * x ^ t) * x ^ t := by
        rw [two_mul, pow_add, add_mul]
        have hz' : x ^ q * y ^ t * x ^ t = 0 := by
          rw [mul_right_comm (x ^ q) (y ^ t) (x ^ t), hx', zero_mul]
        rw [hz', zero_add]
        ring
      _ = 0 := by rw [hrel, zero_mul]

private theorem xyExp_le {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    xyExp a b ≤ xyExp c d := by
  intro i
  fin_cases i
  · change xyExp a b 0 ≤ xyExp c d 0
    rwa [xyExp_apply_zero, xyExp_apply_zero]
  · change xyExp a b 1 ≤ xyExp c d 1
    rwa [xyExp_apply_one, xyExp_apply_one]

private theorem dim_full_le_near (i j s : ℕ) (hs : s ≤ 2 ^ j) :
    Module.finrank K.{u} (D.{u} (2 ^ i + s)) ≤ (2 ^ i : ℕ)^2 + 4 * (2 ^ j : ℕ)^2 := by
  let q := (2 : ℕ) ^ i
  let t := (2 : ℕ) ^ j
  let n := q + s
  let E : (Fin q × Fin q) ⊕ ((Fin t × Fin (2*t)) ⊕ (Fin (2*t) × Fin t)) → Fin 2 →₀ ℕ
    | .inl (a,b) => xyExp a.val b.val
    | .inr (.inl (a,b)) => xyExp (q + a.val) b.val
    | .inr (.inr (a,b)) => xyExp a.val (q + b.val)
  obtain ⟨hstrip₁, hstrip₂⟩ := strip_zero.{u} i j s hs
  change xyz.{u} n 0 ^ q * xyz.{u} n 1 ^ (2*t) = 0 at hstrip₁
  change xyz.{u} n 0 ^ (2*t) * xyz.{u} n 1 ^ q = 0 at hstrip₂
  have h := (span_monomials.{u} (k := K.{u}) (A := D.{u} n) (xyMap.{u} n) (xyMap_surjective.{u} n) E ?_).2
  · change Module.finrank K.{u} (D.{u} n) ≤ q^2 + 4*t^2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    (convert h using 1; ring)
  intro e
  rw [← xyExp_eta e]
  let a := e 0
  let b := e 1
  change xyMap.{u} n (monomial (xyExp a b) 1) = 0 ∨ xyExp a b ∈ Set.range E
  by_cases ha : a < n
  swap
  · exact Or.inl (by rw [xyMap_monomial.{u}, xyz_pow_of_le.{u} (i := 0) (by omega : n ≤ a), zero_mul])
  by_cases hb : b < n
  swap
  · exact Or.inl (by rw [xyMap_monomial.{u}, xyz_pow_of_le.{u} (i := 1) (by omega : n ≤ b), mul_zero])
  have ha' : a < q+t := by omega
  have hb' : b < q+t := by omega
  by_cases haq : a < q
  · by_cases hbq : b < q
    · exact Or.inr ⟨.inl (⟨a, haq⟩, ⟨b, hbq⟩), rfl⟩
    · by_cases hat : a < 2*t
      · refine Or.inr ⟨.inr (.inr (⟨a, hat⟩, ⟨b-q, by omega⟩)), ?_⟩
        dsimp [E]
        rw [Nat.add_sub_of_le (by omega : q ≤ b)]
      · refine Or.inl (monomial_zero_of_le.{u} (k := K.{u}) (A := D.{u} n) (xyMap.{u} n) (xyExp_le (by omega : 2*t ≤ a) (by omega : q ≤ b)) ?_)
        rwa [xyMap_monomial.{u}]
  · by_cases hbt : b < 2*t
    · refine Or.inr ⟨.inr (.inl (⟨a-q, by omega⟩, ⟨b, hbt⟩)), ?_⟩
      dsimp [E]
      rw [Nat.add_sub_of_le (by omega : q ≤ a)]
    · refine Or.inl (monomial_zero_of_le.{u} (k := K.{u}) (A := D.{u} n) (xyMap.{u} n) (xyExp_le (by omega : q ≤ a) (by omega : 2*t ≤ b)) ?_)
      rwa [xyMap_monomial.{u}]

private theorem dim_binary_ge (m : ℕ) :
    m^2 ≤ Module.finrank K.{u} (P.{u} ⧸ powerIdeal K.{u} 2 m) := by
  classical
  let E (t : Fin m × Fin m) := xyExp t.1.val t.2.val
  have hE : Function.Injective E := by
    intro a b h
    apply Prod.ext
    · apply Fin.ext
      simpa only [E, xyExp_apply_zero] using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    · apply Fin.ext
      simpa only [E, xyExp_apply_one] using congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  let L : P.{u} →ₗ[K.{u}] (Fin m × Fin m → K.{u}) := LinearMap.pi fun t => lcoeff K.{u} (E t)
  have hL : Function.Surjective L := by
    intro v
    refine ⟨∑ t, monomial (E t) (v t), ?_⟩
    funext t
    change coeff (E t) (∑ u, monomial (E u) (v u)) = v t
    rw [MvPolynomial.coeff_sum]
    simp [MvPolynomial.coeff_monomial, hE.eq_iff]
  let J : Ideal P.{u} :=
    { carrier := {p | ∀ u : P.{u}, L (u*p) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro p r hp hr u
        change (∀ u : P.{u}, L (u*p) = 0) at hp
        change (∀ u : P.{u}, L (u*r) = 0) at hr
        change L (u*(p+r)) = 0
        rw [mul_add, map_add, hp u, hr u, add_zero]
      smul_mem' := by
        intro a p hp u
        change (∀ u : P.{u}, L (u*p) = 0) at hp
        change L (u*(a*p)) = 0
        rw [← mul_assoc]
        exact hp (u*a) }
  have hJ : powerIdeal K.{u} 2 m ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩ u
    funext t
    change coeff (E t) (u * X i ^ m) = 0
    rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
    rw [Finsupp.single_le_iff]
    fin_cases i
    · change ¬ m ≤ xyExp t.1.val t.2.val 0
      rw [xyExp_apply_zero]
      exact not_le.mpr t.1.isLt
    · change ¬ m ≤ xyExp t.1.val t.2.val 1
      rw [xyExp_apply_one]
      exact not_le.mpr t.2.isLt
  let T : Submodule K.{u} P.{u} := (powerIdeal K.{u} 2 m).restrictScalars K.{u}
  have hT : T ≤ L.ker := by
    intro p hp
    rw [LinearMap.mem_ker]
    have h := hJ (show p ∈ powerIdeal K.{u} 2 m from hp)
    change ∀ u, L (u*p) = 0 at h
    simpa using h 1
  let F : (P.{u} ⧸ T) →ₗ[K.{u}] (Fin m × Fin m → K.{u}) := T.liftQ L hT
  have hF : Function.Surjective F := by
    intro v
    obtain ⟨p, hp⟩ := hL v
    exact ⟨T.mkQ p, hp⟩
  let : Module.Finite K.{u} (P.{u} ⧸ T) := finite_power_quotient K.{u} 2 m
  have h := LinearMap.finrank_le_finrank_of_surjective hF
  change Module.finrank K.{u} (Fin m × Fin m → K.{u}) ≤
    Module.finrank K.{u} (P.{u} ⧸ powerIdeal K.{u} 2 m) at h
  simpa [Module.finrank_fintype_fun_eq_card, pow_two] using h

private theorem dim_full_ge_power (i n : ℕ) (hn : 2 ^ i ≤ n) :
    (2 ^ i : ℕ)^2 ≤ Module.finrank K.{u} (D.{u} n) := by
  let q := (2 : ℕ)^i
  let Q := P.{u} ⧸ powerIdeal K.{u} 2 q
  let m := Ideal.Quotient.mkₐ K.{u} (powerIdeal K.{u} 2 q)
  let x : Q := m (X 0)
  let y : Q := m (X 1)
  let φ : R.{u} →ₐ[K.{u}] Q := aeval ![x,y,x+y]
  have hx : x^q = 0 := pure_power_zero 2 q 0
  have hy : y^q = 0 := pure_power_zero 2 q 1
  have hz : (x+y)^q = 0 := by rw [add_pow_two_pow.{u} x y i, hx, hy, add_zero]
  have hzero (v : Q) (hv : v^q = 0) : v^n = 0 := by
    rw [← Nat.add_sub_of_le hn, pow_add, hv, zero_mul]
  have hφ : fullIdeal.{u} n ≤ RingHom.ker φ.toRingHom := by
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply RingHom.mem_ker.mpr
      change φ (X j ^ n) = 0
      rw [map_pow, aeval_X]
      fin_cases j
      · exact hzero x hx
      · exact hzero y hy
      · exact hzero (x+y) hz
    · rw [Ideal.span_le]
      intro p hp
      obtain rfl := (Set.mem_singleton_iff.mp hp)
      apply RingHom.mem_ker.mpr
      change φ g.{u} = 0
      simp only [g, φ, map_add, aeval_X]
      change (x+y) + (x+y) = 0
      rw [← two_mul, two_eq_zero.{u} Q, zero_mul]
  let F : D.{u} n →ₐ[K.{u}] Q :=
    Ideal.Quotient.liftₐ (fullIdeal.{u} n) φ (fun p hp => RingHom.mem_ker.mp (hφ hp))
  have Fcomp : F.comp (xyMap.{u} n) = m := by
    apply MvPolynomial.algHom_ext
    intro j
    have h (j : Fin 3) : F (xyz.{u} n j) = φ (X j) := rfl
    rw [AlgHom.comp_apply]
    fin_cases j
    · change F (xyMap.{u} n (X 0)) = x
      rw [xyMap_X0.{u}, h]
      simp [φ]
    · change F (xyMap.{u} n (X 1)) = y
      rw [xyMap_X1.{u}, h]
      simp [φ]
  have hF : Function.Surjective F := by
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K.{u} (powerIdeal K.{u} 2 q) z
    exact ⟨xyMap.{u} n p, DFunLike.congr_fun Fcomp p⟩
  let : Module.Finite K.{u} (D.{u} n) := (finite_dim_full.{u} n).1
  exact (dim_binary_ge.{u} q).trans (LinearMap.finrank_le_finrank_of_surjective (f := F.toLinearMap) hF)

-- On a finite-dimensional endomorphism the kernel and cokernel have equal dimensions.
private theorem kernel_dim (n : ℕ) :
    let I := powerIdeal K.{u} 3 n
    let μ := Algebra.lmul K.{u} (R.{u} ⧸ I) (Ideal.Quotient.mk I g.{u})
    Module.finrank K.{u} (LinearMap.ker μ) = Module.finrank K.{u} (D.{u} n) := by
  dsimp only
  let I := powerIdeal K.{u} 3 n
  let A := R.{u} ⧸ I
  let m := Ideal.Quotient.mk I
  let μ := Algebra.lmul K.{u} A (m g.{u})
  let φ := (Ideal.Quotient.factorₐ K.{u} (show I ≤ fullIdeal.{u} n from le_sup_left)).toLinearMap
  have hφ : Function.Surjective φ :=
    Ideal.Quotient.factor_surjective (show I ≤ fullIdeal.{u} n from le_sup_left)
  have hr : μ.range = φ.ker := by
    ext z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y : A, m g.{u} * y = m p) ↔ Ideal.Quotient.mk (fullIdeal.{u} n) p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
      have hp : p - g.{u}*b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (show m (p-g.{u}*b) = 0 by
        rw [map_sub, map_mul, hy, sub_self])
      exact Submodule.mem_sup.mpr
        ⟨p-g.{u}*b, hp, g.{u}*b, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩, sub_add_cancel p (g.{u}*b)⟩
    · intro hp
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hp
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
      have ha' : m a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      exact ⟨m b, by rw [map_add, ha', zero_add, map_mul]⟩
  let : Module.Finite K.{u} A := finite_power_quotient K.{u} 3 n
  have hμ := μ.finrank_range_add_finrank_ker
  have hf := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top, ← hr] at hf
  change Module.finrank K.{u} (D.{u} n) + Module.finrank K.{u} μ.range = Module.finrank K.{u} A at hf
  change Module.finrank K.{u} μ.ker = Module.finrank K.{u} (D.{u} n)
  omega

private theorem counterexample :
    ¬ OMA.S_mo_306120.isRational (OMA.S_mo_306120.kernelSeries K.{u} MvPolynomial.X g.{u}) := by
  let f (n : ℕ) : ℚ := Module.finrank K.{u} (D.{u} n)
  have hf : OMA.S_mo_306120.kernelSeries K.{u} MvPolynomial.X g.{u} = PowerSeries.mk f := by
    ext n
    simp only [OMA.S_mo_306120.kernelSeries, PowerSeries.coeff_mk]
    exact congrArg (fun d : ℕ => (d : ℚ)) (kernel_dim.{u} n)
  rw [hf]
  apply no_rational_of_jumps f (fun d => 4 * (((2 : ℕ)^d : ℕ) : ℚ)^2)
  intro d M
  let q := (2 : ℕ)^M
  have hq : M ≤ q := (Nat.lt_two_pow_self (n := M)).le
  have hpos : 0 < q := by positivity
  refine ⟨q, hq, hpos, ?_, ?_, ?_⟩
  · have hn := (finite_dim_full.{u} (q - 1)).2
    have hq' : (1 : ℕ) ≤ q := hpos
    have hle : (Module.finrank K.{u} (D.{u} (q - 1)) : ℚ) ≤ (((q - 1 : ℕ) : ℚ))^2 := by
      exact_mod_cast hn
    simpa only [f, Nat.cast_sub hq', Nat.cast_one] using hle
  · have hl := dim_full_ge_power.{u} M q le_rfl
    have hu := (finite_dim_full.{u} q).2
    dsimp only [f]
    exact_mod_cast (le_antisymm hu hl)
  · intro j hj
    constructor
    · have hh := dim_full_ge_power.{u} M (q+j) (Nat.le_add_right q j)
      dsimp only [f]
      exact_mod_cast hh
    · have hj' : j ≤ (2 : ℕ)^d := hj.trans (Nat.lt_two_pow_self (n := d)).le
      have hh := dim_full_le_near.{u} M d j hj'
      dsimp only [f]
      exact_mod_cast hh

end MO306120

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306120.main) := by
  intro h
  exact MO306120.counterexample ((h (ULift (ZMod 2)) 3).1 MO306120.g)
