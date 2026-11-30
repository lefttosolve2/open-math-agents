import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1
import Mathlib


/-! Absolute convergence at `s = 3` from the trivial point count: the local Euler factors,
the bound `|a_p| ≤ p`, the recurrence bound, and the divisor-sum comparison. -/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1

/-- The local Euler factors of the L-function. At good reduction the coefficient at `p`
is `p + 1` minus the number of points of an elliptic curve over a field with `p` elements,
and the prime-power coefficients follow the recurrence of `1 - a_p T + p T^2`. At bad
reduction the local factor is `1 - a_p T` with `|a_p| ≤ 1`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (W : WeierstrassCurve F),
      W.IsElliptic ∧ Nat.card F = p ∧
      E.LFunction p = (p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)) ∨
    ((∀ k : ℕ, E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)) ∧
      |E.LFunction p| ≤ 1)

/-- Trivial point count: a Weierstrass curve over a field with `q` elements has between
`1` and `2 q + 1` points, so `|q + 1 - #W| ≤ q`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F),
    |(Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ Nat.card F

/-- When `|a| ≤ q` and `1 ≤ q`, both roots of `T^2 - a T + q` have absolute value at most
`q`, so the recurrence `x (k + 2) = a x (k + 1) - q x k` started at `1, a` satisfies
`|x k| ≤ (k + 1) q^k`. -/
def H3 : Prop :=
  ∀ (a q : ℝ) (x : ℕ → ℝ), 1 ≤ q → |a| ≤ q → x 0 = 1 → x 1 = a →
    (∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) →
    ∀ k : ℕ, |x k| ≤ (k + 1) * q ^ k

/-- A multiplicative function bounded by `(k + 1) p^k` at every prime power is bounded by
the divisor count times `n`, and its Dirichlet series converges absolutely at `3`. -/
def H4 : Prop :=
  ∀ f : ArithmeticFunction ℤ, f.IsMultiplicative →
    (∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * (p : ℝ) ^ k) →
    LSeriesSummable (fun n : ℕ ↦ (f n : ℂ)) 3

-- Multiplicativity of the global coefficients: lemmas adapted from the merged reduction
-- reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean.
lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

lemma isMultiplicative_localEulerFactor {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have h1 : (W.localPowerSeries R).constantCoeff = 1 := localPowerSeries_constantCoeff W
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hcard : Nat.card (IsLocalRing.ResidueField R) = Fintype.card (IsLocalRing.ResidueField R) :=
      Nat.card_eq_fintype_card
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [hcard]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ h1
  · have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := by
      have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
      exact Nat.card_eq_zero_of_infinite
    rw [hzero]
    have hfun : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h1]
    rw [hfun]
    exact ArithmeticFunction.isMultiplicative_one

lemma isMultiplicative_LFunction (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
    isMultiplicative_localEulerFactor _


theorem main : H1 → H2 → H3 → H4 →
    ∀ (E : Affine ℚ) [E.IsElliptic], LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 := by
  intro hloc hcount hrec hsum E _
  have hm : E.LFunction.IsMultiplicative := isMultiplicative_LFunction E
  apply hsum E.LFunction hm
  intro p k hp
  have hq : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases hloc E p hp with ⟨F, _, _, W, _, hcard, ha, hrecur⟩ | ⟨hgeom, hbad⟩
  · have hap : |(E.LFunction p : ℝ)| ≤ p := by
      have h := hcount F W
      rw [hcard] at h
      rw [ha]
      push_cast
      exact h
    refine hrec (E.LFunction p : ℝ) p (fun j ↦ (E.LFunction (p ^ j) : ℝ)) hq hap
      (by simp [hm.map_one]) (by simp) ?_ k
    intro j
    rw [hrecur j]
    push_cast
    ring
  · have hp1 : |(E.LFunction p : ℝ)| ≤ 1 := by exact_mod_cast hbad
    have hk : |(E.LFunction (p ^ k) : ℝ)| ≤ 1 := by
      induction k with
      | zero => simp [hm.map_one]
      | succ j ih =>
        rw [hgeom j]
        push_cast
        rw [abs_mul]
        calc |(E.LFunction p : ℝ)| * |(E.LFunction (p ^ j) : ℝ)| ≤ 1 * 1 :=
              mul_le_mul hp1 ih (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hs : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hq
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc |(E.LFunction (p ^ k) : ℝ)| ≤ 1 := hk
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ ((k : ℝ) + 1) * (p : ℝ) ^ k := mul_le_mul hk1 hs zero_le_one (by linarith)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1


/-! Read the prime-power coefficients off the local power series. -/

open WeierstrassCurve IsDedekindDomain NumberField

namespace OMA.SolH1

lemma coeff_rec_two (a q : ℤ) (g : PowerSeries ℤ)
    (h : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    PowerSeries.coeff 0 g = 1 ∧ PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  have e : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g =
      g - PowerSeries.C a * (PowerSeries.X * g) +
        PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * g)) := by ring
  rw [e] at h
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one] at h0 h1
  have hc0 : PowerSeries.coeff 0 g = 1 := by simpa using h0
  refine ⟨hc0, ?_, fun k => ?_⟩
  · rw [hc0] at h1
    simp at h1
    linarith
  · have h2 := congrArg (PowerSeries.coeff (k + 2)) h
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_one] at h2
    simp at h2
    linarith

lemma coeff_rec_one (c : ℤ) (g : PowerSeries ℤ)
    (h : (1 - PowerSeries.C c * PowerSeries.X) * g = 1) :
    PowerSeries.coeff 0 g = 1 ∧
      ∀ k : ℕ, PowerSeries.coeff (k + 1) g = c * PowerSeries.coeff k g := by
  have e : (1 - PowerSeries.C c * PowerSeries.X) * g =
      g - PowerSeries.C c * (PowerSeries.X * g) := by ring
  rw [e] at h
  have h0 := congrArg (PowerSeries.coeff 0) h
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_one] at h0
  refine ⟨by simpa using h0, fun k => ?_⟩
  have h2 := congrArg (PowerSeries.coeff (k + 1)) h
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_one] at h2
  simp at h2
  linarith

lemma localPolynomial_coeff_zero' {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

lemma localPowerSeries_constantCoeff' {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : PowerSeries.constantCoeff ((W.localPolynomial R : PowerSeries ℤ)) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero']
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

lemma local_cases {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ((W.minimal R).HasGoodReduction R ∧
      PowerSeries.coeff 1 (W.localPowerSeries R) =
        (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) ∧
      ∀ k : ℕ, PowerSeries.coeff (k + 2) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) *
            PowerSeries.coeff (k + 1) (W.localPowerSeries R) -
          (Nat.card (IsLocalRing.ResidueField R) : ℤ) *
            PowerSeries.coeff k (W.localPowerSeries R)) ∨
    ((∀ k : ℕ, PowerSeries.coeff (k + 1) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) * PowerSeries.coeff k (W.localPowerSeries R)) ∧
      |PowerSeries.coeff 1 (W.localPowerSeries R)| ≤ 1) := by
  have h0 : PowerSeries.constantCoeff ((W.localPolynomial R : PowerSeries ℤ)) = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero']
  have hmul : (W.localPolynomial R : PowerSeries ℤ) * W.localPowerSeries R = 1 :=
    PowerSeries.mul_invOfUnit _ 1 h0
  have bad : ∀ c : ℤ, |c| ≤ 1 →
      (1 - PowerSeries.C c * PowerSeries.X) * W.localPowerSeries R = 1 →
      ((∀ k : ℕ, PowerSeries.coeff (k + 1) (W.localPowerSeries R) =
        PowerSeries.coeff 1 (W.localPowerSeries R) * PowerSeries.coeff k (W.localPowerSeries R)) ∧
      |PowerSeries.coeff 1 (W.localPowerSeries R)| ≤ 1) := by
    intro c hc h
    obtain ⟨hc0, hrec⟩ := coeff_rec_one c _ h
    have hc1 : PowerSeries.coeff 1 (W.localPowerSeries R) = c := by
      have := hrec 0
      simpa [hc0] using this
    refine ⟨fun k => ?_, by rw [hc1]; exact hc⟩
    rw [hrec k, hc1]
  simp only [WeierstrassCurve.localPolynomial] at hmul
  split_ifs at hmul with hg hs hm
  · left
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] at hmul
    obtain ⟨-, h1, hk⟩ := coeff_rec_two _ _ _ hmul
    refine ⟨hg, h1, fun k => ?_⟩
    rw [hk k, h1]
  · right
    refine bad 1 (by norm_num) ?_
    simpa using hmul
  · right
    refine bad (-1) (by norm_num) ?_
    simpa using hmul
  · right
    refine bad 0 (by norm_num) ?_
    simpa using hmul

end OMA.SolH1

namespace OMA.SolH1

open WeierstrassCurve IsDedekindDomain NumberField

lemma mul_apply_pow_congr {p : ℕ} (hp : p.Prime) {A A' B B' : ArithmeticFunction ℤ}
    (hA : ∀ j, A (p ^ j) = A' (p ^ j)) (hB : ∀ j, B (p ^ j) = B' (p ^ j)) (k : ℕ) :
    (A * B) (p ^ k) = (A' * B') (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hx'.1)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hx'.1)
  rw [hi, hj, hA, hB]

lemma prod_apply_pow_eq_one {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℤ)
    {p : ℕ} (hp : p.Prime)
    (hF : ∀ i ∈ s, ∀ j, F i (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) :
    ∀ j, (∏ i ∈ s, F i) (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  refine Finset.prod_induction F
    (fun G => ∀ j, G (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) ?_ (fun j => rfl) hF
  intro A B hA hB j
  rw [mul_apply_pow_congr hp hA hB j, one_mul]

lemma eulerProduct_apply_pow {ι : Type*} (q : ι → ℕ) (hq : Northcott q)
    (f : ι → PowerSeries ℤ) (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1)
    {p : ℕ} (hp : p.Prime) (v : ι) (hqv : q v = p)
    (hother : ∀ i, i ≠ v → ∀ j, ArithmeticFunction.ofPowerSeries (q i) (f i) (p ^ j) =
      (1 : ArithmeticFunction ℤ) (p ^ j)) (k : ℕ) :
    ArithmeticFunction.eulerProduct (fun i => ArithmeticFunction.ofPowerSeries (q i) (f i))
      (p ^ k) = PowerSeries.coeff k (f v) := by
  classical
  have := hq
  obtain ⟨s, hs, hvs⟩ := ((ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hf
    (p ^ k)).and (Filter.eventually_ge_atTop {v})).exists
  rw [← hs]
  have hv : v ∈ s := Finset.singleton_subset_iff.mp hvs
  rw [← Finset.mul_prod_erase s _ hv,
    mul_apply_pow_congr hp (fun j => rfl) (prod_apply_pow_eq_one (s.erase v) _ hp
      (fun i hi => hother i (Finset.ne_of_mem_erase hi))) k, mul_one]
  have h1 : 1 < q v := by rw [hqv]; exact hp.one_lt
  rw [← hqv, ArithmeticFunction.ofPowerSeries_apply_pow h1]

lemma other_factor (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1) {l p : ℕ}
    (hl : l.Prime) (hp : p.Prime) (hne : l ≠ p) (j : ℕ) :
    ArithmeticFunction.ofPowerSeries l f (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
  rcases j with _ | j
  · simp [hf]
  · have hpj : 1 < p ^ (j + 1) := Nat.one_lt_pow (Nat.succ_ne_zero j) hp.one_lt
    have hn : ¬∃ m, (fun x => l ^ x) m = p ^ (j + 1) := by
      rintro ⟨m, hm⟩
      have hm' : l ^ m = p ^ (j + 1) := hm
      rcases m with _ | m
      · rw [pow_zero] at hm'
        omega
      · have hd : l ∣ p ^ (j + 1) := hm' ▸ dvd_pow_self l (Nat.succ_ne_zero m)
        exact hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd))
    rw [ArithmeticFunction.ofPowerSeries_apply hl.one_lt, Function.extend_apply' _ _ _ hn,
      Pi.zero_apply, ArithmeticFunction.one_apply_ne hpj.ne']

lemma card_residue (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  have : Fact ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).toEquiv,
    Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

lemma northcott_card : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) =>
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun b => ?_⟩
  simp only [card_residue]
  have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective
  exact (Set.finite_Iic b).preimage hinj.injOn

lemma LFunction_apply_pow (E : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    (hp : p.Prime) (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p) (k : ℕ) :
    E.LFunction (p ^ k) = PowerSeries.coeff k
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  have hother : ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ v → ∀ j,
      ArithmeticFunction.ofPowerSeries
        (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)))
        ((E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
        (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j) := by
    intro w hw j
    rw [card_residue]
    refine other_factor _ (localPowerSeries_constantCoeff' _)
      (Rat.HeightOneSpectrum.primesEquiv w).2 hp ?_ j
    intro h
    apply hw
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (h.trans hv.symm)
  exact eulerProduct_apply_pow
    (fun w : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) northcott_card
    (fun w => (E.baseChange (w.adicCompletion ℚ)).localPowerSeries (w.adicCompletionIntegers ℚ))
    (fun w => localPowerSeries_constantCoeff' _) hp v (by rw [card_residue, hv]) hother k

end OMA.SolH1

open WeierstrassCurve

theorem convergence_input_1 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H1
  intro E _ p hp
  obtain ⟨v, hv⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp⟩
  have hv' : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := by rw [hv]
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
    rw [OMA.SolH1.card_residue, hv']
  have hL := OMA.SolH1.LFunction_apply_pow E v hp hv'
  have hp1 : E.LFunction p = PowerSeries.coeff 1
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
    rw [← hL 1, pow_one]
  rcases OMA.SolH1.local_cases (R := v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) with ⟨hg, h1, hrec⟩ | ⟨hrec, hab⟩
  · left
    refine ⟨IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ), inferInstance,
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero), _,
      (hasGoodReduction_iff_isElliptic_reduction _).mp hg, hcard, ?_, ?_⟩
    · rw [hp1, h1, hcard]
    · intro k
      rw [hL (k + 2), hL (k + 1), hL k, hp1, hrec k, hcard]
  · right
    refine ⟨fun k => ?_, by rw [hp1]; exact hab⟩
    rw [hL (k + 1), hL k, hp1]
    exact hrec k


/-! Count points fibrewise over the x-coordinate. -/

theorem wc_two_roots {F : Type} [Field F] (W : WeierstrassCurve F) (x y1 y2 y3 : F)
    (h1 : W.toAffine.Equation x y1) (h2 : W.toAffine.Equation x y2)
    (h3 : W.toAffine.Equation x y3) (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) : y2 = y3 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h1 h2 h3
  have k2 : (y1 - y2) * (y1 + y2 + W.toAffine.a₁ * x + W.toAffine.a₃) = 0 := by
    linear_combination h1 - h2
  have k3 : (y1 - y3) * (y1 + y3 + W.toAffine.a₁ * x + W.toAffine.a₃) = 0 := by
    linear_combination h1 - h3
  have l2 := (mul_eq_zero.mp k2).resolve_left (sub_ne_zero.mpr h12)
  have l3 := (mul_eq_zero.mp k3).resolve_left (sub_ne_zero.mpr h13)
  linear_combination l2 - l3

theorem wc_fibre_le {F : Type} [Field F] (W : WeierstrassCurve F) (s : Finset (F × F))
    (hs : ∀ p ∈ s, W.toAffine.Equation p.1 p.2) (x : F) (hx : ∀ p ∈ s, p.1 = x) :
    s.card ≤ 2 := by
  by_contra h
  push_neg at h
  obtain ⟨⟨xa, ya⟩, ha, ⟨xb, yb⟩, hb, ⟨xc, yc⟩, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  have xa' : xa = x := hx _ ha
  have xb' : xb = x := hx _ hb
  have xc' : xc = x := hx _ hc
  have ea : W.toAffine.Equation x ya := by rw [← xa']; exact hs _ ha
  have eb : W.toAffine.Equation x yb := by rw [← xb']; exact hs _ hb
  have ec : W.toAffine.Equation x yc := by rw [← xc']; exact hs _ hc
  have nab : ya ≠ yb := fun e => hab (Prod.ext (xa'.trans xb'.symm) e)
  have nac : ya ≠ yc := fun e => hac (Prod.ext (xa'.trans xc'.symm) e)
  exact hbc (Prod.ext (xb'.trans xc'.symm) (wc_two_roots W x ya yb yc ea eb ec nab nac))

theorem wc_affine_card_le {F : Type} [Field F] [Fintype F] (W : WeierstrassCurve F)
    (A : Finset (F × F)) (hA : ∀ p ∈ A, W.toAffine.Equation p.1 p.2) :
    A.card ≤ 2 * Fintype.card F := by
  classical
  calc A.card ≤ 2 * (A.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro b _
        apply wc_fibre_le W _ (fun p hp => hA p (Finset.mem_filter.mp hp).1) b
        intro p hp
        exact (Finset.mem_filter.mp hp).2
    _ ≤ 2 * Fintype.card F := by
        gcongr
        exact Finset.card_le_univ _

theorem convergence_input_2 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H2 := by
  intro F _ _ W
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hN : Nat.card W.toAffine.Point =
      Nat.card {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} + 1 := by
    have e : W.toAffine.Point ≃ Option {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} :=
      WeierstrassCurve.Affine.nonsingularPointEquiv W.toAffine
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
      Nat.card_eq_fintype_card]
  have hS : Nat.card {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} ≤
      2 * Fintype.card F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply wc_affine_card_le W
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have h1 : 1 ≤ Nat.card W.toAffine.Point := by omega
  have h2 : Nat.card W.toAffine.Point ≤ 2 * Nat.card F + 1 := by omega
  have r1 : (1 : ℝ) ≤ Nat.card W.toAffine.Point := by exact_mod_cast h1
  have r2 : (Nat.card W.toAffine.Point : ℝ) ≤ 2 * Nat.card F + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith


/-! Write the recurrence through the two roots of its characteristic polynomial. -/

theorem OMA.rootBound {K : Type*} [NormedField K] (α β : K) (y : ℕ → K)
    (h0 : y 0 = 1) (h1 : y 1 = α + β)
    (hr : ∀ k : ℕ, y (k + 2) = (α + β) * y (k + 1) - α * β * y k)
    (M : ℝ) (hα : ‖α‖ ≤ M) (hβ : ‖β‖ ≤ M) :
    ∀ k : ℕ, ‖y k‖ ≤ (k + 1) * M ^ k := by
  have hM : 0 ≤ M := (norm_nonneg α).trans hα
  have hy : ∀ k : ℕ, y (k + 1) = α ^ (k + 1) + β * y k := by
    intro k
    induction k with
    | zero =>
      show y 1 = α ^ 1 + β * y 0
      rw [h1, h0]; ring
    | succ n ih =>
      show y (n + 2) = α ^ (n + 2) + β * y (n + 1)
      rw [hr n, ih]
      ring
  intro k
  induction k with
  | zero => simp [h0]
  | succ n ih =>
    rw [hy n]
    have e1 : ‖α ^ (n + 1)‖ ≤ M ^ (n + 1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hα _
    have e2 : ‖β * y n‖ ≤ M * ((n + 1) * M ^ n) := by
      rw [norm_mul]
      exact mul_le_mul hβ ih (norm_nonneg _) hM
    calc ‖α ^ (n + 1) + β * y n‖ ≤ ‖α ^ (n + 1)‖ + ‖β * y n‖ := norm_add_le _ _
      _ ≤ M ^ (n + 1) + M * ((n + 1) * M ^ n) := add_le_add e1 e2
      _ = (((n + 1 : ℕ) : ℝ) + 1) * M ^ (n + 1) := by push_cast; ring

theorem convergence_input_3 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H3 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H3
  intro a q x hq ha h0 h1 hr k
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hab := abs_le.mp ha
  rcases le_or_gt 0 (a ^ 2 - 4 * q) with hD | hD
  · obtain ⟨s, hs0, hss⟩ : ∃ s : ℝ, 0 ≤ s ∧ s * s = a ^ 2 - 4 * q :=
      ⟨_, Real.sqrt_nonneg _, Real.mul_self_sqrt hD⟩
    have hsa : s ≤ |a| := by nlinarith [abs_nonneg a, sq_abs a]
    have key := OMA.rootBound (K := ℝ) ((a + s) / 2) ((a - s) / 2) x h0
      (by rw [h1]; ring)
      (fun j => by linear_combination hr j - (x j / 4) * hss) q
      (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
      (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith) k
    rwa [Real.norm_eq_abs] at key
  · obtain ⟨t, ht0, htt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t * t = 4 * q - a ^ 2 :=
      ⟨_, Real.sqrt_nonneg _, Real.mul_self_sqrt (by linarith)⟩
    have htt' : (t : ℂ) * (t : ℂ) = 4 * (q : ℂ) - (a : ℂ) ^ 2 := by exact_mod_cast htt
    have hn : ∀ v : ℝ, v * v = t * t / 4 →
        ‖((a / 2 : ℝ) : ℂ) + (v : ℂ) * Complex.I‖ ≤ q := by
      intro v hv
      rw [Complex.norm_add_mul_I, Real.sqrt_le_iff]
      refine ⟨hq0, ?_⟩
      nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
    have key := OMA.rootBound (K := ℂ) (((a / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)
      (((a / 2 : ℝ) : ℂ) + ((-(t / 2) : ℝ) : ℂ) * Complex.I) (fun j => (x j : ℂ))
      (by simp [h0])
      (by show (x 1 : ℂ) = _; rw [h1]; push_cast; ring)
      (fun j => by
        have e : (x (j + 2) : ℂ) = (a : ℂ) * (x (j + 1) : ℂ) - (q : ℂ) * (x j : ℂ) := by
          exact_mod_cast hr j
        show (x (j + 2) : ℂ) = _ * (x (j + 1) : ℂ) - _ * (x j : ℂ)
        push_cast
        linear_combination e + ((x j : ℂ) / 4) * htt'
          - ((x j : ℂ) * (t : ℂ) ^ 2 / 4) * Complex.I_sq)
      q (hn _ (by ring)) (hn _ (by ring)) k
    simpa [Complex.norm_real] using key


/-! Compare with the Dirichlet series of the divisor count at `2`. -/

open LSeries

theorem OMA.divisor_bound (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hb : ∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * (p : ℝ) ^ k)
    (n : ℕ) (hn0 : n ≠ 0) :
    |(f n : ℝ)| ≤ (n.divisorsAntidiagonal.card : ℝ) * n := by
  have hcard : (n.divisorsAntidiagonal.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [← Nat.map_div_right_divisors, Finset.card_map, Nat.card_divisors hn0, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
  have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    have h : (n : ℝ) = ((n.factorization.prod fun p k => p ^ k : ℕ) : ℝ) := by
      rw [Nat.factorization_prod_pow_eq_self hn0]
    rw [h, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    simp only [Nat.cast_pow]
  rw [hcard, hn', ← Finset.prod_mul_distrib,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn0,
    Finsupp.prod, Nat.support_factorization, Int.cast_prod, Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun p hp => hb p _ (Nat.prime_of_mem_primeFactors hp))

theorem convergence_input_4 : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.H4 := by
  intro f hf hb
  let c := LSeries.convolution (1 : ℕ → ℂ) 1
  have hconst : LSeriesSummable (1 : ℕ → ℂ) 2 :=
    LSeriesSummable_one_iff.mpr (by norm_num)
  have hc : Summable (LSeries.term c 2) := hconst.convolution hconst
  refine Summable.of_norm (hc.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcard : c n = (n.divisorsAntidiagonal.card : ℂ) := by
    simp [c, LSeries.convolution_def]
  have hbd := OMA.divisor_bound f hf hb n hn
  simp only [LSeries.norm_term_eq, hn, if_false, hcard, Complex.norm_natCast,
    Complex.norm_intCast]
  have h3 : (n : ℝ) ^ (3 : ℂ).re = (n : ℝ) ^ 2 * n := by
    rw [show (3 : ℂ).re = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h2 : (n : ℝ) ^ (2 : ℂ).re = (n : ℝ) ^ 2 := by
    rw [show (2 : ℂ).re = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3, h2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc |(f n : ℝ)| * (n : ℝ) ^ 2
      ≤ ((n.divisorsAntidiagonal.card : ℝ) * n) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hbd (by positivity)
    _ = (n.divisorsAntidiagonal.card : ℝ) * ((n : ℝ) ^ 2 * n) := by ring

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1.H2 := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H2_R1.main convergence_input_1 convergence_input_2 convergence_input_3 convergence_input_4
