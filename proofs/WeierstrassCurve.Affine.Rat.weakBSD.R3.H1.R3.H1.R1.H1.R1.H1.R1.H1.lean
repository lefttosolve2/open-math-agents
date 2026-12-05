import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
Local Euler factor structure for rational elliptic curves: at each rational prime `p`,
the prime-power coefficients of `E.LFunction` coincide with the coefficients of the local
power series at the `p`-adic place of `ℚ`, yielding either the good-reduction quadratic
recurrence with trace `p + 1 - |E_p(𝔽_p)|` over a field of cardinality `p` or the
bad-reduction multiplicative recurrence with `|a_p| ≤ 1`.
-/

namespace WeakBSDR3H1R3H1R1H1R1H1R1H1

open Polynomial WeierstrassCurve NumberField IsDedekindDomain

private lemma coeff_invOfUnit_one (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1) =
      if k = 0 then 1 else 0 := by
  have hmul : (1 : PowerSeries ℤ) * PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [one_mul] at hmul
  rw [hmul, PowerSeries.coeff_one]

private lemma coeff_invOfUnit_one_sub_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1) = 1 := by
  set g := PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 - PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    omega

private lemma coeff_invOfUnit_one_add_X (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1) =
      (-1 : ℤ) ^ k := by
  set g := PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℤ) 1
  have hmul : (1 + PowerSeries.X : PowerSeries ℤ) * g = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  induction k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    rw [ih] at hc
    rw [pow_succ]
    linarith

private lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma LFunction_prime_pow_eq (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    E.LFunction (p ^ k) =
      PowerSeries.coeff k
        ((E.baseChange (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
          ⟨p, hp⟩).adicCompletion ℚ)).localPowerSeries
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
            ⟨p, hp⟩).adicCompletionIntegers ℚ)) := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) =
        loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_prime v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have : Northcott q := ⟨fun B => Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)⟩
  let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  have hqv₀ : q v₀ = p := by
    dsimp [q, v₀]
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
    rw [hL_eq]
    exact hs₀ s (Finset.subset_insert v₀ s₀)
  rw [← hs_eq]
  have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
    rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
  have hother : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
      ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      intro m _
      simp [ArithmeticFunction.one_apply]
    | insert v t' hvt' ih =>
      intro m hm
      have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
      have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj (h.trans hqv₀.symm))
      have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
      have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
      have hterm : ∀ d ∈ m.divisorsAntidiagonal,
          loc v d.1 * (∏ w ∈ t', loc w) d.2 = if d = (1, 1) ∧ m = 1 then 1 else 0 := by
        intro d hd
        obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
        have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
        rw [ih hv₀_not' d.2 hd2_dvd]
        by_cases hd2 : d.2 = 1
        · rw [if_pos hd2, mul_one]
          have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd_mul
          by_cases hm1 : m = 1
          · subst hm1
            have hd_pair : d = (1, 1) := Prod.ext hd1_eq hd2
            rw [if_pos ⟨hd_pair, rfl⟩, hd1_eq, ArithmeticFunction.ofPowerSeries_apply_one, hg_const]
          · rw [if_neg (fun h => hm1 h.2)]
            rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
            · rfl
            · rintro ⟨j, hj⟩
              have hj0 : j ≠ 0 := by
                intro hj0; subst hj0; rw [pow_zero] at hj
                exact hm1 (hd1_eq.symm.trans hj.symm)
              have hqv_dvd_m : q v ∣ m := by
                rw [← hd1_eq, ← hj]
                exact dvd_pow_self (q v) hj0
              have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow (hqv_dvd_m.trans hm)
              exact hqv_ne ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqv_dvd_p)
        · rw [if_neg hd2, mul_zero, if_neg]
          rintro ⟨rfl, _⟩; exact hd2 rfl
      rw [Finset.sum_congr rfl hterm]
      by_cases hm1 : m = 1
      · subst hm1
        rw [if_pos rfl, Finset.sum_eq_single (1, 1)]
        · simp
        · intro d _ hd1; simp [hd1]
        · intro h
          exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one 1, one_ne_zero⟩)).elim
      · rw [if_neg hm1]
        exact Finset.sum_eq_zero fun d _ => by simp [hm1]
  rw [hsplit, ArithmeticFunction.mul_apply, Finset.sum_eq_single (p ^ k, 1)]
  · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
    dsimp [loc]
    rw [hqv₀, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
  · intro d hd hd_ne
    obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hd2_dvd : d.2 ∣ p ^ k := Dvd.intro_left d.1 hd_mul
    rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 hd2_dvd]
    by_cases hd2 : d.2 = 1
    · exfalso
      rw [hd2, mul_one] at hd_mul
      exact hd_ne (Prod.ext hd_mul hd2)
    · rw [if_neg hd2, mul_zero]
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim

private lemma localPolynomial_cases (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    ((W.minimal R).HasGoodReduction R ∧
      W.localPolynomial R =
        1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2) ∨
    W.localPolynomial R = 1 - X ∨
    W.localPolynomial R = 1 + X ∨
    W.localPolynomial R = 1 := by
  generalize hP : W.localPolynomial R = P
  unfold WeierstrassCurve.localPolynomial at hP
  split_ifs at hP with hgood
  · exact Or.inl ⟨hgood, hP.symm⟩
  · exact Or.inr (Or.inl hP.symm)
  · exact Or.inr (Or.inr (Or.inl hP.symm))
  · exact Or.inr (Or.inr (Or.inr hP.symm))

private lemma local_euler_factor (E : WeierstrassCurve ℚ) (p : ℕ) (hp : p.Prime) :
    (∃ (F : Type) (_ : Field F) (_ : Finite F) (W : WeierstrassCurve F),
      W.IsElliptic ∧ Nat.card F = p ∧
      E.LFunction p = (p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) ∧
      ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
        E.LFunction p * E.LFunction (p ^ (k + 1)) - p * E.LFunction (p ^ k)) ∨
    ((∀ k : ℕ, E.LFunction (p ^ (k + 1)) = E.LFunction p * E.LFunction (p ^ k)) ∧
      |E.LFunction p| ≤ 1) := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let g : PowerSeries ℤ := (E.baseChange K).localPowerSeries R
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := by
    dsimp only [R]
    rw [residueField_card_eq_prime v]
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
  have hL : ∀ k : ℕ, E.LFunction (p ^ k) = PowerSeries.coeff k g := fun k =>
    LFunction_prime_pow_eq E p hp k
  have hLp : E.LFunction p = PowerSeries.coeff 1 g := by
    simpa [pow_one] using hL 1
  have hg_eq : g = PowerSeries.invOfUnit
      (((E.baseChange K).localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1 := rfl
  rcases localPolynomial_cases R (E.baseChange K) with ⟨hgood, hpoly⟩ | hpoly | hpoly | hpoly
  · left
    rw [hcard] at hpoly
    let W' := (E.baseChange K).minimal R
    have hfin : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
    have hW_ell : (W'.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    let a : ℤ := (p : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
    have hg_quad : g = PowerSeries.invOfUnit
        (((1 - C a * X + C (p : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ)) 1 := by
      rw [hg_eq, hpoly]
    have hrec := coeff_invOfUnit_quad_rec a (p : ℤ)
    have hg1 : PowerSeries.coeff 1 g = a := by
      rw [hg_quad]; exact hrec.1
    have hg_rec : ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
        a * PowerSeries.coeff (k + 1) g - (p : ℤ) * PowerSeries.coeff k g := by
      intro k; rw [hg_quad]; exact hrec.2 k
    refine ⟨IsLocalRing.ResidueField R, inferInstance, hfin, W'.reduction R, hW_ell, hcard, ?_, ?_⟩
    · rw [hLp, hg1]
    · intro k
      rw [hL (k + 2), hL (k + 1), hL k, hLp, hg1]
      exact hg_rec k
  · right
    have hg_val : ∀ k : ℕ, PowerSeries.coeff k g = 1 := by
      intro k
      have hcast : ((1 - X : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.X := by simp
      rw [hg_eq, hpoly, hcast]
      exact coeff_invOfUnit_one_sub_X k
    refine ⟨fun k => ?_, ?_⟩
    · rw [hL (k + 1), hLp, hL k, hg_val (k + 1), hg_val 1, hg_val k, mul_one]
    · rw [hLp, hg_val 1]; norm_num
  · right
    have hg_val : ∀ k : ℕ, PowerSeries.coeff k g = (-1 : ℤ) ^ k := by
      intro k
      have hcast : ((1 + X : ℤ[X]) : PowerSeries ℤ) = 1 + PowerSeries.X := by simp
      rw [hg_eq, hpoly, hcast]
      exact coeff_invOfUnit_one_add_X k
    refine ⟨fun k => ?_, ?_⟩
    · rw [hL (k + 1), hLp, hL k, hg_val (k + 1), hg_val 1, hg_val k, pow_one, pow_succ']
    · rw [hLp, hg_val 1]; norm_num
  · right
    have hg_val : ∀ k : ℕ, PowerSeries.coeff k g = if k = 0 then 1 else 0 := by
      intro k
      have hcast : ((1 : ℤ[X]) : PowerSeries ℤ) = 1 := by simp
      rw [hg_eq, hpoly, hcast]
      exact coeff_invOfUnit_one k
    refine ⟨fun k => ?_, ?_⟩
    · rw [hL (k + 1), hLp, hg_val (k + 1), hg_val 1]
      simp
    · rw [hLp, hg_val 1]; norm_num

end WeakBSDR3H1R3H1R1H1R1H1R1H1

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1.H1 :=
  fun E _ p hp => WeakBSDR3H1R3H1R1H1R1H1R1H1.local_euler_factor E p hp
