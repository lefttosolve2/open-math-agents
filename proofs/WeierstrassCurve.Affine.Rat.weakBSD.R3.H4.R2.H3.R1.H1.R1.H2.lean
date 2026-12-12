import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H3.R1.H1.R1.H2
-- Credit: @LocalSymmetry
-- Standalone elementary proof that the Hasse-Weil L-series of any elliptic curve over Q
-- converges absolutely at s = 3, via |a_p| <= p, |(localPowerSeries).coeff k| <= (p+1)^k,
-- (p+1)^3 <= p^5, Euler product uniqueness, and p-series comparison at 4/3 > 1.

namespace NeonWeakBSDH2

open ArithmeticFunction IsDedekindDomain NumberField Polynomial

private lemma card_point_bounds {κ : Type*} [Field κ] [Finite κ]
    (W : WeierstrassCurve.Affine κ) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 1 + 2 * Nat.card κ := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  have hfin_sub : Finite {xy : κ × κ // W.Nonsingular xy.1 xy.2} := inferInstance
  have hfin_opt : Finite (WithZero {xy : κ × κ // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : κ × κ // W.Nonsingular xy.1 xy.2}))
  have hfin : Finite W.Point := Finite.of_equiv _ W.nonsingularPointEquiv.symm
  let : Fintype W.Point := Fintype.ofFinite W.Point
  constructor
  · have : Nonempty W.Point := ⟨.zero⟩
    exact Nat.card_pos
  · have heq : Nat.card W.Point = Nat.card {xy : κ × κ // W.Nonsingular xy.1 xy.2} + 1 := by
      rw [Nat.card_congr W.nonsingularPointEquiv]
      change Nat.card (Option {xy : κ × κ // W.Nonsingular xy.1 xy.2}) = _
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
    rw [heq]
    suffices h : Nat.card {xy : κ × κ // W.Nonsingular xy.1 xy.2} ≤ 2 * Nat.card κ by omega
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcard : Fintype.card {xy : κ × κ // W.Nonsingular xy.1 xy.2} =
        ∑ x : κ, (Finset.univ.filter (fun y : κ => W.Nonsingular x y)).card := by
      rw [Fintype.card_subtype]
      have hprod : (Finset.univ.filter fun xy : κ × κ => W.Nonsingular xy.1 xy.2) =
          Finset.univ.biUnion (fun x : κ =>
            (Finset.univ.filter fun y : κ => W.Nonsingular x y).map
              ⟨fun y => (x, y), fun y₁ y₂ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        exact ⟨fun h => ⟨x, y, h, rfl⟩, fun ⟨_, _, h, hxy⟩ => by cases hxy; exact h⟩
      rw [hprod, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hcard]
    calc ∑ x : κ, (Finset.univ.filter (fun y : κ => W.Nonsingular x y)).card
        ≤ ∑ _x : κ, 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hne : (Finset.univ.filter (fun y : κ => W.Nonsingular x y)).Nonempty
          · obtain ⟨y₀, hy₀⟩ := hne
            have hy₀_eq : W.Equation x y₀ := (Finset.mem_filter.mp hy₀).2.1
            have hsub : Finset.univ.filter (fun y : κ => W.Nonsingular x y) ⊆ {y₀, W.negY x y₀} := by
              intro y hy
              have hy_eq : W.Equation x y := (Finset.mem_filter.mp hy).2.1
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hneg : y = W.negY x y₀
              · exact Or.inr hneg
              · exact Or.inl (WeierstrassCurve.Affine.Y_eq_of_Y_ne hy_eq hy₀_eq rfl hneg)
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le 2
      _ = 2 * Fintype.card κ := by simp [mul_comm]

private lemma invOfUnit_quad_coeff_bound (a q : ℤ) (hq : 0 ≤ q) (ha : |a| ≤ q) :
    let P : ℤ[X] := 1 - C a * X + C q * X ^ 2
    ∀ k : ℕ, |(PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff k| ≤ (q + 1) ^ k := by
  intro P
  set S : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by
    simp [P]
  have hmul : (P : PowerSeries ℤ) * S = 1 := by
    simpa [S, Units.val_one] using PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) (1 : ℤˣ) hP0
  have hC : ∀ (z : ℤ) (k : ℕ), (z : ℤ[X]).coeff (k + 1) = 0 := fun z k => by
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C]; simp
  have hP_coeff : ∀ j : ℕ, (P : PowerSeries ℤ).coeff j =
      if j = 0 then 1 else if j = 1 then -a else if j = 2 then q else 0 := by
    intro j
    rw [Polynomial.coeff_coe]
    rcases j with _ | _ | _ | j <;>
      simp [P, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow, hC]
  have h0 : S.coeff 0 = 1 := by
    have := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, hP0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  have h1 : S.coeff 1 = a := by
    have := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0)] at this
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P : PowerSeries ℤ).coeff i * S.coeff j),
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_zero, hP_coeff 0, hP_coeff 1, h0] at this
    simp at this
    linarith
  have hrec : ∀ k : ℕ, S.coeff (k + 2) = a * S.coeff (k + 1) - q * S.coeff k := by
    intro k
    have := congrArg (PowerSeries.coeff (k + 2)) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : k + 2 ≠ 0)] at this
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P : PowerSeries ℤ).coeff i * S.coeff j)] at this
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at this
    have hrest : ∑ x ∈ Finset.range k, (P : PowerSeries ℤ).coeff (x + 3) * S.coeff (k + 2 - (x + 3)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hP_coeff (x + 3)]
      simp
    simp only [Nat.sub_zero, hP_coeff 0, hP_coeff 1, hP_coeff 2, ↓reduceIte, one_ne_zero,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at this
    have hsum' : ∑ x ∈ Finset.range k, (P : PowerSeries ℤ).coeff (x + 1 + 1 + 1) * S.coeff (k + 2 - (x + 1 + 1 + 1)) = 0 := hrest
    rw [hsum'] at this
    have hs1 : k + 2 - 1 = k + 1 := by omega
    have hs2 : k + 2 - 2 = k := by omega
    rw [hs1, hs2] at this
    linarith
  intro k
  induction k using Nat.twoStepInduction with
  | zero => rw [h0]; simp
  | one => rw [h1, pow_one]; linarith [ha]
  | more k ih0 ih1 =>
    rw [hrec k]
    calc |a * S.coeff (k + 1) - q * S.coeff k|
        ≤ |a * S.coeff (k + 1)| + |q * S.coeff k| := abs_sub _ _
      _ = |a| * |S.coeff (k + 1)| + q * |S.coeff k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq]
      _ ≤ q * (q + 1) ^ (k + 1) + q * (q + 1) ^ k := by
          have h1' := mul_le_mul ha ih1 (abs_nonneg _) hq
          have h2' := mul_le_mul_of_nonneg_left ih0 hq
          linarith
      _ ≤ (q + 1) ^ (k + 2) := by
          have hpow : (0 : ℤ) ≤ (q + 1) ^ k := pow_nonneg (by omega) k
          have hfac : q * (q + 1) ^ (k + 1) + q * (q + 1) ^ k = (q * (q + 1) + q) * (q + 1) ^ k := by ring
          have hrhs : (q + 1) ^ (k + 2) = (q + 1) ^ 2 * (q + 1) ^ k := by ring
          rw [hfac, hrhs]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hpow

private lemma invOfUnit_lin_coeff_bound (c : ℤ) (hc : |c| ≤ 1) :
    let P : ℤ[X] := 1 + C c * X
    ∀ k : ℕ, |(PowerSeries.invOfUnit (P : PowerSeries ℤ) 1).coeff k| ≤ 1 := by
  intro P
  set S : PowerSeries ℤ := PowerSeries.invOfUnit (P : PowerSeries ℤ) 1
  have hP0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = 1 := by simp [P]
  have hmul : (P : PowerSeries ℤ) * S = 1 := by
    simpa [S, Units.val_one] using PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) (1 : ℤˣ) hP0
  have hC : ∀ (z : ℤ) (k : ℕ), (z : ℤ[X]).coeff (k + 1) = 0 := fun z k => by
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C]; simp
  have hP_coeff : ∀ j : ℕ, (P : PowerSeries ℤ).coeff j =
      if j = 0 then 1 else if j = 1 then c else 0 := by
    intro j
    rw [Polynomial.coeff_coe]
    rcases j with _ | _ | j <;>
      simp [P, Polynomial.coeff_one, Polynomial.coeff_X, hC]
  intro k
  induction k with
  | zero =>
    have := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, hP0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff] at this
    rw [this]; norm_num
  | succ k ih =>
    have := congrArg (PowerSeries.coeff (k + 1)) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (by omega : k + 1 ≠ 0)] at this
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P : PowerSeries ℤ).coeff i * S.coeff j)] at this
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at this
    have hrest : ∑ x ∈ Finset.range k, (P : PowerSeries ℤ).coeff (x + 2) * S.coeff (k + 1 - (x + 2)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hP_coeff (x + 2)]; simp
    simp only [Nat.sub_zero, hP_coeff 0, hP_coeff 1, ↓reduceIte, one_ne_zero] at this
    have hrest' : ∑ x ∈ Finset.range k, (P : PowerSeries ℤ).coeff (x + 1 + 1) * S.coeff (k + 1 - (x + 1 + 1)) = 0 := hrest
    rw [hrest'] at this
    have hsk : S.coeff (k + 1) = -c * S.coeff k := by
      have hs1 : k + 1 - 1 = k := by omega
      rw [hs1] at this
      linarith
    rw [hsk, abs_mul, abs_neg]
    calc |c| * |S.coeff k| ≤ 1 * 1 := mul_le_mul hc ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma localPowerSeries_coeff_bound
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve K) (k : ℕ) :
    |(W.localPowerSeries R).coeff k| ≤ ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1) ^ k := by
  set q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
  have hq1 : (1 : ℤ) ≤ ((q : ℤ) + 1) ^ k := one_le_pow₀ (by omega)
  unfold WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with h1 h2 h3
  · have hpts := card_point_bounds ((W.minimal R).reduction R).toAffine
    have ha : |((q : ℤ) + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ))| ≤ (q : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    exact invOfUnit_quad_coeff_bound _ (q : ℤ) hq0 ha k
  · have hlin : (1 - X : ℤ[X]) = 1 + C (-1 : ℤ) * X := by simp [sub_eq_add_neg]
    rw [hlin]
    exact (invOfUnit_lin_coeff_bound (-1) (by norm_num) k).trans hq1
  · have hlin : (1 + X : ℤ[X]) = 1 + C (1 : ℤ) * X := by simp
    rw [hlin]
    exact (invOfUnit_lin_coeff_bound 1 (by norm_num) k).trans hq1
  · have hlin : (1 : ℤ[X]) = 1 + C (0 : ℤ) * X := by simp
    rw [hlin]
    exact (invOfUnit_lin_coeff_bound 0 (by norm_num) k).trans hq1

private lemma pow3_le_pow5_of_two_le (q : ℕ) (hq : 2 ≤ q) :
    ((q : ℤ) + 1) ^ 3 ≤ (q : ℤ) ^ 5 := by
  by_cases h2 : q = 2
  · subst h2; norm_num
  · have hq3 : (3 : ℤ) ≤ (q : ℤ) := by omega
    have h1 : (q : ℤ) + 1 ≤ 2 * (q : ℤ) := by omega
    have h2 : ((q : ℤ) + 1) ^ 3 ≤ 8 * (q : ℤ) ^ 3 := by
      calc ((q : ℤ) + 1) ^ 3 ≤ (2 * (q : ℤ)) ^ 3 := pow_le_pow_left₀ (by omega) h1 3
        _ = 8 * (q : ℤ) ^ 3 := by ring
    have h3 : (8 : ℤ) ≤ (q : ℤ) ^ 2 := by nlinarith
    have h4 : 8 * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 5 := by
      calc 8 * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ 2 * (q : ℤ) ^ 3 :=
            mul_le_mul_of_nonneg_right h3 (pow_nonneg (by omega) 3)
        _ = (q : ℤ) ^ 5 := by ring
    linarith

private lemma localEulerFactor_cube_le
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite (IsLocalRing.ResidueField R)]
    (hq2 : 2 ≤ Nat.card (IsLocalRing.ResidueField R))
    (W : WeierstrassCurve K) (n : ℕ) :
    |(W.localEulerFactor R) n| ^ 3 ≤ (n : ℤ) ^ 5 := by
  set q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq1 : 1 < q := by omega
  unfold WeierstrassCurve.localEulerFactor
  rw [ArithmeticFunction.ofPowerSeries_apply hq1]
  by_cases hn : ∃ k, q ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [(Nat.pow_right_injective hq1).extend_apply]
    have hcb := localPowerSeries_coeff_bound R W k
    calc |(W.localPowerSeries R).coeff k| ^ 3
        ≤ (((q : ℤ) + 1) ^ k) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hcb 3
      _ = (((q : ℤ) + 1) ^ 3) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ((q : ℤ) ^ 5) ^ k := pow_le_pow_left₀ (by positivity) (pow3_le_pow5_of_two_le q hq2) k
      _ = ((q ^ k : ℕ) : ℤ) ^ 5 := by push_cast; rw [← pow_mul, mul_comm, pow_mul]
  · rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply]
    simp only [abs_zero, zero_pow (by decide : 3 ≠ 0)]
    positivity


private lemma residueField_equiv_quotient (p : HeightOneSpectrum (𝓞 ℚ)) :
    Nonempty ((𝓞 ℚ ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) := by
  let ψ : 𝓞 ℚ →+* IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ) :=
    (IsLocalRing.residue (p.adicCompletionIntegers ℚ)).comp
      (algebraMap (𝓞 ℚ) (p.adicCompletionIntegers ℚ))
  have hval_alg : ∀ k : ℚ, Valued.v (algebraMap ℚ (p.adicCompletion ℚ) k) = p.valuation ℚ k :=
    fun k => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p k
  have hker : RingHom.ker ψ = p.asIdeal := by
    ext r
    rw [RingHom.mem_ker]
    change IsLocalRing.residue _ (algebraMap (𝓞 ℚ) (p.adicCompletionIntegers ℚ) r) = 0 ↔ r ∈ p.asIdeal
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
        HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
    have hv_eq : Valued.v (algebraMap ℚ (p.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ r)) =
        p.intValuation r := by
      rw [hval_alg, HeightOneSpectrum.valuation_of_algebraMap]
    change ¬ Valued.v (algebraMap ℚ (p.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ r)) = 1 ↔ r ∈ p.asIdeal
    rw [hv_eq]
    constructor
    · intro hne
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem p r).mp
        (lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one p r) hne)
    · intro hr
      exact ne_of_lt ((HeightOneSpectrum.intValuation_lt_one_iff_mem p r).mpr hr)
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {z : p.adicCompletion ℚ | Valued.v (z - x.1) < 1} := by
      simpa using (Valued.isOpen_ball (R := p.adicCompletion ℚ) 1).preimage
        (continuous_sub_right x.1)
    have hmem : x.1 ∈ {z : p.adicCompletion ℚ | Valued.v (z - x.1) < 1} := by
      simp
    have hdense : DenseRange (algebraMap ℚ (p.adicCompletion ℚ)) :=
      HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 ℚ) (K := ℚ) (v := p)
    obtain ⟨q, hq_ball⟩ := hdense.exists_mem_open hopen ⟨x.1, hmem⟩
    have hq_dist : Valued.v (algebraMap ℚ (p.adicCompletion ℚ) q - x.1) < 1 := hq_ball
    have hq_le : p.valuation ℚ q ≤ 1 := by
      rw [← hval_alg q]
      have h1 : algebraMap ℚ (p.adicCompletion ℚ) q =
          (algebraMap ℚ (p.adicCompletion ℚ) q - x.1) + x.1 := by ring
      rw [h1]
      exact (Valuation.map_add_le_max' _ _ _).trans
        (max_le hq_dist.le (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ p |>.mp x.2))
    have hden_not_mem : (q.den : 𝓞 ℚ) ∉ p.asIdeal :=
      (Rat.valuation_le_one_iff_den (R := 𝓞 ℚ) (𝔭 := p)).mp hq_le
    let : Field (𝓞 ℚ ⧸ p.asIdeal) := @Ideal.Quotient.field _ _ p.asIdeal p.isMaximal
    let π := Ideal.Quotient.mk p.asIdeal
    have hden_ne : π (q.den : 𝓞 ℚ) ≠ 0 := by
      intro h0
      exact hden_not_mem ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((π (q.num : 𝓞 ℚ)) * (π (q.den : 𝓞 ℚ))⁻¹)
    have hdiff_mem : r * (q.den : 𝓞 ℚ) - (q.num : 𝓞 ℚ) ∈ p.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      change π r * π (q.den : 𝓞 ℚ) - π (q.num : 𝓞 ℚ) = 0
      rw [hr, mul_assoc, inv_mul_cancel₀ hden_ne, mul_one, sub_self]
    have hval_rq : p.valuation ℚ (algebraMap (𝓞 ℚ) ℚ r - q) < 1 := by
      have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have heq : algebraMap (𝓞 ℚ) ℚ r - q =
          algebraMap (𝓞 ℚ) ℚ (r * (q.den : 𝓞 ℚ) - (q.num : 𝓞 ℚ)) / algebraMap (𝓞 ℚ) ℚ (q.den : 𝓞 ℚ) := by
        rw [map_sub, map_mul, map_natCast, map_intCast, sub_div, mul_div_cancel_right₀ _ hqden0,
            Rat.num_div_den]
      rw [heq, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.valuation_of_algebraMap]
      have hden_val : p.intValuation (q.den : 𝓞 ℚ) = 1 :=
        le_antisymm (HeightOneSpectrum.intValuation_le_one p _)
          (not_lt.mp fun hlt => hden_not_mem ((HeightOneSpectrum.intValuation_lt_one_iff_mem p _).mp hlt))
      rw [hden_val, div_one]
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem p _).mpr hdiff_mem
    refine ⟨r, ?_⟩
    change IsLocalRing.residue _ (algebraMap (𝓞 ℚ) (p.adicCompletionIntegers ℚ) r) =
      IsLocalRing.residue _ x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hval_sub : Valued.v ((algebraMap (𝓞 ℚ) (p.adicCompletionIntegers ℚ) r - x : p.adicCompletionIntegers ℚ) : p.adicCompletion ℚ) < 1 := by
      have hcoe : ((algebraMap (𝓞 ℚ) (p.adicCompletionIntegers ℚ) r - x : p.adicCompletionIntegers ℚ) : p.adicCompletion ℚ) =
          algebraMap ℚ (p.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ r - q) +
            (algebraMap ℚ (p.adicCompletion ℚ) q - x.1) := by
        change ((algebraMap (𝓞 ℚ) (p.adicCompletionIntegers ℚ) r : p.adicCompletionIntegers ℚ) : p.adicCompletion ℚ) - x.1 = _
        rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply, map_sub]
        change algebraMap ℚ (p.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ r) - x.1 = _
        ring
      rw [hcoe]
      refine (Valuation.map_add_le_max' _ _ _).trans_lt (max_lt ?_ hq_dist)
      change Valued.v (algebraMap ℚ (p.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ r - q)) < 1
      rwa [hval_alg]
    exact ne_of_lt hval_sub
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private lemma residueField_rat_prime_and_inj :
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) ∧
      (Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))).Prime) ∧
    Function.Injective (fun p : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))) := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hprime_ideals : ∀ p : HeightOneSpectrum (𝓞 ℚ),
      ∃ q : ℕ, q.Prime ∧
        Ideal.map e.toRingHom p.asIdeal = Ideal.span {(q : ℤ)} ∧
        Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) ∧
        Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) = q := by
    intro p
    let I : Ideal ℤ := Ideal.map e.toRingHom p.asIdeal
    have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv e
    have hI_ne_bot : I ≠ ⊥ := by
      intro hbot
      apply p.ne_bot
      rw [eq_bot_iff]
      intro x hx
      have hxI : e x ∈ I := Ideal.mem_map_of_mem e.toRingHom hx
      rw [hbot, Ideal.mem_bot] at hxI
      exact Ideal.mem_bot.mpr (e.injective (hxI.trans (map_zero e).symm))
    let g : ℤ := Submodule.IsPrincipal.generator I
    have hI_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_zero] at hI_span
      exact hI_ne_bot hI_span
    have hg_prime : Prime g := (Ideal.span_singleton_prime hg_ne).mp (hI_span ▸ hI_prime)
    let q : ℕ := g.natAbs
    have hq_prime : q.Prime := Int.prime_iff_natAbs_prime.mp hg_prime
    have hI_span_q : I = Ideal.span {(q : ℤ)} := by
      rw [hI_span, Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_natAbs g
    obtain ⟨eRes⟩ := residueField_equiv_quotient p
    have e1 : (𝓞 ℚ ⧸ p.asIdeal) ≃+* (ℤ ⧸ I) := Ideal.quotientEquiv p.asIdeal I e rfl
    have e2 : (ℤ ⧸ I) ≃+* (ℤ ⧸ Ideal.span {(q : ℤ)}) := Ideal.quotEquivOfEq hI_span_q
    have e3 : (ℤ ⧸ Ideal.span {(q : ℤ)}) ≃+* ZMod q := Int.quotientSpanNatEquivZMod q
    let eAll : IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ) ≃+* ZMod q :=
      eRes.symm.trans (e1.trans (e2.trans e3))
    have : NeZero q := ⟨hq_prime.ne_zero⟩
    have hfin : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) :=
      Finite.of_equiv (ZMod q) eAll.symm.toEquiv
    have hcard : Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) = q := by
      rw [Nat.card_congr eAll.toEquiv, Nat.card_zmod]
    exact ⟨q, hq_prime, hI_span_q, hfin, hcard⟩
  constructor
  · intro p
    obtain ⟨q, hq, _, hfin, hcard⟩ := hprime_ideals p
    exact ⟨hfin, hcard.symm ▸ hq⟩
  · intro p₁ p₂ heq
    obtain ⟨q₁, _, hI₁, _, hc₁⟩ := hprime_ideals p₁
    obtain ⟨q₂, _, hI₂, _, hc₂⟩ := hprime_ideals p₂
    have hqeq : q₁ = q₂ := hc₁.symm.trans (heq.trans hc₂)
    have hIeq : Ideal.map e.toRingHom p₁.asIdeal = Ideal.map e.toRingHom p₂.asIdeal := by
      rw [hI₁, hI₂, hqeq]
    apply HeightOneSpectrum.ext
    ext x
    constructor
    · intro hx
      have hx' : e x ∈ Ideal.map e.toRingHom p₂.asIdeal := hIeq ▸ Ideal.mem_map_of_mem e.toRingHom hx
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      exact (e.injective hyx) ▸ hy
    · intro hx
      have hx' : e x ∈ Ideal.map e.toRingHom p₁.asIdeal := hIeq.symm ▸ Ideal.mem_map_of_mem e.toRingHom hx
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx'
      obtain ⟨y, hy, hyx⟩ := hx'
      exact (e.injective hyx) ▸ hy

private lemma LFunction_cube_le_pow5 (E : WeierstrassCurve.Affine ℚ) (n : ℕ) :
    |E.LFunction n| ^ 3 ≤ (n : ℤ) ^ 5 := by
  classical
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun p => Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun p => (E.baseChange (p.adicCompletion ℚ)).localPowerSeries (p.adicCompletionIntegers ℚ)
  let f : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun p => (E.baseChange (p.adicCompletion ℚ)).localEulerFactor (p.adicCompletionIntegers ℚ)
  have hfin_prime := residueField_rat_prime_and_inj.1
  have hq_inj : Function.Injective q := residueField_rat_prime_and_inj.2
  have hq_north : Northcott q :=
    ⟨fun B => (Set.finite_Iic B).preimage hq_inj.injOn⟩
  have hF0 : ∀ p, (F p).constantCoeff = 1 := by
    intro p
    change PowerSeries.constantCoeff (PowerSeries.invOfUnit _ 1) = 1
    have hP0 : PowerSeries.constantCoeff
        (((E.baseChange (p.adicCompletion ℚ)).localPolynomial (p.adicCompletionIntegers ℚ) : Polynomial ℤ) : PowerSeries ℤ) = 1 := by
      unfold WeierstrassCurve.localPolynomial
      split_ifs <;> simp
    have hmul := PowerSeries.mul_invOfUnit _ (1 : ℤˣ) hP0
    have := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, hP0, one_mul] at this
    exact this
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q F hF0 n
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp hev
  have hEn : E.LFunction n = (∏ p ∈ s, f p) n := (hs s le_rfl).symm
  rw [hEn]
  -- Prove by induction on s that for all m:
  -- (1) |(∏ p ∈ s, f p) m|^3 ≤ m^5
  -- (2) (∏ p ∈ s, f p) m ≠ 0 → m ≠ 0 ∧ ∀ r, r.Prime → r ∣ m → ∃ p ∈ s, q p = r
  suffices hmain : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))) (m : ℕ),
      |(∏ p ∈ t, f p) m| ^ 3 ≤ (m : ℤ) ^ 5 ∧
      ((∏ p ∈ t, f p) m ≠ 0 → m ≠ 0 ∧ ∀ r, r.Prime → r ∣ m → ∃ p ∈ t, q p = r) from
    (hmain s n).1
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro m
    simp only [Finset.prod_empty]
    constructor
    · by_cases hm : m = 1
      · subst hm; simp
      · simp [ArithmeticFunction.one_apply_ne hm]
    · intro hne
      by_cases hm : m = 1
      · subst hm
        exact ⟨by decide, fun r hr h1 => absurd (Nat.dvd_one.mp h1) hr.ne_one⟩
      · exact absurd (ArithmeticFunction.one_apply_ne hm) hne
  | @insert p t hp ih =>
    intro m
    rw [Finset.prod_insert hp, ArithmeticFunction.mul_apply]
    have : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) := (hfin_prime p).1
    have hqp : (q p).Prime := (hfin_prime p).2
    have hqp1 : 1 < q p := hqp.one_lt
    have hfp_supp : ∀ d, f p d ≠ 0 → ∃ k, (q p) ^ k = d := by
      intro d hd
      by_contra hno
      apply hd
      change ArithmeticFunction.ofPowerSeries (q p) (F p) d = 0
      rw [ArithmeticFunction.ofPowerSeries_apply hqp1, Function.extend_apply' _ _ _ hno]
      rfl
    have hfp_bound : ∀ d, |f p d| ^ 3 ≤ (d : ℤ) ^ 5 :=
      localEulerFactor_cube_le (p.adicCompletionIntegers ℚ) hqp.two_le (E.baseChange (p.adicCompletion ℚ))
    -- At most one term in m.divisorsAntidiagonal is nonzero!
    have huniq : ∀ x ∈ m.divisorsAntidiagonal, ∀ y ∈ m.divisorsAntidiagonal,
        f p x.1 * (∏ r ∈ t, f r) x.2 ≠ 0 → f p y.1 * (∏ r ∈ t, f r) y.2 ≠ 0 → x = y := by
      intro x hx y hy hnx hny
      obtain ⟨hxm, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      obtain ⟨hym, _⟩ := Nat.mem_divisorsAntidiagonal.mp hy
      obtain ⟨kx, hkx⟩ := hfp_supp x.1 (left_ne_zero_of_mul hnx)
      obtain ⟨ky, hky⟩ := hfp_supp y.1 (left_ne_zero_of_mul hny)
      have hndvd_x : ¬ (q p) ∣ x.2 := by
        intro hdvd
        obtain ⟨p', hp't, hqp'⟩ := ((ih x.2).2 (right_ne_zero_of_mul hnx)).2 (q p) hqp hdvd
        exact hp ((hq_inj hqp') ▸ hp't)
      have hndvd_y : ¬ (q p) ∣ y.2 := by
        intro hdvd
        obtain ⟨p', hp't, hqp'⟩ := ((ih y.2).2 (right_ne_zero_of_mul hny)).2 (q p) hqp hdvd
        exact hp ((hq_inj hqp') ▸ hp't)
      have hpx : m.factorization (q p) = kx := by
        rw [← hxm, ← hkx, Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero)
            ((ih x.2).2 (right_ne_zero_of_mul hnx)).1, Finsupp.add_apply,
            hqp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hndvd_x, add_zero]
      have hpy : m.factorization (q p) = ky := by
        rw [← hym, ← hky, Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero)
            ((ih y.2).2 (right_ne_zero_of_mul hny)).1, Finsupp.add_apply,
            hqp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hndvd_y, add_zero]
      have h1 : x.1 = y.1 := by rw [← hkx, ← hky, ← hpx, hpy]
      have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (by rw [← hkx]; exact pow_pos hqp.pos _)
        (hxm.trans (hym.symm.trans (by rw [h1])))
      exact Prod.ext h1 h2
    by_cases hex : ∃ x ∈ m.divisorsAntidiagonal, f p x.1 * (∏ r ∈ t, f r) x.2 ≠ 0
    · obtain ⟨x, hx, hnx⟩ := hex
      have hsum_eq : ∑ y ∈ m.divisorsAntidiagonal, f p y.1 * (∏ r ∈ t, f r) y.2 =
          f p x.1 * (∏ r ∈ t, f r) x.2 := by
        refine Finset.sum_eq_single x ?_ (fun h => absurd hx h)
        intro y hy hyx
        by_contra hny
        exact hyx (huniq y hy x hx hny hnx)
      rw [hsum_eq]
      obtain ⟨hxm, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      constructor
      · rw [abs_mul, mul_pow]
        calc |f p x.1| ^ 3 * |(∏ r ∈ t, f r) x.2| ^ 3
            ≤ (x.1 : ℤ) ^ 5 * (x.2 : ℤ) ^ 5 :=
              mul_le_mul (hfp_bound x.1) (ih x.2).1 (by positivity) (by positivity)
          _ = ((x.1 * x.2 : ℕ) : ℤ) ^ 5 := by push_cast; ring
          _ = (m : ℤ) ^ 5 := by rw [hxm]
      · intro _
        refine ⟨hm0, fun r hr hrd => ?_⟩
        rw [← hxm] at hrd
        rcases hr.dvd_mul.mp hrd with h1 | h2
        · obtain ⟨k, hk⟩ := hfp_supp x.1 (left_ne_zero_of_mul hnx)
          rw [← hk] at h1
          have hrp := (Nat.prime_dvd_prime_iff_eq hr hqp).mp (hr.dvd_of_dvd_pow h1)
          exact ⟨p, Finset.mem_insert_self p t, hrp.symm⟩
        · obtain ⟨p', hp't, hqp'⟩ := ((ih x.2).2 (right_ne_zero_of_mul hnx)).2 r hr h2
          exact ⟨p', Finset.mem_insert_of_mem hp't, hqp'⟩
    · push Not at hex
      have hsum0 : ∑ y ∈ m.divisorsAntidiagonal, f p y.1 * (∏ r ∈ t, f r) y.2 = 0 :=
        Finset.sum_eq_zero hex
      rw [hsum0]
      exact ⟨by simp, fun h => absurd rfl h⟩

private theorem lseries_summable_three (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 3 := by
  unfold LSeriesSummable
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (4 / 3 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3)
  refine Summable.of_norm_bounded hsum fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hre : (3 : ℂ).re = 3 := by simp
    rw [hre, Complex.norm_intCast]
    have hcube : (|(E.LFunction n : ℝ)|) ^ 3 ≤ (n : ℝ) ^ 5 := by
      have hZ := LFunction_cube_le_pow5 E n
      exact_mod_cast hZ
    have habs : |(E.LFunction n : ℝ)| ≤ (n : ℝ) ^ (5 / 3 : ℝ) := by
      have h1 : (|(E.LFunction n : ℝ)|) ^ (3 : ℕ) ≤ ((n : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (5 / 3 : ℝ)) 3, ← Real.rpow_mul hn_pos.le]
        norm_num
        exact_mod_cast hcube
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h1
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos 3)]
    calc |(E.LFunction n : ℝ)| ≤ (n : ℝ) ^ (5 / 3 : ℝ) := habs
      _ = ((n : ℝ) ^ (4 / 3 : ℝ))⁻¹ * (n : ℝ) ^ (3 : ℝ) := by
          rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
          norm_num

end NeonWeakBSDH2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1_H1_R1.H2 :=
  fun E _ => NeonWeakBSDH2.lseries_summable_three E
