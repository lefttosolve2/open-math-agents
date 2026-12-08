import OMAStatements.S_oeis_a328537

-- Problem: A328537: First members of a list of seven pairs connected with parity of sums of partition numbers in arithmetic progressions.
-- Upstream: formal-conjectures statements/oeis-a328537.lean:0 (declaration OMA.S_oeis_a328537.main)
-- Credit: @zxcipo753

namespace OMA.S_oeis_a328537.Proof

open scoped PowerSeries.WithPiTopology
open Finset PowerSeries

private noncomputable def fSeries (a : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if IsSquare (a * n + 1) then 1 else 0

private lemma coeff_fSeries (a n : ℕ) :
    (fSeries a).coeff n = if IsSquare (a * n + 1) then 1 else 0 :=
  PowerSeries.coeff_mk _ _

private lemma coeff_fSeries_zero (a : ℕ) : (fSeries a).coeff 0 = 1 := by
  rw [coeff_fSeries]
  simp

private noncomputable def partSeries : PowerSeries (ZMod 2) :=
  Nat.Partition.genFun (fun _ _ => (1 : ZMod 2))

private lemma coeff_partSeries (n : ℕ) :
    partSeries.coeff n = (partitionCount n : ZMod 2) := by
  rw [partSeries, Nat.Partition.coeff_genFun]
  simp [partitionCount]

private lemma zmod2_eq_one_iff (m : ℕ) : ((m : ZMod 2) = 1) ↔ m % 2 = 1 := by
  have h : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [h]
  have hlt : m % 2 < 2 := Nat.mod_lt m (by omega)
  interval_cases (m % 2) <;> decide

private lemma coeff_fSeries_mul_partSeries (a n : ℕ) :
    (fSeries a * partSeries).coeff n = (squareSum a n : ZMod 2) := by
  rw [PowerSeries.coeff_mul, squareSum, Nat.cast_sum, Finset.sum_filter]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m => (fSeries a).coeff k * partSeries.coeff m)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_fSeries, coeff_partSeries]
  split_ifs <;> simp

private lemma one_sub_X_pow_mul_geom (i : ℕ) :
    ((1 - (X : PowerSeries (ZMod 2)) ^ (i + 1)) *
      (1 + ∑' j, (1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1)))) = 1 := by
  let S : PowerSeries (ZMod 2) :=
    1 + ∑' j, (1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))
  have hS : ∀ m : ℕ, S.coeff m = if (i + 1) ∣ m then 1 else 0 := by
    intro m
    have hsum := (Nat.Partition.summable_genFun_term (fun _ _ => (1 : ZMod 2)) i).map_tsum _
      (PowerSeries.WithPiTopology.continuous_coeff (ZMod 2) m)
    change (1 : PowerSeries (ZMod 2)).coeff m +
      (∑' j, (1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))).coeff m = _
    rw [hsum]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [PowerSeries.coeff_one, ↓reduceIte, dvd_zero]
      have hz : ∀ j : ℕ, ((1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))).coeff 0 = 0 := by
        intro j
        rw [map_smul, PowerSeries.coeff_X_pow]
        have : (i + 1) * (j + 1) ≠ 0 := by positivity
        simp [this.symm]
      simp_rw [hz]
      simp
    · simp only [PowerSeries.coeff_one, hm0, ↓reduceIte, zero_add]
      by_cases hdvd : (i + 1) ∣ m
      · rcases hdvd with ⟨q, hq⟩
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hq; exact absurd hq hm0
          · exact hqp
        rw [tsum_eq_single (q - 1)]
        · rw [map_smul, PowerSeries.coeff_X_pow, one_smul]
          have hmul : m = (i + 1) * (q - 1 + 1) := by
            rw [Nat.sub_add_cancel hqpos]; exact hq
          simp [hmul]
        · intro j hj
          rw [map_smul, PowerSeries.coeff_X_pow, one_smul]
          have hne : m ≠ (i + 1) * (j + 1) := by
            intro heq
            rw [hq] at heq
            have : q = j + 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) heq
            omega
          simp [hne]
      · simp only [hdvd, ↓reduceIte]
        have hz : ∀ j : ℕ, ((1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1))).coeff m = 0 := by
          intro j
          rw [map_smul, PowerSeries.coeff_X_pow, one_smul]
          have hne : m ≠ (i + 1) * (j + 1) := fun heq => hdvd ⟨j + 1, heq⟩
          simp [hne]
        simp_rw [hz]
        simp
  ext n
  change ((1 - (X : PowerSeries (ZMod 2)) ^ (i + 1)) * S).coeff n = (1 : PowerSeries (ZMod 2)).coeff n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  rw [hS n]
  by_cases hn0 : n = 0
  · subst hn0
    simp [PowerSeries.coeff_one]
  · simp only [PowerSeries.coeff_one, hn0, ↓reduceIte]
    by_cases hle : i + 1 ≤ n
    · rw [if_pos hle, hS (n - (i + 1))]
      have hiff : (i + 1) ∣ n ↔ (i + 1) ∣ (n - (i + 1)) := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have hq1 : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hp
            · simp at hq; omega
            · exact hp
          rw [Nat.mul_sub_left_distrib, mul_one, ← hq]
        · rintro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          rw [Nat.mul_add, mul_one, ← hq, Nat.sub_add_cancel hle]
      by_cases hd : (i + 1) ∣ n
      · rw [if_pos hd, if_pos (hiff.mp hd), sub_self]
      · rw [if_neg hd, if_neg (mt hiff.mpr hd), sub_self]
    · rw [if_neg hle, sub_zero]
      have hndvd : ¬ (i + 1) ∣ n := by
        intro hd
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
        omega
      rw [if_neg hndvd]

private lemma two_mul_pentagonal (k : ℤ) : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := by
  have h := two_mul_natCast_pentagonal_neg (-k)
  rw [neg_neg] at h
  linarith

private lemma pentagonal_range_iff (n : ℕ) :
    n ∈ Set.range pentagonal ↔ IsSquare (24 * n + 1) := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨(6 * k - 1).natAbs, ?_⟩
    have hp := two_mul_pentagonal k
    have hsq : (((6 * k - 1).natAbs : ℕ) : ℤ) ^ 2 = (6 * k - 1) ^ 2 := by simp
    have hz : 24 * (pentagonal k : ℤ) + 1 = (((6 * k - 1).natAbs : ℕ) : ℤ) ^ 2 := by
      rw [hsq]; linarith
    have hn : 24 * pentagonal k + 1 = (6 * k - 1).natAbs ^ 2 := by exact_mod_cast hz
    rw [sq] at hn; exact hn
  · rintro ⟨r, hr⟩
    have hr6 : r % 6 = 1 ∨ r % 6 = 5 := by
      have h6 : (r % 6) * (r % 6) % 6 = 1 := by
        have : (r * r) % 6 = 1 := by omega
        simpa [Nat.mul_mod] using this
      have hlt : r % 6 < 6 := Nat.mod_lt r (by omega)
      interval_cases h : r % 6 <;> simp_all
    rcases hr6 with h1 | h5
    · refine ⟨-((r / 6 : ℕ) : ℤ), ?_⟩
      have hp := two_mul_natCast_pentagonal_neg (r / 6 : ℕ)
      have hrm : (r : ℤ) = 6 * ((r / 6 : ℕ) : ℤ) + 1 := by omega
      have hrz : 24 * (n : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
      have : (pentagonal (-(r / 6 : ℕ)) : ℤ) = (n : ℤ) := by nlinarith
      exact_mod_cast this
    · refine ⟨((r / 6 : ℕ) : ℤ) + 1, ?_⟩
      have hp := two_mul_pentagonal (((r / 6 : ℕ) : ℤ) + 1)
      have hrm : (r : ℤ) = 6 * ((r / 6 : ℕ) : ℤ) + 5 := by omega
      have hrz : 24 * (n : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
      have : (pentagonal (((r / 6 : ℕ) : ℤ) + 1) : ℤ) = (n : ℤ) := by nlinarith
      exact_mod_cast this

private lemma pentagonalSeries_eq_fSeries24 :
    PowerSeries.pentagonalSeries (ZMod 2) = fSeries 24 := by
  ext n
  rw [coeff_fSeries]
  by_cases h : n ∈ Set.range pentagonal
  · rcases h with ⟨k, rfl⟩
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, if_pos ((pentagonal_range_iff _).mp ⟨k, rfl⟩)]
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> rw [h] <;> decide
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 2) h, if_neg (mt (pentagonal_range_iff n).mpr h)]

private lemma fSeries24_mul_partSeries : fSeries 24 * partSeries = 1 := by
  rw [← pentagonalSeries_eq_fSeries24]
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
  have h2 := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ZMod 2))
  have hmul := h1.mul h2
  have hfun : (fun i : ℕ =>
      (1 - (X : PowerSeries (ZMod 2)) ^ (i + 1)) *
      (1 + ∑' j, (1 : ZMod 2) • (X : PowerSeries (ZMod 2)) ^ ((i + 1) * (j + 1)))) = fun _ => 1 := by
    funext i
    exact one_sub_X_pow_mul_geom i
  rw [hfun] at hmul
  exact hmul.unique hasProd_one

private lemma parityIdentity_iff_series (a b : ℕ) :
    ParityIdentity a b ↔ fSeries a = fSeries b * fSeries 24 := by
  have h1 : ParityIdentity a b ↔ fSeries a * partSeries = fSeries b := by
    constructor
    · intro h
      ext n
      rw [coeff_fSeries_mul_partSeries, coeff_fSeries]
      have hn := h n
      by_cases hsq : IsSquare (b * n + 1)
      · rw [if_pos hsq, zmod2_eq_one_iff]
        exact hn.mpr hsq
      · rw [if_neg hsq]
        have hne : squareSum a n % 2 ≠ 1 := fun h1 => hsq (hn.mp h1)
        have h0 : squareSum a n % 2 = 0 := by omega
        rw [← ZMod.natCast_mod, h0]; rfl
    · intro h n
      have hc : (fSeries a * partSeries).coeff n = (fSeries b).coeff n := congrArg (PowerSeries.coeff n) h
      rw [coeff_fSeries_mul_partSeries, coeff_fSeries] at hc
      rw [← zmod2_eq_one_iff, hc]
      by_cases hsq : IsSquare (b * n + 1)
      · simp [hsq]
      · simp [hsq]
  rw [h1]
  constructor
  · intro h
    calc fSeries a = fSeries a * (partSeries * fSeries 24) := by
          rw [mul_comm partSeries, fSeries24_mul_partSeries, mul_one]
      _ = (fSeries a * partSeries) * fSeries 24 := by rw [mul_assoc]
      _ = fSeries b * fSeries 24 := by rw [h]
  · intro h
    calc fSeries a * partSeries = (fSeries b * fSeries 24) * partSeries := by rw [h]
      _ = fSeries b * (fSeries 24 * partSeries) := by rw [mul_assoc]
      _ = fSeries b := by rw [fSeries24_mul_partSeries, mul_one]

/-! ### Part 2: Forward direction (Hong-Zhang Proposition 2.1) -/

private lemma exists_sq_mul_squarefree (N : ℕ) (hN : 0 < N) :
    ∃ m d : ℕ, 0 < m ∧ 0 < d ∧ Squarefree d ∧ N = m ^ 2 * d := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsf : Squarefree N
    · exact ⟨1, N, by omega, hN, hsf, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      rcases hsf with ⟨p, hp, hpp⟩
      have hp2pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
      have hdiv : N / (p * p) < N := Nat.div_lt_self hN (by nlinarith [hp.two_le])
      have hdivpos : 0 < N / (p * p) := Nat.div_pos (Nat.le_of_dvd hN hpp) hp2pos
      obtain ⟨m, d, hm, hd, hdsf, heq⟩ := ih (N / (p * p)) hdiv hdivpos
      refine ⟨p * m, d, Nat.mul_pos hp.pos hm, hd, hdsf, ?_⟩
      have hmul : N = (p * p) * (N / (p * p)) := (Nat.mul_div_cancel' hpp).symm
      rw [hmul, heq]
      ring

private lemma exists_prime_legendre_neg_one (N : ℕ) (hN : 0 < N) :
    ∃ p : ℕ, ∃ hp : p.Prime, p ≠ 2 ∧ ¬ p ∣ N ∧ @legendreSym p ⟨hp⟩ (-(N : ℤ)) = -1 := by
  obtain ⟨m, d, hm, hd, hdsf, rfl⟩ := exists_sq_mul_squarefree N hN
  have hleg_sq : ∀ (p : ℕ), [Fact p.Prime] → ¬ p ∣ m →
      legendreSym p (-((m ^ 2 * d : ℕ) : ℤ)) = legendreSym p (-(d : ℤ)) := by
    intro p _ hpm
    have hcast : (-((m ^ 2 * d : ℕ) : ℤ)) = (m : ℤ) * (m : ℤ) * (-(d : ℤ)) := by push_cast; ring
    rw [hcast, legendreSym.mul, legendreSym.mul, ← sq, legendreSym.sq_one]
    · ring
    · intro h0
      apply hpm
      exact Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) p).mp h0)
  by_cases hd1 : d = 1
  · subst hd1
    have hcop : Nat.Coprime 3 4 := by decide
    obtain ⟨p, hp_gt, hp_pr, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq (m ^ 2 * 1 + 4) (by omega : 4 ≠ 0) hcop
    have : Fact p.Prime := ⟨hp_pr⟩
    have hp2 : p ≠ 2 := by omega
    have hpndvd : ¬ p ∣ m ^ 2 * 1 := by
      intro hdvd
      have := Nat.le_of_dvd (by positivity) hdvd
      omega
    have hpm : ¬ p ∣ m := fun h => hpndvd (by simpa using dvd_pow h (by omega : 2 ≠ 0))
    refine ⟨p, hp_pr, hp2, hpndvd, ?_⟩
    rw [hleg_sq p hpm]
    simp only [Nat.cast_one]
    have hmod4 : p % 4 = 3 := hp_mod
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hmod4]
  · by_cases hd2 : d = 2
    · subst hd2
      have hcop : Nat.Coprime 5 8 := by decide
      obtain ⟨p, hp_gt, hp_pr, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq (m ^ 2 * 2 + 8) (by omega : 8 ≠ 0) hcop
      have : Fact p.Prime := ⟨hp_pr⟩
      have hp2 : p ≠ 2 := by omega
      have hpndvd : ¬ p ∣ m ^ 2 * 2 := by
        intro hdvd
        have := Nat.le_of_dvd (by positivity) hdvd
        omega
      have hpm : ¬ p ∣ m := fun h => hpndvd (dvd_mul_of_dvd_left (dvd_pow h (by omega : 2 ≠ 0)) 2)
      refine ⟨p, hp_pr, hp2, hpndvd, ?_⟩
      rw [hleg_sq p hpm]
      have hmod8 : p % 8 = 5 := hp_mod
      have hmod4 : p % 4 = 1 := by omega
      have hmod2 : p % 2 = 1 := by omega
      have hneg1 : legendreSym p (-1 : ℤ) = 1 := by
        rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hmod4]
      have htwo : legendreSym p (2 : ℤ) = -1 := by
        rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hmod8, hmod2]
      have hcast : (-(2 : ℕ) : ℤ) = (-1 : ℤ) * 2 := by ring
      rw [hcast, legendreSym.mul, hneg1, htwo]
      ring
    · -- d > 2 and Squarefree d implies d has an odd prime factor q
      have hodd_exists : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ d := by
        by_contra hno
        push Not at hno
        have h2pow : ∀ q : ℕ, q.Prime → q ∣ d → q = 2 := by
          intro q hq hqd
          by_contra hq2
          exact hno q hq hq2 hqd
        rcases Nat.even_or_odd d with ⟨k, hk⟩ | hodd
        · have hd_eq : d = 2 * k := by omega
          have hk1 : k = 1 := by
            by_contra hk1
            obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
            have hq2 := h2pow q hq (dvd_trans hqk ⟨2, by omega⟩)
            subst hq2
            have h4 : 2 * 2 ∣ d := by
              rcases hqk with ⟨t, rfl⟩
              exact ⟨t, by omega⟩
            exact absurd (hdsf 2 h4) (by decide)
          omega
        · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
          have hq2 := h2pow q hq hqd
          subst hq2
          rcases hodd with ⟨k, hk⟩
          rcases hqd with ⟨t, ht⟩
          omega
      obtain ⟨q, hq_pr, hq2, hqd⟩ := hodd_exists
      have : Fact q.Prime := ⟨hq_pr⟩
      rcases hqd with ⟨d', hd'eq⟩
      have hqndvd : ¬ q ∣ d' := by
        intro h
        rcases h with ⟨t, rfl⟩
        have : q * q ∣ d := ⟨t, by rw [hd'eq]; ring⟩
        exact hq_pr.not_isUnit (hdsf q this)
      have hqcop_d' : Nat.Coprime q d' := (hq_pr.coprime_iff_not_dvd).mpr hqndvd
      have hqcop_8 : Nat.Coprime q 8 := by
        have h2nd : ¬ q ∣ 2 := fun h => hq2 (Nat.Prime.eq_two_or_odd hq_pr |>.resolve_right (by
          have := Nat.le_of_dvd (by omega) h
          have := hq_pr.two_le
          omega))
        have hqcop2 : Nat.Coprime q 2 := hq_pr.coprime_iff_not_dvd.mpr h2nd
        simpa [show (8 : ℕ) = 2 ^ 3 by decide] using hqcop2.pow_right 3
      have hcop_8d'_q : Nat.Coprime (8 * d') q := (hqcop_8.symm.mul_left hqcop_d'.symm)
      have hringq : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n q]; exact hq2
      obtain ⟨u_z, hu_z⟩ := FiniteField.exists_nonsquare hringq
      let u : ℕ := u_z.val
      have hu_cast : ((u : ℕ) : ZMod q) = u_z := ZMod.natCast_zmod_val u_z
      have hu_leg : legendreSym q (u : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff']
        rw [hu_cast]
        exact hu_z
      have hu_cop : Nat.Coprime u q := by
        refine (hq_pr.coprime_iff_not_dvd.mpr ?_).symm
        intro hdvd
        have h0 : legendreSym q (u : ℤ) = 0 := by
          rw [legendreSym.eq_zero_iff]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u : ℤ) q).mpr (Int.ofNat_dvd.mpr hdvd)
        omega
      let crt := Nat.chineseRemainder hcop_8d'_q 1 u
      let a0 : ℕ := crt.val
      have ha_mod1 : a0 ≡ 1 [MOD 8 * d'] := crt.property.1
      have ha_modq : a0 ≡ u [MOD q] := crt.property.2
      have ha_cop : Nat.Coprime a0 (8 * d' * q) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · rw [Nat.Coprime, ha_mod1.gcd_eq]; exact Nat.coprime_one_left _
        · rw [Nat.Coprime, ha_modq.gcd_eq]; exact hu_cop
      have hd'pos : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with rfl | hp
        · simp at hd'eq; omega
        · exact hp
      have hQne : 8 * d' * q ≠ 0 := by have := hq_pr.pos; positivity
      obtain ⟨p, hp_gt, hp_pr, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq (m ^ 2 * d + 8 * d' * q) hQne ha_cop
      have : Fact p.Prime := ⟨hp_pr⟩
      have hp2 : p ≠ 2 := by omega
      have hpndvd : ¬ p ∣ m ^ 2 * d := by
        intro h
        have := Nat.le_of_dvd (by positivity) h
        omega
      have hpm : ¬ p ∣ m := fun h => hpndvd (dvd_mul_of_dvd_left (dvd_pow h (by omega : 2 ≠ 0)) d)
      have hp_mod8d' : p ≡ 1 [MOD 8 * d'] := (hp_mod.of_dvd (dvd_mul_right (8 * d') q)).trans ha_mod1
      have hp_modq : p ≡ u [MOD q] := (hp_mod.of_dvd (dvd_mul_left q (8 * d'))).trans ha_modq
      have hp_mod8 : p % 8 = 1 := hp_mod8d'.of_dvd (dvd_mul_right 8 d')
      have hp_mod4 : p % 4 = 1 := by omega
      have hp_mod2 : p % 2 = 1 := by omega
      have hleg_neg1 : legendreSym p (-1 : ℤ) = 1 := by
        rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp_mod4]
      have hleg_2 : legendreSym p (2 : ℤ) = 1 := by
        rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hp_mod8, hp_mod2]
      have hleg_q : legendreSym p (q : ℤ) = -1 := by
        rw [← legendreSym.quadratic_reciprocity_one_mod_four hp_mod4 hq2]
        have hcong : (p : ZMod q) = (u : ZMod q) := (ZMod.natCast_eq_natCast_iff p u q).mpr hp_modq
        have hcast : legendreSym q (p : ℤ) = legendreSym q (u : ℤ) := by
          simp only [legendreSym, Int.cast_natCast, hcong]
        rw [hcast, hu_leg]
      have hleg_d' : ∀ k : ℕ, 0 < k → k ∣ d' → legendreSym p (k : ℤ) = 1 := by
        intro k hk
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hkd'
          by_cases hk1 : k = 1
          · subst hk1; simp
          · obtain ⟨r, hr_pr, hrk⟩ := Nat.exists_prime_and_dvd hk1
            rcases hrk with ⟨k', rfl⟩
            have hk'pos : 0 < k' := by
              rcases Nat.eq_zero_or_pos k' with rfl | hp
              · simp at hk
              · exact hp
            have hk'lt : k' < r * k' := lt_mul_of_one_lt_left hk'pos hr_pr.one_lt
            have hk'd' : k' ∣ d' := dvd_trans (dvd_mul_left k' r) hkd'
            have hrd' : r ∣ d' := dvd_trans (dvd_mul_right r k') hkd'
            rw [Nat.cast_mul, legendreSym.mul, ih k' hk'lt hk'pos hk'd', mul_one]
            by_cases hr2 : r = 2
            · subst hr2; exact hleg_2
            · have : Fact r.Prime := ⟨hr_pr⟩
              rw [← legendreSym.quadratic_reciprocity_one_mod_four hp_mod4 hr2]
              have hpr : p ≡ 1 [MOD r] := hp_mod8d'.of_dvd (dvd_trans hrd' (dvd_mul_left d' 8))
              have hcong : (p : ZMod r) = (1 : ZMod r) := by
                simpa using (ZMod.natCast_eq_natCast_iff p 1 r).mpr hpr
              have hcast : legendreSym r (p : ℤ) = legendreSym r (1 : ℤ) := by
                simp only [legendreSym, Int.cast_natCast, hcong, Int.cast_one]
              rw [hcast, legendreSym.at_one]
      refine ⟨p, hp_pr, hp2, hpndvd, ?_⟩
      rw [hleg_sq p hpm, hd'eq]
      have hcast : (-((q * d' : ℕ) : ℤ)) = (-1 : ℤ) * (q : ℤ) * (d' : ℤ) := by push_cast; ring
      rw [hcast, legendreSym.mul, legendreSym.mul, hleg_neg1, hleg_q, hleg_d' d' hd'pos dvd_rfl]
      ring

private def solSet (b k : ℕ) : Finset (ℕ × ℕ) :=
  let B := 24 * b * k + b + 24
  (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun yz =>
    b * yz.2 ^ 2 + 24 * yz.1 ^ 2 = B ∧ b ∣ (yz.1 ^ 2 - 1) ∧ 24 ∣ (yz.2 ^ 2 - 1)

private lemma card_solSet_mod_two (b k : ℕ) (hb : 0 < b) :
    ((solSet b k).card : ZMod 2) = (fSeries b * fSeries 24).coeff k := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (fSeries b).coeff i * (fSeries 24).coeff j)]
  have hsum : ∑ i ∈ Finset.range (k + 1), (fSeries b).coeff i * (fSeries 24).coeff (k - i) =
      (((Finset.range (k + 1)).filter fun i => IsSquare (b * i + 1) ∧ IsSquare (24 * (k - i) + 1)).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_fSeries, coeff_fSeries]
    by_cases h1 : IsSquare (b * i + 1) <;> by_cases h2 : IsSquare (24 * (k - i) + 1) <;> simp [h1, h2]
  rw [hsum]
  congr 1
  symm
  refine Finset.card_bij (fun i _ => (Nat.sqrt (b * i + 1), Nat.sqrt (24 * (k - i) + 1))) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hi_lt, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have hy2 : Nat.sqrt (b * i + 1) ^ 2 = b * i + 1 := by
      rw [hy, Nat.sqrt_eq, sq]
    have hz2 : Nat.sqrt (24 * (k - i) + 1) ^ 2 = 24 * (k - i) + 1 := by
      rw [hz, Nat.sqrt_eq, sq]
    have hypos : 1 ≤ Nat.sqrt (b * i + 1) := by nlinarith
    have hzpos : 1 ≤ Nat.sqrt (24 * (k - i) + 1) := by nlinarith
    have heq : b * Nat.sqrt (24 * (k - i) + 1) ^ 2 + 24 * Nat.sqrt (b * i + 1) ^ 2 = 24 * b * k + b + 24 := by
      have hik : i ≤ k := by omega
      zify [hik] at hy2 hz2 ⊢
      linear_combination (b : ℤ) * hz2 + 24 * hy2
    have hyle : Nat.sqrt (b * i + 1) ≤ 24 * b * k + b + 24 := by nlinarith
    have hzle : Nat.sqrt (24 * (k - i) + 1) ≤ 24 * b * k + b + 24 := by nlinarith
    simp only [solSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨hypos, hyle⟩, ⟨hzpos, hzle⟩⟩, heq, ⟨i, by omega⟩, ⟨k - i, by omega⟩⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter] at hi₁ hi₂
    rcases hi₁.2.1 with ⟨y₁, hy₁⟩
    rcases hi₂.2.1 with ⟨y₂, hy₂⟩
    have h1 : Nat.sqrt (b * i₁ + 1) = Nat.sqrt (b * i₂ + 1) := congrArg Prod.fst heq
    have hsq1 : Nat.sqrt (b * i₁ + 1) ^ 2 = b * i₁ + 1 := by rw [hy₁, Nat.sqrt_eq, sq]
    have hsq2 : Nat.sqrt (b * i₂ + 1) ^ 2 = b * i₂ + 1 := by rw [hy₂, Nat.sqrt_eq, sq]
    rw [h1] at hsq1
    have : b * i₁ = b * i₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hb this
  · intro yz hyz
    simp only [solSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hyz
    rcases hyz with ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, heq, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have hy2 : yz.1 ^ 2 = b * i + 1 := by
      have : 1 ≤ yz.1 ^ 2 := by nlinarith
      omega
    have hz2 : yz.2 ^ 2 = 24 * j + 1 := by
      have : 1 ≤ yz.2 ^ 2 := by nlinarith
      omega
    have hij : i + j = k := by
      have hmul : 24 * b * (i + j) = 24 * b * k := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    refine ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨yz.1, by rw [← sq, hy2]⟩, ⟨yz.2, by rw [← sq, hz2]; congr 2; omega⟩⟩
    · ext
      · dsimp; rw [← hy2, sq, Nat.sqrt_eq]
      · dsimp; have : k - i = j := by omega
        rw [this, ← hz2, sq, Nat.sqrt_eq]

private lemma dvd_both_of_legendre_neg_one {p b y z : ℕ} [Fact p.Prime]
    (hpndvd : ¬ p ∣ 24 * b) (hleg : legendreSym p (-(24 * b : ℤ)) = -1)
    (hdvd : p ∣ b * z ^ 2 + 24 * y ^ 2) : p ∣ y ∧ p ∣ z := by
  have hp : p.Prime := Fact.out
  have hpb : ¬ p ∣ b := fun h => hpndvd (dvd_mul_of_dvd_right h 24)
  have hmod : ((b : ZMod p) * (z : ZMod p) ^ 2 + 24 * (y : ZMod p) ^ 2) = 0 := by
    have h0 : ((b * z ^ 2 + 24 * y ^ 2 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h0
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hyne
    have hmul : ((b : ZMod p) * (z : ZMod p)) ^ 2 = ((-(24 * b : ℤ) : ZMod p)) * (y : ZMod p) ^ 2 := by
      have := congrArg (fun x => (b : ZMod p) * x) hmod
      simp only [mul_zero] at this
      push_cast
      linear_combination this
    have hsq : IsSquare ((-(24 * b : ℤ) : ZMod p)) := by
      refine ⟨(b : ZMod p) * (z : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
      field_simp [hyne]
      linear_combination -hmul
    exact (legendreSym.eq_neg_one_iff p).mp hleg (by simpa using hsq)
  have hpy : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp hy0
  have hpz : p ∣ z := by
    have hbz2 : p ∣ b * z ^ 2 := by
      have h24y : p ∣ 24 * y ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpy (by omega)) 24
      exact (Nat.dvd_add_left h24y).mp hdvd
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hbz2).resolve_left hpb)
  exact ⟨hpy, hpz⟩

private lemma pow_dvd_both_of_legendre {p b y z : ℕ} [Fact p.Prime]
    (hpndvd : ¬ p ∣ 24 * b) (hleg : legendreSym p (-(24 * b : ℤ)) = -1) :
    ∀ t : ℕ, p ^ (2 * t) ∣ b * z ^ 2 + 24 * y ^ 2 → p ^ t ∣ y ∧ p ^ t ∣ z := by
  intro t
  induction t generalizing y z with
  | zero => intro _; exact ⟨one_dvd _, one_dvd _⟩
  | succ t ih =>
    intro hdvd
    have h1 : p ∣ b * z ^ 2 + 24 * y ^ 2 := dvd_trans (dvd_pow_self p (by omega)) hdvd
    obtain ⟨⟨y', rfl⟩, ⟨z', rfl⟩⟩ := dvd_both_of_legendre_neg_one hpndvd hleg h1
    have h2 : p ^ (2 * t) ∣ b * z' ^ 2 + 24 * y' ^ 2 := by
      have hrewrite : b * (p * z') ^ 2 + 24 * (p * y') ^ 2 = p ^ 2 * (b * z' ^ 2 + 24 * y' ^ 2) := by ring
      have hpow : p ^ (2 * (t + 1)) = p ^ 2 * p ^ (2 * t) := by ring
      rw [hrewrite, hpow] at hdvd
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)).mp hdvd
    obtain ⟨hy', hz'⟩ := ih h2
    exact ⟨by rw [pow_succ']; exact mul_dvd_mul_left p hy', by rw [pow_succ']; exact mul_dvd_mul_left p hz'⟩

private lemma dvd_sq_sub_one_iff_of_dvd {d c x : ℕ} (hc1 : 1 ≤ c) (hx1 : 1 ≤ x) (hdc : d ∣ c - 1) :
    d ∣ (c * x) ^ 2 - 1 ↔ d ∣ x ^ 2 - 1 := by
  have hdiff : (c * x) ^ 2 - 1 = (c - 1) * (c + 1) * x ^ 2 + (x ^ 2 - 1) := by
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hcx1 : 1 ≤ c * x := Nat.mul_pos hc1 hx1
    have hcx2 : 1 ≤ (c * x) ^ 2 := by nlinarith
    zify [hcx2, hc1, hx2]
    ring
  rw [hdiff]
  have hd1 : d ∣ (c - 1) * (c + 1) * x ^ 2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdc _) _
  exact ⟨(Nat.dvd_add_right hd1).mp, dvd_add hd1⟩

private lemma card_solSet_scale {b p t Q : ℕ} (hb : 0 < b) (hp_pr : p.Prime)
    [Fact p.Prime] (hpndvd : ¬ p ∣ 24 * b) (hleg : legendreSym p (-(24 * b : ℤ)) = -1)
    (hpt1 : 1 ≤ p ^ t) (hpt_b : b ∣ p ^ t - 1) (hpt_24 : 24 ∣ p ^ t - 1)
    (hp2t_ge : 1 ≤ p ^ (2 * t)) (hQ : p ^ (2 * t) - 1 = 24 * b * Q) (k : ℕ) :
    (solSet b k).card = (solSet b (p ^ (2 * t) * k + Q * (b + 24))).card := by
  let k₂ := p ^ (2 * t) * k + Q * (b + 24)
  have hB : 24 * b * k₂ + b + 24 = p ^ (2 * t) * (24 * b * k + b + 24) := by
    dsimp [k₂]
    zify [hp2t_ge] at hQ ⊢
    linear_combination -(b + 24 : ℤ) * hQ
  refine Finset.card_bij (fun yz _ => (p ^ t * yz.1, p ^ t * yz.2)) ?_ ?_ ?_
  · intro yz hyz
    simp only [solSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hyz ⊢
    rcases hyz with ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, heq, hbdvd, h24dvd⟩
    have heq2 : b * (p ^ t * yz.2) ^ 2 + 24 * (p ^ t * yz.1) ^ 2 = 24 * b * k₂ + b + 24 := by
      rw [hB, ← heq]; ring
    have hbdvd2 : b ∣ (p ^ t * yz.1) ^ 2 - 1 := (dvd_sq_sub_one_iff_of_dvd hpt1 hy1 hpt_b).mpr hbdvd
    have h24dvd2 : 24 ∣ (p ^ t * yz.2) ^ 2 - 1 := (dvd_sq_sub_one_iff_of_dvd hpt1 hz1 hpt_24).mpr h24dvd
    have hle_y : p ^ t * yz.1 ≤ 24 * b * k₂ + b + 24 := by
      have h1 : p ^ t * yz.1 ≤ (p ^ t * yz.1) ^ 2 := Nat.le_self_pow (by omega) _
      have h2 : (p ^ t * yz.1) ^ 2 ≤ 24 * (p ^ t * yz.1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hle_z : p ^ t * yz.2 ≤ 24 * b * k₂ + b + 24 := by
      have h1 : p ^ t * yz.2 ≤ (p ^ t * yz.2) ^ 2 := Nat.le_self_pow (by omega) _
      have h2 : (p ^ t * yz.2) ^ 2 ≤ b * (p ^ t * yz.2) ^ 2 := Nat.le_mul_of_pos_left _ hb
      omega
    refine ⟨⟨⟨Nat.mul_pos (by omega) hy1, hle_y⟩, ⟨Nat.mul_pos (by omega) hz1, hle_z⟩⟩, heq2, hbdvd2, h24dvd2⟩
  · intro yz₁ _ yz₂ _ heq
    have hptpos : 0 < p ^ t := pow_pos hp_pr.pos t
    ext
    · exact Nat.eq_of_mul_eq_mul_left hptpos (congrArg Prod.fst heq)
    · exact Nat.eq_of_mul_eq_mul_left hptpos (congrArg Prod.snd heq)
  · intro yz hyz
    simp only [solSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hyz
    rcases hyz with ⟨⟨⟨hy1, _⟩, ⟨hz1, _⟩⟩, heq2, hbdvd2, h24dvd2⟩
    have hdvd_p2t : p ^ (2 * t) ∣ b * yz.2 ^ 2 + 24 * yz.1 ^ 2 := by
      rw [heq2, hB]; exact dvd_mul_right _ _
    obtain ⟨⟨y, hy_eq⟩, ⟨z, hz_eq⟩⟩ := pow_dvd_both_of_legendre hpndvd hleg t hdvd_p2t
    have heq1 : b * z ^ 2 + 24 * y ^ 2 = 24 * b * k + b + 24 := by
      rw [hy_eq, hz_eq, hB] at heq2
      have hmul : p ^ (2 * t) * (b * z ^ 2 + 24 * y ^ 2) = p ^ (2 * t) * (24 * b * k + b + 24) := by
        have : b * (p ^ t * z) ^ 2 + 24 * (p ^ t * y) ^ 2 = p ^ (2 * t) * (b * z ^ 2 + 24 * y ^ 2) := by ring
        rw [← this]; exact heq2
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_pr.pos _) hmul
    have hypos : 1 ≤ y := by
      rcases Nat.eq_zero_or_pos y with rfl | hp
      · simp at hy_eq; omega
      · exact hp
    have hzpos : 1 ≤ z := by
      rcases Nat.eq_zero_or_pos z with rfl | hp
      · simp at hz_eq; omega
      · exact hp
    have hbdvd1 : b ∣ y ^ 2 - 1 := (dvd_sq_sub_one_iff_of_dvd hpt1 hypos hpt_b).mp (hy_eq ▸ hbdvd2)
    have h24dvd1 : 24 ∣ z ^ 2 - 1 := (dvd_sq_sub_one_iff_of_dvd hpt1 hzpos hpt_24).mp (hz_eq ▸ h24dvd2)
    have hle_y : y ≤ 24 * b * k + b + 24 := by
      have h1 : y ≤ y ^ 2 := Nat.le_self_pow (by omega) _
      have h2 : y ^ 2 ≤ 24 * y ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hle_z : z ≤ 24 * b * k + b + 24 := by
      have h1 : z ≤ z ^ 2 := Nat.le_self_pow (by omega) _
      have h2 : z ^ 2 ≤ b * z ^ 2 := Nat.le_mul_of_pos_left _ hb
      omega
    refine ⟨(y, z), ?_, by ext <;> simp [hy_eq, hz_eq]⟩
    simp only [solSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hypos, hle_y⟩, ⟨hzpos, hle_z⟩⟩, heq1, hbdvd1, h24dvd1⟩

private lemma forward_harmonic_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hser : fSeries a = fSeries b * fSeries 24) : a * (b + 24) = 24 * b := by
  obtain ⟨p, hp_pr, hp2, hpndvd, hleg⟩ := exists_prime_legendre_neg_one (24 * b) (by positivity)
  have : Fact p.Prime := ⟨hp_pr⟩
  let t : ℕ := Nat.totient (24 * b)
  have htpos : 0 < t := Nat.totient_pos.mpr (by positivity)
  have hcop : Nat.Coprime p (24 * b) := hp_pr.coprime_iff_not_dvd.mpr hpndvd
  have hpt_mod : p ^ t ≡ 1 [MOD 24 * b] := Nat.ModEq.pow_totient hcop
  have hpt1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp_pr.pos
  have hpt_dvd : 24 * b ∣ p ^ t - 1 := (Nat.modEq_iff_dvd' hpt1).mp hpt_mod.symm
  have hp2t_ge : 1 ≤ p ^ (2 * t) := Nat.one_le_pow (2 * t) p hp_pr.pos
  have hp2t_dvd : 24 * b ∣ p ^ (2 * t) - 1 := by
    have hfac : p ^ (2 * t) - 1 = (p ^ t - 1) * (p ^ t + 1) := by
      zify [hp2t_ge, hpt1]; ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hpt_dvd _
  obtain ⟨Q, hQ⟩ := hp2t_dvd
  have hpt_b : b ∣ p ^ t - 1 := dvd_trans (dvd_mul_left b 24) hpt_dvd
  have hpt_24 : 24 ∣ p ^ t - 1 := dvd_trans (dvd_mul_right 24 b) hpt_dvd
  have hcard_eq : ∀ k : ℕ, (solSet b k).card = (solSet b (p ^ (2 * t) * k + Q * (b + 24))).card :=
    fun k => card_solSet_scale hb hp_pr hpndvd hleg hpt1 hpt_b hpt_24 hp2t_ge hQ k
  have hsq_imp : ∀ k : ℕ, IsSquare (a * k + 1) → IsSquare (a * (p ^ (2 * t) * k + Q * (b + 24)) + 1) := by
    intro k hk
    have hc1 := congrArg (PowerSeries.coeff k) hser
    have hc2 := congrArg (PowerSeries.coeff (p ^ (2 * t) * k + Q * (b + 24))) hser
    rw [coeff_fSeries, ← card_solSet_mod_two b k hb] at hc1
    rw [coeff_fSeries, ← card_solSet_mod_two b _ hb, ← hcard_eq k, ← hc1] at hc2
    rw [if_pos hk] at hc2
    by_contra hno
    rw [if_neg hno] at hc2
    exact absurd hc2 (by decide)
  -- Take k = a * m^2 + 2 * m for large m so that a * k + 1 = (a * m + 1)^2
  let C : ℤ := ((p ^ (2 * t) : ℤ) - 1) * ((a : ℤ) * ((b : ℤ) + 24) - 24 * (b : ℤ))
  let m : ℕ := C.natAbs + 2
  let k : ℕ := a * m ^ 2 + 2 * m
  have hk_sq : IsSquare (a * k + 1) := ⟨a * m + 1, by dsimp [k]; ring⟩
  obtain ⟨w, hw⟩ := hsq_imp k hk_sq
  have hdiff_int : 24 * (b : ℤ) * ((w : ℤ) ^ 2 - ((p ^ t * (a * m + 1) : ℕ) : ℤ) ^ 2) = C := by
    have hQint : (p ^ (2 * t) : ℤ) - 1 = 24 * (b : ℤ) * (Q : ℤ) := by
      zify [hp2t_ge] at hQ; exact hQ
    have hwint : (w : ℤ) ^ 2 = (a : ℤ) * ((p ^ (2 * t) : ℤ) * (k : ℤ) + (Q : ℤ) * ((b : ℤ) + 24)) + 1 := by
      have : w ^ 2 = a * (p ^ (2 * t) * k + Q * (b + 24)) + 1 := by rw [sq]; exact hw.symm
      exact_mod_cast this
    have hkint : (a : ℤ) * (k : ℤ) + 1 = ((a : ℤ) * (m : ℤ) + 1) ^ 2 := by
      dsimp [k]; ring
    dsimp [C]
    rw [hwint, hQint]
    linear_combination (24 * (b : ℤ) * (p ^ (2 * t) : ℤ)) * hkint - (24 * (b : ℤ)) * hQint
  have hweq : w = p ^ t * (a * m + 1) := by
    by_contra hne
    have hbound : 2 * ((p ^ t * (a * m + 1) : ℕ) : ℤ) - 1 ≤
        |(w : ℤ) ^ 2 - ((p ^ t * (a * m + 1) : ℕ) : ℤ) ^ 2| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (w : ℤ) + 1 ≤ ((p ^ t * (a * m + 1) : ℕ) : ℤ) := by omega
        rw [abs_of_neg (by nlinarith)]
        nlinarith
      · have hle : ((p ^ t * (a * m + 1) : ℕ) : ℤ) + 1 ≤ (w : ℤ) := by omega
        rw [abs_of_pos (by nlinarith)]
        nlinarith
    have hCabs : |C| = 24 * (b : ℤ) * |(w : ℤ) ^ 2 - ((p ^ t * (a * m + 1) : ℕ) : ℤ) ^ 2| := by
      rw [← hdiff_int, abs_mul, abs_of_nonneg (by positivity)]
    have hsmall : |C| < 24 * (b : ℤ) * (2 * ((p ^ t * (a * m + 1) : ℕ) : ℤ) - 1) := by
      have h1 : |C| = (C.natAbs : ℤ) := Int.abs_eq_natAbs C
      have hpt2 : 2 ≤ p ^ t := le_trans hp_pr.two_le (Nat.le_self_pow htpos.ne' p)
      have hm_eq : (m : ℤ) = (C.natAbs : ℤ) + 2 := by dsimp only [m]; norm_cast
      have hbm : (1 : ℤ) ≤ (b : ℤ) := by omega
      have ham : (1 : ℤ) ≤ (a : ℤ) := by omega
      have hpt2z : (2 : ℤ) ≤ (p ^ t : ℤ) := by exact_mod_cast hpt2
      rw [h1]
      have hcast_prod : ((p ^ t * (a * m + 1) : ℕ) : ℤ) = (p ^ t : ℤ) * ((a : ℤ) * (m : ℤ) + 1) := by push_cast; ring
      rw [hcast_prod]
      have ham1 : (m : ℤ) + 1 ≤ (a : ℤ) * (m : ℤ) + 1 := by
        have : (m : ℤ) ≤ (a : ℤ) * (m : ℤ) := le_mul_of_one_le_left (by positivity) ham
        linarith
      have hprod : 2 * ((m : ℤ) + 1) ≤ (p ^ t : ℤ) * ((a : ℤ) * (m : ℤ) + 1) :=
        mul_le_mul hpt2z ham1 (by positivity) (by positivity)
      have hstep : (C.natAbs : ℤ) < 2 * ((p ^ t : ℤ) * ((a : ℤ) * (m : ℤ) + 1)) - 1 := by linarith
      have h24b : (1 : ℤ) ≤ 24 * (b : ℤ) := by omega
      calc (C.natAbs : ℤ) < 2 * ((p ^ t : ℤ) * ((a : ℤ) * (m : ℤ) + 1)) - 1 := hstep
        _ = 1 * (2 * ((p ^ t : ℤ) * ((a : ℤ) * (m : ℤ) + 1)) - 1) := (one_mul _).symm
        _ ≤ 24 * (b : ℤ) * (2 * ((p ^ t : ℤ) * ((a : ℤ) * (m : ℤ) + 1)) - 1) :=
            mul_le_mul_of_nonneg_right h24b (by linarith)
    nlinarith
  rw [hweq, sub_self, mul_zero] at hdiff_int
  have hp2t_gt1 : (1 : ℤ) < (p ^ (2 * t) : ℤ) := by
    have : 2 ≤ p ^ (2 * t) := le_trans hp_pr.two_le (Nat.le_self_pow (by omega) p)
    exact_mod_cast (show 1 < p ^ (2 * t) by omega)
  have hC0 : (a : ℤ) * ((b : ℤ) + 24) - 24 * (b : ℤ) = 0 := by
    dsimp [C] at hdiff_int
    rcases mul_eq_zero.mp hdiff_int.symm with h1 | h2
    · omega
    · exact h2
  have : (a : ℤ) * ((b : ℤ) + 24) = 24 * (b : ℤ) := by omega
  exact_mod_cast this

private lemma not_parityIdentity_of_n1_fail {a b : ℕ}
    (ha : ¬ IsSquare (a + 1)) (hb : ¬ IsSquare (b + 1)) : ¬ ParityIdentity a b := by
  intro h
  have h1 := (h 1).mp
  have hsum : squareSum a 1 = 1 := by
    rw [squareSum, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : IsSquare (a * 0 + 1) := ⟨1, by ring⟩
    have ha1 : ¬ IsSquare (a * 1 + 1) := by simpa using ha
    rw [if_pos h0, if_neg ha1, add_zero]
    simp [partitionCount]
  rw [hsum] at h1
  exact hb (by simpa using h1 rfl)

/-! ### Part 3: Backward direction via mod-2 Jacobi Triple Product and Quintuple Product -/

private noncomputable def prodOfPred (P : ℕ → Prop) [DecidablePred P] : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun d =>
    (∏ m ∈ (Finset.Icc 1 d).filter P, (1 + (X : PowerSeries (ZMod 2)) ^ m)).coeff d

private lemma coeff_mul_one_add_X_pow_of_lt (f : PowerSeries (ZMod 2)) {m d : ℕ} (hdm : d < m) :
    (f * (1 + (X : PowerSeries (ZMod 2)) ^ m)).coeff d = f.coeff d := by
  rw [mul_add, mul_one, map_add, mul_comm f, PowerSeries.coeff_X_pow_mul']
  rw [if_neg (by omega), add_zero]

private lemma coeff_prod_filter_stable (P : ℕ → Prop) [DecidablePred P] {d N : ℕ} (hN : d ≤ N) :
    (∏ m ∈ (Finset.Icc 1 N).filter P, (1 + (X : PowerSeries (ZMod 2)) ^ m)).coeff d =
      (prodOfPred P).coeff d := by
  rw [prodOfPred, PowerSeries.coeff_mk]
  have hsplit : (Finset.Icc 1 N).filter P =
      (Finset.Icc 1 d).filter P ∪ (Finset.Ioc d N).filter P := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hmd : m ≤ d
      · exact Or.inl ⟨⟨h1, hmd⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, le_trans h2 hN⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 d).filter P) ((Finset.Ioc d N).filter P) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  generalize hs : (Finset.Ioc d N).filter P = S
  have hgt : ∀ m ∈ S, d < m := by
    intro m hm
    rw [← hs] at hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
    exact hm.1.1
  clear hs hsplit hdisj hN
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm (1 + (X : PowerSeries (ZMod 2)) ^ a), ← mul_assoc]
    have hda : d < a := hgt a (Finset.mem_insert_self a s)
    rw [coeff_mul_one_add_X_pow_of_lt _ hda]
    exact ih fun m hm => hgt m (Finset.mem_insert_of_mem hm)

private lemma prodOfPred_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ m, 1 ≤ m → (P m ↔ Q m)) : prodOfPred P = prodOfPred Q := by
  ext d
  simp only [prodOfPred, PowerSeries.coeff_mk]
  congr 2
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨⟨h1, h2⟩, (h m h1).mp hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨⟨h1, h2⟩, (h m h1).mpr hp⟩

private lemma prodOfPred_const_coeff (P : ℕ → Prop) [DecidablePred P] :
    (prodOfPred P).coeff 0 = 1 := by
  simp [prodOfPred]

private lemma prodOfPred_disj_union (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ m, 1 ≤ m → ¬ (P m ∧ Q m)) :
    prodOfPred (fun m => P m ∨ Q m) = prodOfPred P * prodOfPred Q := by
  ext d
  have hmul : ((∏ m ∈ (Finset.Icc 1 d).filter P, (1 + (X : PowerSeries (ZMod 2)) ^ m)) *
      (∏ m ∈ (Finset.Icc 1 d).filter Q, (1 + (X : PowerSeries (ZMod 2)) ^ m))).coeff d =
      (prodOfPred P * prodOfPred Q).coeff d := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          (∏ m ∈ (Finset.Icc 1 d).filter P, (1 + (X : PowerSeries (ZMod 2)) ^ m)).coeff i *
          (∏ m ∈ (Finset.Icc 1 d).filter Q, (1 + (X : PowerSeries (ZMod 2)) ^ m)).coeff j),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          (prodOfPred P).coeff i * (prodOfPred Q).coeff j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_prod_filter_stable P (by omega : i ≤ d),
        coeff_prod_filter_stable Q (by omega : d - i ≤ d)]
  rw [← hmul]
  have hd : Disjoint ((Finset.Icc 1 d).filter P) ((Finset.Icc 1 d).filter Q) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
    exact hdisj m hm1.1.1 ⟨hm1.2, hm2.2⟩
  rw [← Finset.prod_union hd]
  have hunion : (Finset.Icc 1 d).filter P ∪ (Finset.Icc 1 d).filter Q =
      (Finset.Icc 1 d).filter (fun m => P m ∨ Q m) := by
    ext m; simp [and_or_left]
  rw [hunion, prodOfPred, PowerSeries.coeff_mk]

private lemma two_eq_zero_ps : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have h1 : (2 : PowerSeries (ZMod 2)) = PowerSeries.C (2 : ZMod 2) := by
    simp [map_ofNat]
  rw [h1, h, map_zero]

private lemma one_add_X_pow_sq (m : ℕ) :
    (1 + (X : PowerSeries (ZMod 2)) ^ m) * (1 + (X : PowerSeries (ZMod 2)) ^ m) =
      1 + (X : PowerSeries (ZMod 2)) ^ (2 * m) := by
  calc (1 + (X : PowerSeries (ZMod 2)) ^ m) * (1 + (X : PowerSeries (ZMod 2)) ^ m)
      = 1 + 2 * (X : PowerSeries (ZMod 2)) ^ m + ((X : PowerSeries (ZMod 2)) ^ m) ^ 2 := by ring
    _ = 1 + (X : PowerSeries (ZMod 2)) ^ (2 * m) := by
        rw [two_eq_zero_ps, zero_mul, add_zero, ← pow_mul, mul_comm m 2]

private lemma prodOfPred_sq (P : ℕ → Prop) [DecidablePred P] :
    prodOfPred P * prodOfPred P = prodOfPred (fun m => 2 ∣ m ∧ P (m / 2)) := by
  ext d
  have hmul : ((∏ m ∈ (Finset.Icc 1 d).filter P, (1 + (X : PowerSeries (ZMod 2)) ^ m)) *
      (∏ m ∈ (Finset.Icc 1 d).filter P, (1 + (X : PowerSeries (ZMod 2)) ^ m))).coeff d =
      (prodOfPred P * prodOfPred P).coeff d := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          (∏ m ∈ (Finset.Icc 1 d).filter P, (1 + (X : PowerSeries (ZMod 2)) ^ m)).coeff i *
          (∏ m ∈ (Finset.Icc 1 d).filter P, (1 + (X : PowerSeries (ZMod 2)) ^ m)).coeff j),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          (prodOfPred P).coeff i * (prodOfPred P).coeff j)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_prod_filter_stable P (by omega : i ≤ d),
        coeff_prod_filter_stable P (by omega : d - i ≤ d)]
  rw [← hmul, ← Finset.prod_mul_distrib]
  have hsq : ∏ m ∈ (Finset.Icc 1 d).filter P,
      ((1 + (X : PowerSeries (ZMod 2)) ^ m) * (1 + (X : PowerSeries (ZMod 2)) ^ m)) =
      ∏ k ∈ (Finset.Icc 1 (2 * d)).filter (fun k => 2 ∣ k ∧ P (k / 2)),
        (1 + (X : PowerSeries (ZMod 2)) ^ k) := by
    refine Finset.prod_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨⟨by omega, by omega⟩, ⟨m, rfl⟩, ?_⟩
      simpa using hm.2
    · intro m₁ _ m₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2.1 with ⟨m, rfl⟩
      refine ⟨m, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by simpa using hk.2.2⟩
    · intro m _; exact one_add_X_pow_sq m
  rw [hsq]
  exact coeff_prod_filter_stable (fun k => 2 ∣ k ∧ P (k / 2)) (by omega : d ≤ 2 * d)

private lemma prodOfPred_mul (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    prodOfPred P * prodOfPred Q =
      prodOfPred (fun m => (P m ∧ ¬ Q m) ∨ (¬ P m ∧ Q m)) *
      prodOfPred (fun m => 2 ∣ m ∧ P (m / 2) ∧ Q (m / 2)) := by
  have hP : prodOfPred P = prodOfPred (fun m => P m ∧ ¬ Q m) * prodOfPred (fun m => P m ∧ Q m) := by
    rw [← prodOfPred_disj_union]
    · exact prodOfPred_congr fun m _ => by tauto
    · intro m _; tauto
  have hQ : prodOfPred Q = prodOfPred (fun m => ¬ P m ∧ Q m) * prodOfPred (fun m => P m ∧ Q m) := by
    rw [← prodOfPred_disj_union]
    · exact prodOfPred_congr fun m _ => by tauto
    · intro m _; tauto
  have hXOR : prodOfPred (fun m => P m ∧ ¬ Q m) * prodOfPred (fun m => ¬ P m ∧ Q m) =
      prodOfPred (fun m => (P m ∧ ¬ Q m) ∨ (¬ P m ∧ Q m)) := by
    rw [← prodOfPred_disj_union]
    intro m _; tauto
  calc prodOfPred P * prodOfPred Q
      = (prodOfPred (fun m => P m ∧ ¬ Q m) * prodOfPred (fun m => ¬ P m ∧ Q m)) *
        (prodOfPred (fun m => P m ∧ Q m) * prodOfPred (fun m => P m ∧ Q m)) := by
          rw [hP, hQ]; ring
    _ = prodOfPred (fun m => (P m ∧ ¬ Q m) ∨ (¬ P m ∧ Q m)) *
        prodOfPred (fun m => 2 ∣ m ∧ P (m / 2) ∧ Q (m / 2)) := by
          rw [hXOR, prodOfPred_sq]

private lemma fSeries24_eq_prodOfPred_all :
    fSeries 24 = prodOfPred (fun _ => True) := by
  rw [← pentagonalSeries_eq_fSeries24]
  ext d
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) d
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let N := max d (s₀.sup id + 1)
  have hsub : s₀ ≤ Finset.range N := by
    intro x hx
    rw [Finset.mem_range]
    have hle : x ≤ s₀.sup id := Finset.le_sup (f := id) hx
    omega
  have h1 := hs₀ (Finset.range N) hsub
  rw [← h1]
  have hprod : ∏ n ∈ Finset.range N, (1 - (X : PowerSeries (ZMod 2)) ^ (n + 1)) =
      ∏ m ∈ (Finset.Icc 1 N).filter (fun _ => True), (1 + (X : PowerSeries (ZMod 2)) ^ m) := by
    rw [Finset.filter_true]
    refine Finset.prod_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; exact ⟨m - 1, by omega, by omega⟩
    · intro n _
      ext k
      simp only [map_sub, map_add]
      have hneg : ∀ x : ZMod 2, -x = x := by decide
      rw [sub_eq_add_neg, hneg]
  rw [hprod]
  exact coeff_prod_filter_stable (fun _ => True) (le_max_left d _)

private lemma prodOfPred_all_dvd (M : ℕ) (hM : 0 < M) :
    prodOfPred (fun m => M ∣ m) = PowerSeries.mk fun d => if M ∣ d then (fSeries 24).coeff (d / M) else 0 := by
  have hsubst : ∀ (N d : ℕ),
      (∏ k ∈ Finset.Icc 1 N, (1 + (X : PowerSeries (ZMod 2)) ^ (M * k))).coeff d =
        if M ∣ d then (∏ k ∈ Finset.Icc 1 N, (1 + (X : PowerSeries (ZMod 2)) ^ k)).coeff (d / M) else 0 := by
    intro N
    induction N with
    | zero =>
      intro d
      simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty, PowerSeries.coeff_one]
      by_cases hd : d = 0
      · subst hd; simp
      · by_cases hMd : M ∣ d
        · rcases hMd with ⟨q, rfl⟩
          have hq : q ≠ 0 := by rintro rfl; simp at hd
          simp [hq, hd, Nat.mul_div_right q hM]
        · simp [hMd, hd]
    | succ N ih =>
      intro d
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot]
      rw [add_mul, one_mul, map_add, add_mul, one_mul, map_add]
      rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      rw [ih d]
      by_cases hMd : M ∣ d
      · rcases hMd with ⟨q, rfl⟩
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right q hM]
        by_cases hle : N + 1 ≤ q
        · have hleM : M * (N + 1) ≤ M * q := Nat.mul_le_mul_left M hle
          rw [if_pos hleM, if_pos hle, ih (M * q - M * (N + 1))]
          have hsub : M * q - M * (N + 1) = M * (q - (N + 1)) := (Nat.mul_sub_left_distrib M q (N + 1)).symm
          rw [hsub, if_pos ⟨q - (N + 1), rfl⟩, Nat.mul_div_right _ hM]
        · have hltM : ¬ M * (N + 1) ≤ M * q := fun h => hle (Nat.le_of_mul_le_mul_left h hM)
          rw [if_neg hltM, if_neg hle]
      · simp only [hMd, ↓reduceIte]
        by_cases hleM : M * (N + 1) ≤ d
        · rw [if_pos hleM, ih (d - M * (N + 1))]
          have hndvd : ¬ M ∣ (d - M * (N + 1)) := by
            rintro ⟨q, hq⟩
            apply hMd
            exact ⟨q + (N + 1), by rw [Nat.mul_add]; omega⟩
          rw [if_neg hndvd, add_zero]
        · rw [if_neg hleM, add_zero]
  ext d
  rw [PowerSeries.coeff_mk]
  have h1 : (prodOfPred (fun m => M ∣ m)).coeff d =
      (∏ m ∈ (Finset.Icc 1 (M * d)).filter (fun m => M ∣ m), (1 + (X : PowerSeries (ZMod 2)) ^ m)).coeff d :=
    (coeff_prod_filter_stable (fun m => M ∣ m) (Nat.le_mul_of_pos_left d hM)).symm
  rw [h1]
  have hbij : ∏ m ∈ (Finset.Icc 1 (M * d)).filter (fun m => M ∣ m), (1 + (X : PowerSeries (ZMod 2)) ^ m) =
      ∏ k ∈ Finset.Icc 1 d, (1 + (X : PowerSeries (ZMod 2)) ^ (M * k)) := by
    symm
    refine Finset.prod_bij (fun k _ => M * k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by nlinarith, Nat.mul_le_mul_left M hk.2⟩, ⟨k, rfl⟩⟩
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hM h
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2 with ⟨k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_Icc]
      refine ⟨?_, Nat.le_of_mul_le_mul_left hm.1.2 hM⟩
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp at hm
      · exact hp
    · intro k _; rfl
  rw [hbij, hsubst d d]
  by_cases hMd : M ∣ d
  · rw [if_pos hMd, if_pos hMd, fSeries24_eq_prodOfPred_all]
    have hle : d / M ≤ d := Nat.div_le_self d M
    simpa [Finset.filter_true] using coeff_prod_filter_stable (fun _ => True) hle
  · rw [if_neg hMd, if_neg hMd]

/-! ### Jacobi Triple Product mod 2 via homogeneous q-binomial identity -/

private noncomputable def qBinom (Y : PowerSeries (ZMod 2)) : ℕ → ℕ → PowerSeries (ZMod 2)
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBinom Y n (k + 1) + Y ^ (n - k) * qBinom Y n k

private lemma qBinom_of_gt (Y : PowerSeries (ZMod 2)) :
    ∀ n k : ℕ, n < k → qBinom Y n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [qBinom]
    rw [qBinom_of_gt Y n (k + 1) (by omega), qBinom_of_gt Y n k (by omega)]
    ring

private lemma qBinom_self (Y : PowerSeries (ZMod 2)) : ∀ n : ℕ, qBinom Y n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [qBinom, Nat.sub_self, pow_zero, one_mul]
    rw [qBinom_of_gt Y n (n + 1) (by omega), qBinom_self Y n, zero_add]

private lemma qBinom_rec2 (Y : PowerSeries (ZMod 2)) :
    ∀ n k : ℕ, qBinom Y (n + 1) (k + 1) = Y ^ (k + 1) * qBinom Y n (k + 1) + qBinom Y n k
  | 0, k => by
    rcases k with _ | k
    · simp [qBinom]
    · simp [qBinom]
  | n + 1, k => by
    by_cases hgt : n + 1 < k
    · rw [qBinom_of_gt Y (n + 2) (k + 1) (by omega), qBinom_of_gt Y (n + 1) (k + 1) (by omega),
          qBinom_of_gt Y (n + 1) k hgt]
      ring
    · rcases k with _ | k
      · have hrec := qBinom_rec2 Y n 0
        have hdef1 : qBinom Y (n + 2) 1 = qBinom Y (n + 1) 1 + Y ^ (n + 1) := by
          simp [qBinom]
        have hdef2 : qBinom Y (n + 1) 1 = qBinom Y n 1 + Y ^ n := by
          cases n <;> simp [qBinom]
        have h0a : qBinom Y n 0 = 1 := by cases n <;> rfl
        have h0b : qBinom Y (n + 1) 0 = 1 := rfl
        rw [h0a, pow_one] at hrec
        rw [hdef1, h0b, pow_one]
        calc qBinom Y (n + 1) 1 + Y ^ (n + 1)
            = (Y * qBinom Y n 1 + 1) + Y ^ (n + 1) := by rw [hrec]
          _ = Y * (qBinom Y n 1 + Y ^ n) + 1 := by rw [pow_succ]; ring
          _ = Y * qBinom Y (n + 1) 1 + 1 := by rw [← hdef2]
      · have hle : k ≤ n := by omega
        calc qBinom Y (n + 2) (k + 2)
            = qBinom Y (n + 1) (k + 2) + Y ^ (n - k) * qBinom Y (n + 1) (k + 1) := by
                simp [qBinom]
          _ = (Y ^ (k + 2) * qBinom Y n (k + 2) + qBinom Y n (k + 1)) +
              Y ^ (n - k) * (Y ^ (k + 1) * qBinom Y n (k + 1) + qBinom Y n k) := by
                rw [qBinom_rec2 Y n (k + 1), qBinom_rec2 Y n k]
          _ = Y ^ (k + 2) * (qBinom Y n (k + 2) + Y ^ (n - (k + 1)) * qBinom Y n (k + 1)) +
              (qBinom Y n (k + 1) + Y ^ (n - k) * qBinom Y n k) := by
                have hexp1 : Y ^ (n - k) * Y ^ (k + 1) = Y ^ (n + 1) := by
                  rw [← pow_add]; congr 1; omega
                by_cases hkn : k = n
                · subst hkn
                  rw [qBinom_of_gt Y k (k + 2) (by omega), qBinom_of_gt Y k (k + 1) (by omega)]
                  simp
                · have hexp2 : Y ^ (k + 2) * Y ^ (n - (k + 1)) = Y ^ (n + 1) := by
                    rw [← pow_add]; congr 1; omega
                  calc (Y ^ (k + 2) * qBinom Y n (k + 2) + qBinom Y n (k + 1)) +
                        Y ^ (n - k) * (Y ^ (k + 1) * qBinom Y n (k + 1) + qBinom Y n k)
                      = Y ^ (k + 2) * qBinom Y n (k + 2) + (Y ^ (n - k) * Y ^ (k + 1)) * qBinom Y n (k + 1) +
                        (qBinom Y n (k + 1) + Y ^ (n - k) * qBinom Y n k) := by ring
                    _ = Y ^ (k + 2) * qBinom Y n (k + 2) + (Y ^ (k + 2) * Y ^ (n - (k + 1))) * qBinom Y n (k + 1) +
                        (qBinom Y n (k + 1) + Y ^ (n - k) * qBinom Y n k) := by rw [hexp1, hexp2]
                    _ = _ := by ring
          _ = Y ^ (k + 2) * qBinom Y (n + 1) (k + 2) + qBinom Y (n + 1) (k + 1) := by
                simp [qBinom]

private lemma qBinom_mul_prod (Y : PowerSeries (ZMod 2)) :
    ∀ n k : ℕ, k ≤ n →
      qBinom Y n k * (∏ j ∈ Finset.Icc 1 k, (1 + Y ^ j)) =
        ∏ j ∈ Finset.Icc (n - k + 1) n, (1 + Y ^ j) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [qBinom]
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · simp [qBinom]
    · by_cases hkn : k = n
      · subst hkn
        rw [qBinom_self, one_mul, Nat.sub_self, zero_add]
      · have hle1 : k + 1 ≤ n := by omega
        have hle2 : k ≤ n := by omega
        have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp
        have hIcc2 : Finset.Icc (n - k) n = insert (n - k) (Finset.Icc (n - k + 1) n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : n - k ∉ Finset.Icc (n - k + 1) n := by simp
        have hIcc3 : Finset.Icc (n + 1 - (k + 1) + 1) (n + 1) = insert (n + 1) (Finset.Icc (n - k + 1) n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot3 : n + 1 ∉ Finset.Icc (n - k + 1) n := by simp
        rw [qBinom_rec2, add_mul, mul_assoc, ih (k + 1) hle1]
        rw [hIcc1, Finset.prod_insert hnot1]
        have h2 : qBinom Y n k * ((1 + Y ^ (k + 1)) * ∏ j ∈ Finset.Icc 1 k, (1 + Y ^ j)) =
            (1 + Y ^ (k + 1)) * ∏ j ∈ Finset.Icc (n - k + 1) n, (1 + Y ^ j) := by
          rw [← mul_assoc, mul_comm (qBinom Y n k), mul_assoc, ih k hle2]
        rw [h2]
        have hsub : n - (k + 1) + 1 = n - k := by omega
        rw [hsub, hIcc2, Finset.prod_insert hnot2, hIcc3, Finset.prod_insert hnot3]
        have hcomb : Y ^ (k + 1) * (1 + Y ^ (n - k)) + (1 + Y ^ (k + 1)) = 1 + Y ^ (n + 1) := by
          have hexp : Y ^ (k + 1) * Y ^ (n - k) = Y ^ (n + 1) := by
            rw [← pow_add]; congr 1; omega
          calc Y ^ (k + 1) * (1 + Y ^ (n - k)) + (1 + Y ^ (k + 1))
              = 1 + 2 * Y ^ (k + 1) + Y ^ (k + 1) * Y ^ (n - k) := by ring
            _ = 1 + Y ^ (n + 1) := by rw [two_eq_zero_ps, zero_mul, add_zero, hexp]
        linear_combination (∏ j ∈ Finset.Icc (n - k + 1) n, (1 + Y ^ j)) * hcomb

private lemma tri_succ (n : ℕ) : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
  rcases n with _ | m
  · rfl
  · have h : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma four_add_rearr {α : Type*} [AddCommMonoid α] (A B C D : α) :
    (A + B) + (C + D) = (A + C) + D + B := by
  rw [add_assoc A B, add_left_comm B C, ← add_assoc A C, add_assoc (A + C), add_comm B D, ← add_assoc]
private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h := tri_succ m
    have h1 : 2 * ((m + 1) * m / 2) = 2 * (m * (m - 1) / 2) + 2 * m := by omega
    rcases m with _ | m
    · rfl
    · simp only [Nat.add_sub_cancel] at h1 ih ⊢
      linarith

private lemma cauchy_mid_term {R : Type*} [CommRing R]
    (q1 q2 y1 y2 y3 y4 a1 a2 a b1 b : R)
    (ha : a1 * a = a2) (hy : y2 * y3 = y4 * y1) :
    q1 * y1 * a1 * (b1 * b) * a + q2 * y2 * a2 * b1 * (b * y3) =
      (q1 + y4 * q2) * y1 * a2 * (b1 * b) := by
  calc q1 * y1 * a1 * (b1 * b) * a + q2 * y2 * a2 * b1 * (b * y3)
      = q1 * y1 * (a1 * a) * (b1 * b) + q2 * (y2 * y3) * a2 * (b1 * b) := by ring
    _ = q1 * y1 * a2 * (b1 * b) + q2 * (y4 * y1) * a2 * (b1 * b) := by rw [ha, hy]
    _ = (q1 + y4 * q2) * y1 * a2 * (b1 * b) := by ring

private lemma cauchy_qBinom (Y a b : PowerSeries (ZMod 2)) :
    ∀ n : ℕ, ∏ j ∈ Finset.range n, (a + b * Y ^ j) =
      ∑ k ∈ Finset.range (n + 1), qBinom Y n k * Y ^ (k * (k - 1) / 2) * a ^ (n - k) * b ^ k
  | 0 => by simp [qBinom]
  | n + 1 => by
    rw [Finset.prod_range_succ, cauchy_qBinom Y a b n]
    let f : ℕ → ℕ → PowerSeries (ZMod 2) := fun m k =>
      qBinom Y m k * Y ^ (k * (k - 1) / 2) * a ^ (m - k) * b ^ k
    change (∑ k ∈ Finset.range (n + 1), f n k) * (a + b * Y ^ n) =
      ∑ k ∈ Finset.range (n + 2), f (n + 1) k
    rw [mul_add, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_range_succ' (fun k => f n k * a) n,
        Finset.sum_range_succ (fun k => f n k * (b * Y ^ n)) n,
        Finset.sum_range_succ' (fun k => f (n + 1) k) (n + 1),
        Finset.sum_range_succ (fun k => f (n + 1) (k + 1)) n]
    have h0 : f n 0 * a = f (n + 1) 0 := by
      dsimp only [f]
      have hq0 : qBinom Y n 0 = 1 := by cases n <;> rfl
      have hq1 : qBinom Y (n + 1) 0 = 1 := rfl
      rw [hq0, hq1, Nat.sub_zero, Nat.sub_zero, pow_succ]
      ring
    have htop : f n n * (b * Y ^ n) = f (n + 1) (n + 1) := by
      dsimp only [f]
      rw [qBinom_self, qBinom_self, Nat.sub_self, Nat.sub_self, Nat.add_sub_cancel]
      calc 1 * Y ^ (n * (n - 1) / 2) * a ^ 0 * b ^ n * (b * Y ^ n)
          = Y ^ (n * (n - 1) / 2 + n) * b ^ (n + 1) := by rw [pow_add, pow_succ]; ring
        _ = 1 * Y ^ ((n + 1) * n / 2) * a ^ 0 * b ^ (n + 1) := by rw [tri_succ]; ring
    have hmid : ∑ k ∈ Finset.range n, (f n (k + 1) * a + f n k * (b * Y ^ n)) =
        ∑ k ∈ Finset.range n, f (n + 1) (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      dsimp only [f]
      rw [qBinom, Nat.add_sub_cancel, show n + 1 - (k + 1) = n - k by omega, pow_succ b k]
      have ha1 : a ^ (n - (k + 1)) * a = a ^ (n - k) := by
        rw [← pow_succ]; congr 1; omega
      have hexp : k * (k - 1) / 2 + n = (n - k) + (k + 1) * k / 2 := by
        have := tri_succ k; omega
      have hy : Y ^ (k * (k - 1) / 2) * Y ^ n = Y ^ (n - k) * Y ^ ((k + 1) * k / 2) := by
        rw [← pow_add, ← pow_add, hexp]
      exact cauchy_mid_term _ _ _ _ _ _ _ _ _ _ _ ha1 hy
    rw [Finset.sum_add_distrib] at hmid
    rw [← h0, ← htop, ← hmid]
    exact four_add_rearr _ _ _ _

private def JPred (M r m : ℕ) : Prop :=
  m % M = 0 ∨ m % M = r ∨ m % M = M - r

private instance (M r : ℕ) : DecidablePred (JPred M r) := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private def jExp (M r : ℕ) (t : ℤ) : ℕ :=
  Int.toNat ((M : ℤ) * t * (t - 1) / 2 + (r : ℤ) * t)

private lemma jExp_exact {M r : ℕ} (hr0 : 0 < r) (hrM : r < M) (t : ℤ) :
    ((jExp M r t : ℕ) : ℤ) = (M : ℤ) * t * (t - 1) / 2 + (r : ℤ) * t := by
  have hr0z : (0 : ℤ) < r := by omega
  have hrMz : (r : ℤ) < M := by omega
  dsimp [jExp]
  refine Int.toNat_of_nonneg ?_
  have hdiv : (2 : ℤ) ∣ (M : ℤ) * t * (t - 1) := by
    rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(M : ℤ) * k * (2 * k - 1), by ring⟩
    · exact ⟨(M : ℤ) * (2 * k + 1) * k, by ring⟩
  rcases hdiv with ⟨q, hq⟩
  have h2q : 2 * q = (M : ℤ) * t * (t - 1) := by linarith
  have hdiv_eq : (M : ℤ) * t * (t - 1) / 2 = q := by omega
  rw [hdiv_eq]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have ht1 : t ≤ -1 := by omega
    have hquad : -2 * t ≤ t * (t - 1) := by nlinarith
    nlinarith
  · simp at hq; omega
  · have ht1 : 1 ≤ t := by omega
    have h0 : 0 ≤ t * (t - 1) := by nlinarith
    have : 0 ≤ (M : ℤ) * (t * (t - 1)) := by nlinarith
    nlinarith

private lemma jExp_ge {M r : ℕ} (hr0 : 0 < r) (hrM : r < M) (t : ℤ) :
    t.natAbs - 1 ≤ jExp M r t := by
  have hr0z : (0 : ℤ) < r := by omega
  have hrMz : (r : ℤ) < M := by omega
  have h := jExp_exact hr0 hrM t
  have hdiv : (2 : ℤ) ∣ (M : ℤ) * t * (t - 1) := by
    rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(M : ℤ) * k * (2 * k - 1), by ring⟩
    · exact ⟨(M : ℤ) * (2 * k + 1) * k, by ring⟩
  rcases hdiv with ⟨q, hq⟩
  have hdiv_eq : (M : ℤ) * t * (t - 1) / 2 = q := by omega
  rw [hdiv_eq] at h
  have h2 : 2 * (jExp M r t : ℤ) = (M : ℤ) * t * (t - 1) + 2 * (r : ℤ) * t := by linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnat : (t.natAbs : ℤ) = -t := Int.ofNat_natAbs_of_nonpos (by omega)
    have ht1 : t ≤ -1 := by omega
    have hquad : -2 * t ≤ t * (t - 1) := by nlinarith
    have : 2 * ((t.natAbs : ℤ) - 1) ≤ 2 * (jExp M r t : ℤ) := by nlinarith
    omega
  · simp
  · have hnat : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg (by omega)
    have ht1 : 1 ≤ t := by omega
    have h0 : 0 ≤ t * (t - 1) := by nlinarith
    have : 0 ≤ (M : ℤ) * (t * (t - 1)) := by nlinarith
    have : 2 * ((t.natAbs : ℤ) - 1) ≤ 2 * (jExp M r t : ℤ) := by nlinarith
    omega

private lemma jExp_inj {M r : ℕ} (hr0 : 0 < r) (h2r : 2 * r < M) :
    Function.Injective (jExp M r) := by
  intro t₁ t₂ h
  have h1 := jExp_exact hr0 (by omega : r < M) t₁
  have h2 := jExp_exact hr0 (by omega : r < M) t₂
  have hdiv1 : (2 : ℤ) ∣ (M : ℤ) * t₁ * (t₁ - 1) := by
    rcases Int.even_or_odd t₁ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(M : ℤ) * k * (2 * k - 1), by ring⟩
    · exact ⟨(M : ℤ) * (2 * k + 1) * k, by ring⟩
  have hdiv2 : (2 : ℤ) ∣ (M : ℤ) * t₂ * (t₂ - 1) := by
    rcases Int.even_or_odd t₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(M : ℤ) * k * (2 * k - 1), by ring⟩
    · exact ⟨(M : ℤ) * (2 * k + 1) * k, by ring⟩
  rcases hdiv1 with ⟨q₁, hq₁⟩
  rcases hdiv2 with ⟨q₂, hq₂⟩
  have heq : (M : ℤ) * t₁ * (t₁ - 1) + 2 * (r : ℤ) * t₁ = (M : ℤ) * t₂ * (t₂ - 1) + 2 * (r : ℤ) * t₂ := by
    have : q₁ + (r : ℤ) * t₁ = q₂ + (r : ℤ) * t₂ := by
      have : (jExp M r t₁ : ℤ) = (jExp M r t₂ : ℤ) := by exact_mod_cast h
      omega
    linarith
  have hfac : (t₁ - t₂) * ((M : ℤ) * (t₁ + t₂ - 1) + 2 * (r : ℤ)) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with h0 | h0
  · omega
  · exfalso
    have hM2r : (M : ℤ) * (t₁ + t₂ - 1) = -2 * (r : ℤ) := by omega
    have hdiv : (M : ℤ) ∣ (2 * (r : ℤ)) := ⟨-(t₁ + t₂ - 1), by linarith⟩
    have hle : (M : ℤ) ≤ 2 * (r : ℤ) := Int.le_of_dvd (by omega) hdiv
    omega

private noncomputable def jSum (M r : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun d =>
    ∑ t ∈ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2), if jExp M r t = d then (1 : ZMod 2) else 0

open Classical in
private lemma coeff_jSum {M r : ℕ} (hr0 : 0 < r) (h2r : 2 * r < M) (d : ℕ) :
    (jSum M r).coeff d = if ∃ t : ℤ, jExp M r t = d then 1 else 0 := by
  rw [jSum, PowerSeries.coeff_mk]
  by_cases h : ∃ t : ℤ, jExp M r t = d
  · rcases h with ⟨t₀, ht₀⟩
    have hmem : t₀ ∈ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2) := by
      have hge := jExp_ge hr0 (by omega : r < M) t₀
      rw [ht₀] at hge
      simp only [Finset.mem_Icc]
      omega
    rw [if_pos ⟨t₀, ht₀⟩, Finset.sum_eq_single t₀]
    · simp [ht₀]
    · intro t _ hne
      rw [if_neg (fun heq => hne (jExp_inj hr0 h2r (heq.trans ht₀.symm)))]
    · intro hnm; exact absurd hmem hnm
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg (fun heq => h ⟨t, heq⟩)]

-- Clean version of coeff_unit_trunc_eq using Finset.sum_range_succ:
private lemma coeff_unit_trunc_eq' {f g : PowerSeries (ZMod 2)} {d : ℕ}
    (hf0 : f.coeff 0 = 1) (hfg : ∀ k ≤ d, (f * g).coeff k = f.coeff k) :
    ∀ k ≤ d, g.coeff k = (1 : PowerSeries (ZMod 2)).coeff k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkd
    have hk := hfg k hkd
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)] at hk
    rcases k with _ | k
    · simp only [Finset.sum_range_one, Nat.sub_zero, hf0, one_mul, PowerSeries.coeff_one, ↓reduceIte] at hk ⊢
      exact hk
    · rw [Finset.sum_range_succ', Nat.sub_zero, hf0, one_mul] at hk
      rw [Finset.sum_range_succ] at hk
      have h0 : g.coeff 0 = 1 := by
        have := ih 0 (by omega) (by omega)
        simpa [PowerSeries.coeff_one] using this
      have hmid : ∑ i ∈ Finset.range k, f.coeff (i + 1) * g.coeff (k + 1 - (i + 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hlt : k + 1 - (i + 1) < k + 1 := by omega
        have hpos : k + 1 - (i + 1) ≠ 0 := by omega
        rw [ih _ hlt (by omega), PowerSeries.coeff_one, if_neg hpos, mul_zero]
      rw [hmid, zero_add, Nat.sub_self, h0, mul_one] at hk
      have hadd : f.coeff (k + 1) + g.coeff (k + 1) = f.coeff (k + 1) := hk
      have hg : g.coeff (k + 1) = 0 := by
        have := congrArg (fun x => x - f.coeff (k + 1)) hadd
        simpa using this
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
      exact hg

private lemma jacobi_triple_product_mod2 {M r : ℕ} (hr0 : 0 < r) (h2r : 2 * r < M) :
    prodOfPred (JPred M r) = jSum M r := by
  have hrM : r < M := by omega
  ext d
  let N : ℕ := 2 * d + 4
  let Y : PowerSeries (ZMod 2) := X ^ M
  let P_mid : PowerSeries (ZMod 2) := ∏ k ∈ Finset.Icc 1 N, (1 + Y ^ k)
  let P_left : PowerSeries (ZMod 2) :=
    (∏ k ∈ Finset.Icc 1 N, (1 + (X : PowerSeries (ZMod 2)) ^ (M * k - r))) *
    (∏ k ∈ Finset.Icc 1 N, (1 + (X : PowerSeries (ZMod 2)) ^ (M * (k - 1) + r)))
  -- Step 1: Show (P_mid * P_left).coeff d = (prodOfPred (JPred M r)).coeff d
  have hLHS : (P_mid * P_left).coeff d = (prodOfPred (JPred M r)).coeff d := by
    have hdisj12 : Disjoint ((Finset.Icc 1 N).image (fun k => M * k))
        ((Finset.Icc 1 N).image (fun k => M * k - r)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
      rcases h1 with ⟨k₁, _, rfl⟩
      rcases h2 with ⟨k₂, hk₂, h2⟩
      have hm1 : (M * k₁) % M = 0 := Nat.mul_mod_right M k₁
      have hm2 : (M * k₂ - r) % M = M - r := by
        have hsub : M * k₂ - r = M * (k₂ - 1) + (M - r) := by
          have hMk : M * k₂ = M * (k₂ - 1) + M := by
            conv_lhs => rw [← Nat.sub_add_cancel hk₂.1]
            ring
          have hge : M ≤ M * k₂ := Nat.le_mul_of_pos_right M (by omega)
          omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hm2
      omega
    have hdisj12_3 : Disjoint (((Finset.Icc 1 N).image (fun k => M * k)) ∪
        ((Finset.Icc 1 N).image (fun k => M * k - r)))
        ((Finset.Icc 1 N).image (fun k => M * (k - 1) + r)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h1 h2
      rcases h2 with ⟨k₃, _, rfl⟩
      have hmod3 : (M * (k₃ - 1) + r) % M = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
      rcases h1 with ⟨k₁, _, h1⟩ | ⟨k₂, hk₂, h1⟩
      · have hm1 : (M * k₁) % M = 0 := Nat.mul_mod_right M k₁
        rw [h1] at hm1
        omega
      · have hm2 : (M * k₂ - r) % M = M - r := by
          have hsub : M * k₂ - r = M * (k₂ - 1) + (M - r) := by
            have hMk : M * k₂ = M * (k₂ - 1) + M := by
              conv_lhs => rw [← Nat.sub_add_cancel hk₂.1]
              ring
            have hge : M ≤ M * k₂ := Nat.le_mul_of_pos_right M (by omega)
            omega
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hm2
        omega
    have hset : ((Finset.Icc 1 N).image (fun k => M * k) ∪
        (Finset.Icc 1 N).image (fun k => M * k - r)) ∪
        (Finset.Icc 1 N).image (fun k => M * (k - 1) + r) =
        (Finset.Icc 1 (M * N)).filter (JPred M r) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, JPred]
      constructor
      · rintro ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
        · exact ⟨⟨by nlinarith, Nat.mul_le_mul_left M hk.2⟩, Or.inl (Nat.mul_mod_right M k)⟩
        · have hge : M ≤ M * k := Nat.le_mul_of_pos_right M hk.1
          have hsub : M * k - r = M * (k - 1) + (M - r) := by
            have hMk : M * k = M * (k - 1) + M := by
              conv_lhs => rw [← Nat.sub_add_cancel hk.1]
              ring
            omega
          have hleN : M * k ≤ M * N := Nat.mul_le_mul_left M hk.2
          refine ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ?_)⟩
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        · refine ⟨⟨by omega, ?_⟩, Or.inr (Or.inl ?_)⟩
          · have hleN : M * (k - 1) + M ≤ M * N := by
              have h1 : k - 1 + 1 ≤ N := by omega
              calc M * (k - 1) + M = M * (k - 1 + 1) := by ring
                _ ≤ M * N := Nat.mul_le_mul_left M h1
            omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
      · rintro ⟨⟨hm1, hmN⟩, h0 | h1 | h2⟩
        · left; left
          refine ⟨m / M, ⟨?_, ?_⟩, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)⟩
          · have := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)) (by omega : 0 < M)
            exact this
          · exact Nat.div_le_of_le_mul hmN
        · right
          refine ⟨m / M + 1, ⟨Nat.succ_pos _, ?_⟩, ?_⟩
          · have : m / M < N := by
              by_contra hge
              have hge1 : M * N ≤ M * (m / M) := Nat.mul_le_mul_left M (by omega)
              have hdm : M * (m / M) + m % M = m := Nat.div_add_mod m M
              omega
            omega
          · simp only [Nat.add_sub_cancel]
            have := Nat.div_add_mod m M
            omega
        · left; right
          refine ⟨m / M + 1, ⟨Nat.succ_pos _, ?_⟩, ?_⟩
          · have : m / M < N := by
              by_contra hge
              have hge1 : M * N ≤ M * (m / M) := Nat.mul_le_mul_left M (by omega)
              have hdm : M * (m / M) + m % M = m := Nat.div_add_mod m M
              omega
            omega
          · have := Nat.div_add_mod m M
            have hmul : M * (m / M + 1) = M * (m / M) + M := by ring
            omega
    have hP1 : P_mid = ∏ m ∈ (Finset.Icc 1 N).image (fun k => M * k), (1 + (X : PowerSeries (ZMod 2)) ^ m) := by
      dsimp [P_mid, Y]
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun k _ => by rw [← pow_mul]
      · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
    have hP2 : ∏ k ∈ Finset.Icc 1 N, (1 + (X : PowerSeries (ZMod 2)) ^ (M * k - r)) =
        ∏ m ∈ (Finset.Icc 1 N).image (fun k => M * k - r), (1 + (X : PowerSeries (ZMod 2)) ^ m) := by
      rw [Finset.prod_image]
      intro a ha b hb h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have ha' : r ≤ M * a := by nlinarith
      have hb' : r ≤ M * b := by nlinarith
      have : M * a = M * b := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hP3 : ∏ k ∈ Finset.Icc 1 N, (1 + (X : PowerSeries (ZMod 2)) ^ (M * (k - 1) + r)) =
        ∏ m ∈ (Finset.Icc 1 N).image (fun k => M * (k - 1) + r), (1 + (X : PowerSeries (ZMod 2)) ^ m) := by
      rw [Finset.prod_image]
      intro a ha b hb h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have : M * (a - 1) = M * (b - 1) := by omega
      have : a - 1 = b - 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega
    have hprod_eq : P_mid * P_left =
        ∏ m ∈ (Finset.Icc 1 (M * N)).filter (JPred M r), (1 + (X : PowerSeries (ZMod 2)) ^ m) := by
      dsimp [P_left]
      rw [← mul_assoc, hP1, hP2, hP3, ← Finset.prod_union hdisj12, ← Finset.prod_union hdisj12_3, hset]
    rw [hprod_eq]
    exact coeff_prod_filter_stable (JPred M r) (by dsimp [N]; nlinarith)
  -- Step 2: Homogeneous Cauchy identity for P_left!
  let E0 : ℕ := M * (N * (N - 1) / 2) + N * (M * N - r)
  have hCauchy : (X : PowerSeries (ZMod 2)) ^ E0 * P_left =
      ∑ k ∈ Finset.range (2 * N + 1),
        qBinom Y (2 * N) k * (X : PowerSeries (ZMod 2)) ^ (E0 + jExp M r ((k : ℤ) - N)) := by
    have hC := cauchy_qBinom Y ((X : PowerSeries (ZMod 2)) ^ (M * N - r)) 1 (2 * N)
    -- Rewrite LHS of hC as X^E0 * P_left!
    have hLHS_C : ∏ j ∈ Finset.range (2 * N), ((X : PowerSeries (ZMod 2)) ^ (M * N - r) + 1 * Y ^ j) =
        (X : PowerSeries (ZMod 2)) ^ E0 * P_left := by
      rw [show 2 * N = N + N by ring, Finset.prod_range_add]
      have hpart1 : ∏ j ∈ Finset.range N, ((X : PowerSeries (ZMod 2)) ^ (M * N - r) + 1 * Y ^ j) =
          (X : PowerSeries (ZMod 2)) ^ (M * (N * (N - 1) / 2)) *
          ∏ k ∈ Finset.Icc 1 N, (1 + (X : PowerSeries (ZMod 2)) ^ (M * k - r)) := by
        have hfac : ∀ j ∈ Finset.range N,
            (X : PowerSeries (ZMod 2)) ^ (M * N - r) + 1 * Y ^ j =
              (X : PowerSeries (ZMod 2)) ^ (M * j) * (1 + (X : PowerSeries (ZMod 2)) ^ (M * (N - j) - r)) := by
          intro j hj
          rw [Finset.mem_range] at hj
          dsimp [Y]
          rw [one_mul, ← pow_mul, mul_add ((X : PowerSeries (ZMod 2)) ^ (M * j)), mul_one, ← pow_add, add_comm]
          congr 2
          have hNj : 1 ≤ N - j := by omega
          have h1 : r ≤ M * (N - j) := by nlinarith
          have h2 : M * j + M * (N - j) = M * N := by
            rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
          omega
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← Finset.mul_sum, Finset.sum_range_id]
        · refine Finset.prod_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; exact ⟨N - k, by omega, by omega⟩
          · intro j _; rfl
      have hpart2 : ∏ j ∈ Finset.range N, ((X : PowerSeries (ZMod 2)) ^ (M * N - r) + 1 * Y ^ (N + j)) =
          (X : PowerSeries (ZMod 2)) ^ (N * (M * N - r)) *
          ∏ k ∈ Finset.Icc 1 N, (1 + (X : PowerSeries (ZMod 2)) ^ (M * (k - 1) + r)) := by
        have hfac : ∀ j ∈ Finset.range N,
            (X : PowerSeries (ZMod 2)) ^ (M * N - r) + 1 * Y ^ (N + j) =
              (X : PowerSeries (ZMod 2)) ^ (M * N - r) * (1 + (X : PowerSeries (ZMod 2)) ^ (M * j + r)) := by
          intro j _
          dsimp [Y]
          rw [one_mul, ← pow_mul, mul_add ((X : PowerSeries (ZMod 2)) ^ (M * N - r)), mul_one, ← pow_add]
          congr 2
          have h1 : r ≤ M * N := by dsimp [N]; nlinarith
          have h2 : M * (N + j) = M * N + M * j := by ring
          omega
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
        · refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro a _ b _ h; omega
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; exact ⟨k - 1, by omega, by omega⟩
          · intro j _; simp
      rw [hpart1, hpart2]
      dsimp [E0, P_left]
      rw [pow_add]
      ring
    rw [hLHS_C] at hC
    rw [hC]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    dsimp [Y]
    rw [one_pow, mul_one, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
    congr 2
    -- Prove exponent equality in ℤ!
    zify
    have hj := jExp_exact hr0 hrM ((k : ℤ) - N)
    rw [hj]
    have hsub1 : ((M * N - r : ℕ) : ℤ) = (M : ℤ) * N - r := by
      have : r ≤ M * N := by dsimp [N]; nlinarith
      omega
    have hsub2 : ((2 * N - k : ℕ) : ℤ) = 2 * (N : ℤ) - k := by omega
    have hdiv_t : (2 : ℤ) ∣ (M : ℤ) * ((k : ℤ) - N) * (((k : ℤ) - N) - 1) := by
      rcases Int.even_or_odd ((k : ℤ) - N) with ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hq]; exact ⟨(M : ℤ) * q * (2 * q - 1), by ring⟩
      · rw [hq]; exact ⟨(M : ℤ) * (2 * q + 1) * q, by ring⟩
    have hk_nat : 2 * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      have h1 := two_mul_tri_nat k
      rcases k with _ | k
      · simp
      · have h1z : (2 : ℤ) * (((k + 1) * (k + 1 - 1) / 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) * ((k + 1 - 1 : ℕ) : ℤ) := by
          exact_mod_cast h1
        have hsub : ((k + 1 - 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 := by omega
        rw [hsub] at h1z; exact h1z
    have hN_nat : 2 * ((N * (N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
      have h1 := two_mul_tri_nat N
      have hN1 : 1 ≤ N := by dsimp [N]; omega
      have h1z : (2 : ℤ) * ((N * (N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) * ((N - 1 : ℕ) : ℤ) := by
        exact_mod_cast h1
      have hsub : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      rw [hsub] at h1z; exact h1z
    rcases hdiv_t with ⟨qt, hqt⟩
    have hqt_div : (M : ℤ) * ((k : ℤ) - N) * (((k : ℤ) - N) - 1) / 2 = qt := by omega
    rw [hqt_div]
    dsimp [E0]
    rw [hsub1, hsub2]
    have h2eq : 2 * ((M : ℤ) * ((k * (k - 1) / 2 : ℕ) : ℤ) + ((M : ℤ) * (N : ℤ) - (r : ℤ)) * (2 * (N : ℤ) - (k : ℤ))) =
        2 * ((M : ℤ) * ((N * (N - 1) / 2 : ℕ) : ℤ) + (N : ℤ) * ((M : ℤ) * (N : ℤ) - (r : ℤ)) + (qt + (r : ℤ) * ((k : ℤ) - (N : ℤ)))) := by
      linear_combination (M : ℤ) * hk_nat - (M : ℤ) * hN_nat + hqt
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2eq
  -- Step 3: Multiply hCauchy by P_mid and extract coeff (E0 + d)!
  have hmid_mul : (P_mid * P_left).coeff d =
      ∑ k ∈ Finset.range (2 * N + 1),
        (P_mid * qBinom Y (2 * N) k * (X : PowerSeries (ZMod 2)) ^ (jExp M r ((k : ℤ) - N))).coeff d := by
    have h1 : (P_mid * ((X : PowerSeries (ZMod 2)) ^ E0 * P_left)).coeff (E0 + d) =
        (P_mid * P_left).coeff d := by
      rw [← mul_assoc, mul_comm P_mid, mul_assoc, PowerSeries.coeff_X_pow_mul']
      simp
    rw [← h1, hCauchy, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, ← mul_assoc, ← mul_assoc]
    have hcomm : P_mid * qBinom Y (2 * N) k * (X : PowerSeries (ZMod 2)) ^ E0 *
        (X : PowerSeries (ZMod 2)) ^ jExp M r ((k : ℤ) - N) =
        (X : PowerSeries (ZMod 2)) ^ E0 *
        (P_mid * qBinom Y (2 * N) k * (X : PowerSeries (ZMod 2)) ^ jExp M r ((k : ℤ) - N)) := by ring
    rw [hcomm, PowerSeries.coeff_X_pow_mul']
    simp
  rw [← hLHS, hmid_mul]
  -- Step 4: For each k with jExp M r (k - N) ≤ d, show (P_mid * qBinom Y (2*N) k).coeff s = [s = 0] for s ≤ d!
  have hterm : ∀ k ∈ Finset.range (2 * N + 1),
      (P_mid * qBinom Y (2 * N) k * (X : PowerSeries (ZMod 2)) ^ jExp M r ((k : ℤ) - N)).coeff d =
        if jExp M r ((k : ℤ) - N) = d then 1 else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [mul_comm _ (X ^ jExp M r ((k : ℤ) - N)), PowerSeries.coeff_X_pow_mul']
    by_cases hle : jExp M r ((k : ℤ) - N) ≤ d
    · rw [if_pos hle]
      -- From jExp ≤ d, |k - N| ≤ d + 1, so k ≥ 3 and 2*N - k ≥ 3!
      have hge := jExp_ge hr0 hrM ((k : ℤ) - N)
      have habs : ((k : ℤ) - N).natAbs ≤ d + 1 := by omega
      have hlo : d + 1 < k := by dsimp [N] at hk habs ⊢; omega
      have hhi : d + 1 < 2 * N - k := by dsimp [N] at hk habs ⊢; omega
      -- Compare (∏_{j=1}^k (1+Y^j)) * (P_mid * qBinom Y (2*N) k) with (∏_{j=1}^k (1+Y^j)) up to degree d!
      let F : PowerSeries (ZMod 2) := ∏ j ∈ Finset.Icc 1 k, (1 + Y ^ j)
      have hF0 : F.coeff 0 = 1 := by
        have hstep : ∀ S : Finset ℕ, (∀ j ∈ S, 1 ≤ j) → (∏ j ∈ S, (1 + Y ^ j)).coeff 0 = 1 := by
          intro S
          induction S using Finset.induction with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hpos
            rw [Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
                ← PowerSeries.coeff_zero_eq_constantCoeff]
            rw [ih fun j hj => hpos j (Finset.mem_insert_of_mem hj), mul_one]
            dsimp [Y]
            rw [← pow_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
            have : M * a ≠ 0 := Nat.mul_ne_zero (by omega) (by have := hpos a (Finset.mem_insert_self a s); omega)
            simp [this.symm]
        exact hstep _ fun j hj => (Finset.mem_Icc.mp hj).1
      have hprod_id : F * (P_mid * qBinom Y (2 * N) k) =
          P_mid * ∏ j ∈ Finset.Icc (2 * N - k + 1) (2 * N), (1 + Y ^ j) := by
        have hq := qBinom_mul_prod Y (2 * N) k (by omega)
        calc F * (P_mid * qBinom Y (2 * N) k) = P_mid * (qBinom Y (2 * N) k * F) := by ring
          _ = _ := by rw [hq]
      -- Auxiliary: multiplying by ∏_{j ∈ S} (1 + Y^j) with all M*j > d preserves coeff s for s ≤ d!
      have hmul_high : ∀ (A : PowerSeries (ZMod 2)) (S : Finset ℕ), (∀ j ∈ S, d < M * j) →
          ∀ t ≤ d, (A * ∏ j ∈ S, (1 + Y ^ j)).coeff t = A.coeff t := by
        intro A S
        induction S using Finset.induction with
        | empty => intro _ _ _; simp
        | insert a s ha ih =>
          intro hgt t htd
          rw [Finset.prod_insert ha, mul_comm (1 + Y ^ a), ← mul_assoc]
          have hstep : ((A * ∏ j ∈ s, (1 + Y ^ j)) * (1 + Y ^ a)).coeff t =
              (A * ∏ j ∈ s, (1 + Y ^ j)).coeff t := by
            dsimp [Y]; rw [← pow_mul]
            exact coeff_mul_one_add_X_pow_of_lt _ (lt_of_le_of_lt htd (hgt a (Finset.mem_insert_self a s)))
          rw [hstep]
          exact ih (fun j hj => hgt j (Finset.mem_insert_of_mem hj)) t htd
      have hPmid_F : ∀ s ≤ d, P_mid.coeff s = F.coeff s := by
        intro s hsd
        by_cases hkN : k ≤ N
        · have hU : Finset.Icc 1 N = Finset.Icc 1 k ∪ Finset.Ioc k N := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hD : Disjoint (Finset.Icc 1 k) (Finset.Ioc k N) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
          change (∏ j ∈ Finset.Icc 1 N, (1 + Y ^ j)).coeff s = F.coeff s
          rw [hU, Finset.prod_union hD]
          exact hmul_high F _ (fun j hj => by simp only [Finset.mem_Ioc] at hj; nlinarith) s hsd
        · have hU : Finset.Icc 1 k = Finset.Icc 1 N ∪ Finset.Ioc N k := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hD : Disjoint (Finset.Icc 1 N) (Finset.Ioc N k) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
          symm
          change (∏ j ∈ Finset.Icc 1 k, (1 + Y ^ j)).coeff s = P_mid.coeff s
          rw [hU, Finset.prod_union hD]
          exact hmul_high P_mid _ (fun j hj => by simp only [Finset.mem_Ioc] at hj; dsimp [N] at hj; nlinarith) s hsd
      have hfg : ∀ s ≤ d, (F * (P_mid * qBinom Y (2 * N) k)).coeff s = F.coeff s := by
        intro s hsd
        rw [hprod_id, hmul_high P_mid _ (fun j hj => by simp only [Finset.mem_Icc] at hj; nlinarith) s hsd]
        exact hPmid_F s hsd
      have hres := coeff_unit_trunc_eq' hF0 hfg (d - jExp M r ((k : ℤ) - N)) (Nat.sub_le d _)
      rw [hres, PowerSeries.coeff_one]
      by_cases heq : jExp M r ((k : ℤ) - N) = d
      · simp [heq]
      · have hne : d - jExp M r ((k : ℤ) - N) ≠ 0 := by omega
        simp [heq, hne]
    · rw [if_neg hle, if_neg (by omega)]
  rw [Finset.sum_congr rfl hterm]
  classical
  rw [coeff_jSum hr0 h2r d]
  -- Match sum over k ∈ range (2*N + 1) with ∃ t, jExp M r t = d!
  by_cases h : ∃ t : ℤ, jExp M r t = d
  · rcases h with ⟨t₀, ht₀⟩
    have hge := jExp_ge hr0 hrM t₀
    rw [ht₀] at hge
    let k₀ : ℕ := Int.toNat (t₀ + N)
    have hk₀_eq : (k₀ : ℤ) - N = t₀ := by
      dsimp [k₀, N]
      omega
    have hk₀_mem : k₀ ∈ Finset.range (2 * N + 1) := by
      rw [Finset.mem_range]; dsimp [k₀, N]; omega
    rw [if_pos ⟨t₀, ht₀⟩, Finset.sum_eq_single k₀]
    · rw [hk₀_eq, if_pos ht₀]
    · intro k _ hne
      rw [if_neg]
      intro heq
      have ht := jExp_inj hr0 h2r (heq.trans ht₀.symm)
      omega
    · intro hnm; exact absurd hk₀_mem hnm
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg fun heq => h ⟨(k : ℤ) - N, heq⟩]

/-! ### Quintuple Product Identity mod 2 from Jacobi Triple Product mod 2 -/

private def QPred (M r m : ℕ) : Prop :=
  JPred M r m ∨ m % (2 * M) = M - 2 * r ∨ m % (2 * M) = M + 2 * r

private instance (M r : ℕ) : DecidablePred (QPred M r) := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private def qExp1 (M r : ℕ) (k : ℤ) : ℕ :=
  Int.toNat ((M : ℤ) * k * (3 * k + 1) / 2 - 3 * (r : ℤ) * k)

private def qExp2 (M r : ℕ) (k : ℤ) : ℕ :=
  Int.toNat ((M : ℤ) * k * (3 * k + 1) / 2 + 3 * (r : ℤ) * k + (r : ℤ))

private lemma qExp1_exact {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) (k : ℤ) :
    ((qExp1 M r k : ℕ) : ℤ) = (M : ℤ) * k * (3 * k + 1) / 2 - 3 * (r : ℤ) * k := by
  have hr0z : (0 : ℤ) < r := by omega
  have h4rz : 4 * (r : ℤ) < M := by omega
  dsimp [qExp1]
  refine Int.toNat_of_nonneg ?_
  have hdiv : (2 : ℤ) ∣ (M : ℤ) * k * (3 * k + 1) := by
    rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨(M : ℤ) * q * (6 * q + 1), by ring⟩
    · exact ⟨(M : ℤ) * (2 * q + 1) * (3 * q + 2), by ring⟩
  rcases hdiv with ⟨q, hq⟩
  have : (M : ℤ) * k * (3 * k + 1) / 2 = q := by omega
  rw [this]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have : k ≤ -1 := by omega
    have hq2 : -2 * k ≤ k * (3 * k + 1) := by nlinarith
    nlinarith
  · simp at hq; omega
  · have : 1 ≤ k := by omega
    have hq2 : 4 * k ≤ k * (3 * k + 1) := by nlinarith
    nlinarith

private lemma qExp2_exact {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) (k : ℤ) :
    ((qExp2 M r k : ℕ) : ℤ) = (M : ℤ) * k * (3 * k + 1) / 2 + 3 * (r : ℤ) * k + (r : ℤ) := by
  have hr0z : (0 : ℤ) < r := by omega
  have h4rz : 4 * (r : ℤ) < M := by omega
  dsimp [qExp2]
  refine Int.toNat_of_nonneg ?_
  have hdiv : (2 : ℤ) ∣ (M : ℤ) * k * (3 * k + 1) := by
    rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨(M : ℤ) * q * (6 * q + 1), by ring⟩
    · exact ⟨(M : ℤ) * (2 * q + 1) * (3 * q + 2), by ring⟩
  rcases hdiv with ⟨q, hq⟩
  have : (M : ℤ) * k * (3 * k + 1) / 2 = q := by omega
  rw [this]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have : k ≤ -1 := by omega
    have hq2 : -2 * k ≤ k * (3 * k + 1) := by nlinarith
    nlinarith
  · simp at hq; omega
  · have : 1 ≤ k := by omega
    have hq2 : 4 * k ≤ k * (3 * k + 1) := by nlinarith
    nlinarith

private lemma qExp1_ge {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) (k : ℤ) :
    k.natAbs ≤ qExp1 M r k := by
  have hr0z : (0 : ℤ) < r := by omega
  have h4rz : 4 * (r : ℤ) < M := by omega
  have h := qExp1_exact hr0 h4r k
  have hdiv : (2 : ℤ) ∣ (M : ℤ) * k * (3 * k + 1) := by
    rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨(M : ℤ) * q * (6 * q + 1), by ring⟩
    · exact ⟨(M : ℤ) * (2 * q + 1) * (3 * q + 2), by ring⟩
  rcases hdiv with ⟨q, hq⟩
  have hq_div : (M : ℤ) * k * (3 * k + 1) / 2 = q := by omega
  rw [hq_div] at h
  have h2 : 2 * (qExp1 M r k : ℤ) = (M : ℤ) * k * (3 * k + 1) - 6 * (r : ℤ) * k := by linarith
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hnat : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
    have : k ≤ -1 := by omega
    have hq2 : -2 * k ≤ k * (3 * k + 1) := by nlinarith
    have : 2 * (k.natAbs : ℤ) ≤ 2 * (qExp1 M r k : ℤ) := by nlinarith
    omega
  · simp
  · have hnat : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by omega)
    have : 1 ≤ k := by omega
    have hq2 : 4 * k ≤ k * (3 * k + 1) := by nlinarith
    have : 2 * (k.natAbs : ℤ) ≤ 2 * (qExp1 M r k : ℤ) := by nlinarith
    omega

private lemma qExp2_ge {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) (k : ℤ) :
    k.natAbs ≤ qExp2 M r k := by
  have hr0z : (0 : ℤ) < r := by omega
  have h4rz : 4 * (r : ℤ) < M := by omega
  have h := qExp2_exact hr0 h4r k
  have hdiv : (2 : ℤ) ∣ (M : ℤ) * k * (3 * k + 1) := by
    rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨(M : ℤ) * q * (6 * q + 1), by ring⟩
    · exact ⟨(M : ℤ) * (2 * q + 1) * (3 * q + 2), by ring⟩
  rcases hdiv with ⟨q, hq⟩
  have hq_div : (M : ℤ) * k * (3 * k + 1) / 2 = q := by omega
  rw [hq_div] at h
  have h2 : 2 * (qExp2 M r k : ℤ) = (M : ℤ) * k * (3 * k + 1) + 6 * (r : ℤ) * k + 2 * (r : ℤ) := by linarith
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hnat : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
    have : k ≤ -1 := by omega
    have hq2 : -2 * k ≤ k * (3 * k + 1) := by nlinarith
    have : 2 * (k.natAbs : ℤ) ≤ 2 * (qExp2 M r k : ℤ) := by nlinarith
    omega
  · simp
  · have hnat : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by omega)
    have : 1 ≤ k := by omega
    have hq2 : 4 * k ≤ k * (3 * k + 1) := by nlinarith
    have : 2 * (k.natAbs : ℤ) ≤ 2 * (qExp2 M r k : ℤ) := by nlinarith
    omega

private noncomputable def qSum (M r : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun d =>
    (∑ k ∈ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2), if qExp1 M r k = d then (1 : ZMod 2) else 0) +
    (∑ k ∈ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2), if qExp2 M r k = d then (1 : ZMod 2) else 0)

private lemma quintuple_prod_mul_jacobi {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) :
    prodOfPred (QPred M r) * prodOfPred (JPred M r) =
      prodOfPred (fun m => M ∣ m) * prodOfPred (JPred M (2 * r)) := by
  rw [prodOfPred_mul]
  have hxor : prodOfPred (fun m => (QPred M r m ∧ ¬ JPred M r m) ∨ (¬ QPred M r m ∧ JPred M r m)) =
      prodOfPred (fun m => m % (2 * M) = M - 2 * r ∨ m % (2 * M) = M + 2 * r) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [QPred, JPred]
    have hdisj : ¬ ((m % M = 0 ∨ m % M = r ∨ m % M = M - r) ∧
        (m % (2 * M) = M - 2 * r ∨ m % (2 * M) = M + 2 * r)) := by
      rintro ⟨h1, h2⟩
      have hmod : m % M = (m % (2 * M)) % M := by
        have := Nat.mod_mod_of_dvd m (dvd_mul_left M 2)
        exact this.symm
      rcases h2 with h2 | h2
      · rw [h2] at hmod
        rw [Nat.mod_eq_of_lt (by omega : M - 2 * r < M)] at hmod
        omega
      · rw [h2] at hmod
        have : (M + 2 * r) % M = 2 * r := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hmod
        omega
    tauto
  have hand : prodOfPred (fun m => 2 ∣ m ∧ QPred M r (m / 2) ∧ JPred M r (m / 2)) =
      prodOfPred (fun m => m % (2 * M) = 0 ∨ m % (2 * M) = 2 * r ∨ m % (2 * M) = 2 * M - 2 * r) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [QPred, JPred]
    constructor
    · rintro ⟨⟨k, rfl⟩, _, hk⟩
      have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
      rw [hdiv] at hk
      rcases hk with h0 | h1 | h2
      · left
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, rfl⟩
        rw [show 2 * (M * q) = (2 * M) * q by ring, Nat.mul_mod_right]
      · right; left
        have hdm := Nat.div_add_mod k M
        have hmul : (2 * M) * (k / M) = 2 * (M * (k / M)) := by ring
        have : 2 * k = (2 * M) * (k / M) + 2 * r := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · right; right
        have hdm := Nat.div_add_mod k M
        have hmul : (2 * M) * (k / M) = 2 * (M * (k / M)) := by ring
        have : 2 * k = (2 * M) * (k / M) + (2 * M - 2 * r) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rintro (h0 | h1 | h2)
      · have h2d : 2 ∣ m := dvd_trans (dvd_mul_right 2 M) (Nat.dvd_of_mod_eq_zero h0)
        rcases h2d with ⟨k, rfl⟩
        have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
        have hkm : k % M = 0 := by
          rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
          have : 2 * k = 2 * (M * q) := by linarith
          have : k = M * q := by omega
          rw [this, Nat.mul_mod_right]
        exact ⟨⟨k, rfl⟩, Or.inl (Or.inl (by rw [hdiv]; exact hkm)), Or.inl (by rw [hdiv]; exact hkm)⟩
      · have h2d : 2 ∣ m := by
          have hdm := Nat.div_add_mod m (2 * M)
          have hmul : (2 * M) * (m / (2 * M)) = 2 * (M * (m / (2 * M))) := by ring
          exact ⟨M * (m / (2 * M)) + r, by omega⟩
        rcases h2d with ⟨k, rfl⟩
        have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
        have hkm : k % M = r := by
          have hdm := Nat.div_add_mod (2 * k) (2 * M)
          have hmul : (2 * M) * (2 * k / (2 * M)) = 2 * (M * (2 * k / (2 * M))) := by ring
          have hq : k = M * (2 * k / (2 * M)) + r := by omega
          rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact ⟨⟨k, rfl⟩, Or.inl (Or.inr (Or.inl (by rw [hdiv]; exact hkm))), Or.inr (Or.inl (by rw [hdiv]; exact hkm))⟩
      · have h2d : 2 ∣ m := by
          have hdm := Nat.div_add_mod m (2 * M)
          have hmul : (2 * M) * (m / (2 * M)) = 2 * (M * (m / (2 * M))) := by ring
          exact ⟨M * (m / (2 * M)) + (M - r), by omega⟩
        rcases h2d with ⟨k, rfl⟩
        have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
        have hkm : k % M = M - r := by
          have hdm := Nat.div_add_mod (2 * k) (2 * M)
          have hmul : (2 * M) * (2 * k / (2 * M)) = 2 * (M * (2 * k / (2 * M))) := by ring
          have hq : k = M * (2 * k / (2 * M)) + (M - r) := by omega
          rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact ⟨⟨k, rfl⟩, Or.inl (Or.inr (Or.inr (by rw [hdiv]; exact hkm))), Or.inr (Or.inr (by rw [hdiv]; exact hkm))⟩
  rw [hxor, hand, ← prodOfPred_disj_union]
  · -- Now RHS: prodOfPred (M ∣ ·) * prodOfPred (JPred M (2*r))
    rw [prodOfPred_mul]
    have hR1 : prodOfPred (fun m => (M ∣ m ∧ ¬ JPred M (2 * r) m) ∨ (¬ M ∣ m ∧ JPred M (2 * r) m)) =
        prodOfPred (fun m => m % M = 2 * r ∨ m % M = M - 2 * r) := by
      refine prodOfPred_congr fun m _ => ?_
      simp only [JPred, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro (⟨h0, hno⟩ | ⟨h0, h | h | h⟩)
        · exact absurd (Or.inl h0) hno
        · exact absurd h h0
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inr ⟨by omega, Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨by omega, Or.inr (Or.inr h)⟩
    have hR2 : prodOfPred (fun m => 2 ∣ m ∧ M ∣ m / 2 ∧ JPred M (2 * r) (m / 2)) =
        prodOfPred (fun m => m % (2 * M) = 0) := by
      refine prodOfPred_congr fun m _ => ?_
      simp only [JPred]
      constructor
      · rintro ⟨⟨k, rfl⟩, hk, _⟩
        have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
        rw [hdiv] at hk
        rcases hk with ⟨q, rfl⟩
        rw [show 2 * (M * q) = (2 * M) * q by ring, Nat.mul_mod_right]
      · intro h0
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, rfl⟩
        have hdiv : 2 * M * q / 2 = M * q := by
          rw [show 2 * M * q = 2 * (M * q) by ring, Nat.mul_div_right _ (by omega)]
        refine ⟨⟨M * q, by ring⟩, ?_, Or.inl ?_⟩
        · rw [hdiv]; exact dvd_mul_right M q
        · rw [hdiv, Nat.mul_mod_right]
    rw [hR1, hR2, ← prodOfPred_disj_union]
    · refine prodOfPred_congr fun m _ => ?_
      have hmod : m % M = (m % (2 * M)) % M := (Nat.mod_mod_of_dvd m (dvd_mul_left M 2)).symm
      have hlt : m % (2 * M) < 2 * M := Nat.mod_lt m (by omega)
      constructor
      · rintro ((h | h) | (h | h | h))
        · left; rw [hmod, h, Nat.mod_eq_of_lt (by omega)]; right; rfl
        · left; rw [hmod, h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; left; rfl
        · right; exact h
        · left; rw [hmod, h, Nat.mod_eq_of_lt (by omega)]; left; rfl
        · left; rw [hmod, h]
          have : (2 * M - 2 * r) % M = M - 2 * r := by
            have : 2 * M - 2 * r = M + (M - 2 * r) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [this]; right; rfl
      · rintro ((h | h) | h)
        · by_cases hltM : m % (2 * M) < M
          · rw [hmod, Nat.mod_eq_of_lt hltM] at h
            right; right; left; exact h
          · have : (m % (2 * M)) % M = m % (2 * M) - M := by
              have : m % (2 * M) = M + (m % (2 * M) - M) := by omega
              conv_lhs => rw [this]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, this] at h
            left; right; omega
        · by_cases hltM : m % (2 * M) < M
          · rw [hmod, Nat.mod_eq_of_lt hltM] at h
            left; left; exact h
          · have : (m % (2 * M)) % M = m % (2 * M) - M := by
              have : m % (2 * M) = M + (m % (2 * M) - M) := by omega
              conv_lhs => rw [this]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod, this] at h
            right; right; right; omega
        · right; left; exact h
    · intro m _
      rintro ⟨h1 | h1, h2⟩
      · have : m % M = 0 := by
          rcases Nat.dvd_of_mod_eq_zero h2 with ⟨q, rfl⟩
          rw [show 2 * M * q = M * (2 * q) by ring, Nat.mul_mod_right]
        omega
      · have : m % M = 0 := by
          rcases Nat.dvd_of_mod_eq_zero h2 with ⟨q, rfl⟩
          rw [show 2 * M * q = M * (2 * q) by ring, Nat.mul_mod_right]
        omega
  · intro m _
    rintro ⟨h1 | h1, h2 | h2 | h2⟩ <;> omega

private lemma quintuple_coeff_lhs {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) (d : ℕ) :
    (qSum M r * jSum M r).coeff d =
      (((Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2) ×ˢ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2)).filter
        fun ka => qExp1 M r ka.1 + jExp M r ka.2 = d).card : ZMod 2) +
      (((Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2) ×ˢ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2)).filter
        fun ka => qExp2 M r ka.1 + jExp M r ka.2 = d).card : ZMod 2) := by
  have hrM : r < M := by omega
  let B : ℤ := d + 2
  let S : Finset ℤ := Finset.Icc (-B) B
  change (qSum M r * jSum M r).coeff d =
    (((S ×ˢ S).filter fun ka => qExp1 M r ka.1 + jExp M r ka.2 = d).card : ZMod 2) +
    (((S ×ˢ S).filter fun ka => qExp2 M r ka.1 + jExp M r ka.2 = d).card : ZMod 2)
  rw [PowerSeries.coeff_mul]
  have hq_exp : ∀ n ≤ d, (qSum M r).coeff n =
      (∑ k ∈ S, if qExp1 M r k = n then (1 : ZMod 2) else 0) +
      (∑ k ∈ S, if qExp2 M r k = n then (1 : ZMod 2) else 0) := by
    intro n hnd
    rw [qSum, PowerSeries.coeff_mk]
    congr 1
    · refine Finset.sum_subset (Finset.Icc_subset_Icc (by dsimp [B]; omega) (by dsimp [B]; omega)) ?_
      intro k _ hnot
      rw [if_neg]
      intro heq
      have hge := qExp1_ge hr0 h4r k
      simp only [Finset.mem_Icc] at hnot
      omega
    · refine Finset.sum_subset (Finset.Icc_subset_Icc (by dsimp [B]; omega) (by dsimp [B]; omega)) ?_
      intro k _ hnot
      rw [if_neg]
      intro heq
      have hge := qExp2_ge hr0 h4r k
      simp only [Finset.mem_Icc] at hnot
      omega
  have hj_exp : ∀ m ≤ d, (jSum M r).coeff m =
      ∑ a ∈ S, if jExp M r a = m then (1 : ZMod 2) else 0 := by
    intro m hmd
    rw [jSum, PowerSeries.coeff_mk]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by dsimp [B]; omega) (by dsimp [B]; omega)) ?_
    intro a _ hnot
    rw [if_neg]
    intro heq
    have hge := jExp_ge hr0 hrM a
    simp only [Finset.mem_Icc] at hnot
    omega
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (qSum M r).coeff i * (jSum M r).coeff j)]
  have hrew : ∑ i ∈ Finset.range (d + 1), (qSum M r).coeff i * (jSum M r).coeff (d - i) =
      ∑ i ∈ Finset.range (d + 1),
        ((∑ k ∈ S, if qExp1 M r k = i then (1 : ZMod 2) else 0) *
         (∑ a ∈ S, if jExp M r a = d - i then (1 : ZMod 2) else 0) +
         (∑ k ∈ S, if qExp2 M r k = i then (1 : ZMod 2) else 0) *
         (∑ a ∈ S, if jExp M r a = d - i then (1 : ZMod 2) else 0)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hq_exp i (by omega), hj_exp (d - i) (by omega), add_mul]
  rw [hrew, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.card_filter, Nat.cast_sum]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ka _ => ?_
    by_cases hsum : qExp1 M r ka.1 + jExp M r ka.2 = d
    · rw [if_pos hsum, Finset.sum_eq_single (qExp1 M r ka.1)]
      · have : d - qExp1 M r ka.1 = jExp M r ka.2 := by omega
        simp [this]
      · intro i _ hne
        rw [if_neg (Ne.symm hne), zero_mul]
      · intro hnm; exfalso; apply hnm; rw [Finset.mem_range]; omega
    · rw [if_neg hsum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases h1 : qExp1 M r ka.1 = i
      · have h2 : jExp M r ka.2 ≠ d - i := by omega
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [Finset.card_filter, Nat.cast_sum]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ka _ => ?_
    by_cases hsum : qExp2 M r ka.1 + jExp M r ka.2 = d
    · rw [if_pos hsum, Finset.sum_eq_single (qExp2 M r ka.1)]
      · have : d - qExp2 M r ka.1 = jExp M r ka.2 := by omega
        simp [this]
      · intro i _ hne
        rw [if_neg (Ne.symm hne), zero_mul]
      · intro hnm; exfalso; apply hnm; rw [Finset.mem_range]; omega
    · rw [if_neg hsum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases h1 : qExp2 M r ka.1 = i
      · have h2 : jExp M r ka.2 ≠ d - i := by omega
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

private lemma quintuple_coeff_rhs {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) (d : ℕ) :
    ((PowerSeries.mk fun n => if M ∣ n then (fSeries 24).coeff (n / M) else 0) * jSum M (2 * r)).coeff d =
      (((Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2) ×ˢ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2)).filter
        fun cb => M * pentagonal (-cb.1) + jExp M (2 * r) cb.2 = d).card : ZMod 2) := by
  have h2rM : 2 * r < M := by omega
  let B : ℤ := d + 2
  let S : Finset ℤ := Finset.Icc (-B) B
  change ((PowerSeries.mk fun n => if M ∣ n then (fSeries 24).coeff (n / M) else 0) * jSum M (2 * r)).coeff d =
    (((S ×ˢ S).filter fun cb => M * pentagonal (-cb.1) + jExp M (2 * r) cb.2 = d).card : ZMod 2)
  rw [PowerSeries.coeff_mul]
  have hp_exp : ∀ n ≤ d, (PowerSeries.mk fun m => if M ∣ m then (fSeries 24).coeff (m / M) else 0).coeff n =
      ∑ c ∈ S, if M * pentagonal (-c) = n then (1 : ZMod 2) else 0 := by
    intro n hnd
    rw [PowerSeries.coeff_mk]
    have hpent_ge : ∀ c : ℤ, c.natAbs ≤ pentagonal (-c) := by
      intro c
      have hp := two_mul_natCast_pentagonal_neg c
      rcases le_or_gt 0 c with hc | hc
      · have hnat : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc
        have : 2 * (c.natAbs : ℤ) ≤ 2 * (pentagonal (-c) : ℤ) := by nlinarith
        omega
      · have hnat : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (by omega)
        have : 2 * (c.natAbs : ℤ) ≤ 2 * (pentagonal (-c) : ℤ) := by nlinarith
        omega
    by_cases hMn : M ∣ n
    · rcases hMn with ⟨q, rfl⟩
      rw [if_pos ⟨q, rfl⟩, Nat.mul_div_right q (by omega), coeff_fSeries]
      by_cases hsq : IsSquare (24 * q + 1)
      · rw [if_pos hsq]
        obtain ⟨k₀, hk₀⟩ := (pentagonal_range_iff q).mpr hsq
        have hmem : -k₀ ∈ S := by
          have := hpent_ge (-k₀)
          rw [neg_neg, hk₀] at this
          simp only [S, Finset.mem_Icc]
          have hqle : q ≤ M * q := Nat.le_mul_of_pos_left q (by omega)
          dsimp [B]; omega
        rw [Finset.sum_eq_single (-k₀)]
        · simp [hk₀]
        · intro c _ hne
          rw [if_neg]
          intro heq
          have hpc : pentagonal (-c) = pentagonal k₀ := by
            rw [hk₀]; exact Nat.eq_of_mul_eq_mul_left (by omega) heq
          have := pentagonal_injective hpc
          omega
        · intro hnm; exact absurd hmem hnm
      · rw [if_neg hsq]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [if_neg]
        intro heq
        have hpc : pentagonal (-c) = q := Nat.eq_of_mul_eq_mul_left (by omega) heq
        exact hsq ((pentagonal_range_iff q).mp ⟨-c, hpc⟩)
    · rw [if_neg hMn]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg fun heq => hMn ⟨pentagonal (-c), heq.symm⟩]
  have hj2_exp : ∀ m ≤ d, (jSum M (2 * r)).coeff m =
      ∑ b ∈ S, if jExp M (2 * r) b = m then (1 : ZMod 2) else 0 := by
    intro m hmd
    rw [jSum, PowerSeries.coeff_mk]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by dsimp [B]; omega) (by dsimp [B]; omega)) ?_
    intro b _ hnot
    rw [if_neg]
    intro heq
    have hge := jExp_ge (by omega : 0 < 2 * r) h2rM b
    simp only [Finset.mem_Icc] at hnot
    omega
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (PowerSeries.mk fun m => if M ∣ m then (fSeries 24).coeff (m / M) else 0).coeff i *
    (jSum M (2 * r)).coeff j)]
  have hrew : ∑ i ∈ Finset.range (d + 1),
      (PowerSeries.mk fun m => if M ∣ m then (fSeries 24).coeff (m / M) else 0).coeff i *
      (jSum M (2 * r)).coeff (d - i) =
      ∑ i ∈ Finset.range (d + 1),
        (∑ c ∈ S, if M * pentagonal (-c) = i then (1 : ZMod 2) else 0) *
        (∑ b ∈ S, if jExp M (2 * r) b = d - i then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hp_exp i (by omega), hj2_exp (d - i) (by omega)]
  rw [hrew, Finset.card_filter, Nat.cast_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cb _ => ?_
  by_cases hsum : M * pentagonal (-cb.1) + jExp M (2 * r) cb.2 = d
  · rw [if_pos hsum, Finset.sum_eq_single (M * pentagonal (-cb.1))]
    · have : d - M * pentagonal (-cb.1) = jExp M (2 * r) cb.2 := by omega
      simp [this]
    · intro i _ hne
      rw [if_neg (Ne.symm hne), zero_mul]
    · intro hnm; exfalso; apply hnm; rw [Finset.mem_range]; omega
  · rw [if_neg hsum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h1 : M * pentagonal (-cb.1) = i
    · have h2 : jExp M (2 * r) cb.2 ≠ d - i := by omega
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma quintuple_sum_mul_jacobi {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) :
    qSum M r * jSum M r =
      (PowerSeries.mk fun d => if M ∣ d then (fSeries 24).coeff (d / M) else 0) * jSum M (2 * r) := by
  have hrM : r < M := by omega
  have h2rM : 2 * r < M := by omega
  ext d
  let B : ℤ := d + 2
  let S : Finset ℤ := Finset.Icc (-B) B
  rw [quintuple_coeff_lhs hr0 h4r d, quintuple_coeff_rhs hr0 h4r d]
  change (((S ×ˢ S).filter fun ka => qExp1 M r ka.1 + jExp M r ka.2 = d).card : ZMod 2) +
      (((S ×ˢ S).filter fun ka => qExp2 M r ka.1 + jExp M r ka.2 = d).card : ZMod 2) =
      (((S ×ˢ S).filter fun cb => M * pentagonal (-cb.1) + jExp M (2 * r) cb.2 = d).card : ZMod 2)
  let A1 := (S ×ˢ S).filter fun ka => qExp1 M r ka.1 + jExp M r ka.2 = d
  let A2 := (S ×ˢ S).filter fun ka => qExp2 M r ka.1 + jExp M r ka.2 = d
  let R := (S ×ˢ S).filter fun cb => M * pentagonal (-cb.1) + jExp M (2 * r) cb.2 = d
  let A1_even := A1.filter fun ka => Even (ka.2 - 3 * ka.1)
  let A1_odd := A1.filter fun ka => ¬ Even (ka.2 - 3 * ka.1)
  let A2_even := A2.filter fun ka => Even (ka.2 + 3 * ka.1 + 1)
  let A2_odd := A2.filter fun ka => ¬ Even (ka.2 + 3 * ka.1 + 1)
  let R_even := R.filter fun cb => Even (cb.1 + cb.2)
  let R_odd := R.filter fun cb => ¬ Even (cb.1 + cb.2)
  have hpent_2 : ∀ c : ℤ, 2 * (pentagonal (-c) : ℤ) = c * (3 * c + 1) :=
    two_mul_natCast_pentagonal_neg
  -- Helper: exact 2 * (qExp1 + jExp) and 2 * (qExp2 + jExp) and 2 * (M*pent + jExp2)
  have h2_A1 : ∀ k a : ℤ, 2 * ((qExp1 M r k + jExp M r a : ℕ) : ℤ) =
      (M : ℤ) * (k * (3 * k + 1) + a * (a - 1)) + 2 * (r : ℤ) * (a - 3 * k) := by
    intro k a
    push_cast
    rw [qExp1_exact hr0 h4r k, jExp_exact hr0 hrM a]
    have hd1 : (2 : ℤ) ∣ (M : ℤ) * k * (3 * k + 1) := by
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(M : ℤ) * q * (6 * q + 1), by ring⟩
      · exact ⟨(M : ℤ) * (2 * q + 1) * (3 * q + 2), by ring⟩
    have hd2 : (2 : ℤ) ∣ (M : ℤ) * a * (a - 1) := by
      rcases Int.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(M : ℤ) * q * (2 * q - 1), by ring⟩
      · exact ⟨(M : ℤ) * (2 * q + 1) * q, by ring⟩
    rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩
    have e1 : (M : ℤ) * k * (3 * k + 1) / 2 = q1 := by omega
    have e2 : (M : ℤ) * a * (a - 1) / 2 = q2 := by omega
    rw [e1, e2]; linarith
  have h2_A2 : ∀ k a : ℤ, 2 * ((qExp2 M r k + jExp M r a : ℕ) : ℤ) =
      (M : ℤ) * (k * (3 * k + 1) + a * (a - 1)) + 2 * (r : ℤ) * (a + 3 * k + 1) := by
    intro k a
    push_cast
    rw [qExp2_exact hr0 h4r k, jExp_exact hr0 hrM a]
    have hd1 : (2 : ℤ) ∣ (M : ℤ) * k * (3 * k + 1) := by
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(M : ℤ) * q * (6 * q + 1), by ring⟩
      · exact ⟨(M : ℤ) * (2 * q + 1) * (3 * q + 2), by ring⟩
    have hd2 : (2 : ℤ) ∣ (M : ℤ) * a * (a - 1) := by
      rcases Int.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(M : ℤ) * q * (2 * q - 1), by ring⟩
      · exact ⟨(M : ℤ) * (2 * q + 1) * q, by ring⟩
    rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩
    have e1 : (M : ℤ) * k * (3 * k + 1) / 2 = q1 := by omega
    have e2 : (M : ℤ) * a * (a - 1) / 2 = q2 := by omega
    rw [e1, e2]; linarith
  have h2_R : ∀ c b : ℤ, 2 * ((M * pentagonal (-c) + jExp M (2 * r) b : ℕ) : ℤ) =
      (M : ℤ) * (c * (3 * c + 1) + b * (b - 1)) + 4 * (r : ℤ) * b := by
    intro c b
    push_cast
    rw [jExp_exact (by omega : 0 < 2 * r) h2rM b]
    have hd2 : (2 : ℤ) ∣ (M : ℤ) * b * (b - 1) := by
      rcases Int.even_or_odd b with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(M : ℤ) * q * (2 * q - 1), by ring⟩
      · exact ⟨(M : ℤ) * (2 * q + 1) * q, by ring⟩
    rcases hd2 with ⟨q2, hq2⟩
    have e2 : (M : ℤ) * b * (b - 1) / 2 = q2 := by omega
    have hp := hpent_2 c
    rw [e2]; push_cast
    linear_combination (M : ℤ) * hp - hq2
  have hmem_S_of_ge : ∀ x : ℤ, x.natAbs ≤ d + 1 → x ∈ S := by
    intro x hx; simp only [S, Finset.mem_Icc, B]; omega
  -- Bijection 1: A1_even ↔ R_even via (k, a) ↦ (-(a + k) / 2, (a - 3*k) / 2), inverse (c, b) ↦ (-(b + c)/2, 2*b + 3*k)
  have hcard1 : A1_even.card = R_even.card := by
    refine Finset.card_bij (fun ka _ => (-(ka.2 + ka.1) / 2, (ka.2 - 3 * ka.1) / 2)) ?_ ?_ ?_
    · intro ka hka
      simp only [A1_even, A1, Finset.mem_filter] at hka
      rcases hka with ⟨⟨_, hsum⟩, ⟨b, hb⟩⟩
      have hb_eq : (ka.2 - 3 * ka.1) / 2 = b := by omega
      let c : ℤ := -2 * ka.1 - b
      have hc_eq : -(ka.2 + ka.1) / 2 = c := by dsimp [c]; omega
      have hsum_R : M * pentagonal (-c) + jExp M (2 * r) b = d := by
        have h1 := h2_A1 ka.1 ka.2
        have h2 := h2_R c b
        have halg : c * (3 * c + 1) + b * (b - 1) = ka.1 * (3 * ka.1 + 1) + ka.2 * (ka.2 - 1) := by
          have : ka.2 = 2 * b + 3 * ka.1 := by omega
          dsimp [c]; rw [this]; ring
        have hlin : 4 * (r : ℤ) * b = 2 * (r : ℤ) * (ka.2 - 3 * ka.1) := by rw [hb]; ring
        have : 2 * ((M * pentagonal (-c) + jExp M (2 * r) b : ℕ) : ℤ) = 2 * (d : ℤ) := by
          rw [h2, halg, hlin, ← h1, hsum]
        omega
      have hc_mem : c ∈ S := by
        have hpc : c.natAbs ≤ pentagonal (-c) := by
          have hp := hpent_2 c
          rcases le_or_gt 0 c with h | h
          · have : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg h
            have : 2 * (c.natAbs : ℤ) ≤ 2 * (pentagonal (-c) : ℤ) := by nlinarith
            omega
          · have : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (by omega)
            have : 2 * (c.natAbs : ℤ) ≤ 2 * (pentagonal (-c) : ℤ) := by nlinarith
            omega
        have : pentagonal (-c) ≤ M * pentagonal (-c) := Nat.le_mul_of_pos_left _ (by omega)
        exact hmem_S_of_ge c (by omega)
      have hb_mem : b ∈ S := by
        have := jExp_ge (by omega : 0 < 2 * r) h2rM b
        exact hmem_S_of_ge b (by omega)
      rw [hc_eq, hb_eq]
      simp only [R_even, R, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hc_mem, hb_mem⟩, hsum_R⟩, ⟨-ka.1, by dsimp [c]; ring⟩⟩
    · intro ka₁ h₁ ka₂ h₂ heq
      simp only [A1_even, Finset.mem_filter] at h₁ h₂
      rcases h₁.2 with ⟨b₁, hb₁⟩; rcases h₂.2 with ⟨b₂, hb₂⟩
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      ext <;> omega
    · intro cb hcb
      simp only [R_even, R, Finset.mem_filter] at hcb
      rcases hcb with ⟨⟨_, hsum⟩, ⟨t, ht⟩⟩
      let k : ℤ := -t
      let a : ℤ := 2 * cb.2 + 3 * k
      have hsum_A1 : qExp1 M r k + jExp M r a = d := by
        have h1 := h2_A1 k a
        have h2 := h2_R cb.1 cb.2
        have halg : cb.1 * (3 * cb.1 + 1) + cb.2 * (cb.2 - 1) = k * (3 * k + 1) + a * (a - 1) := by
          have : cb.1 = -2 * k - cb.2 := by dsimp [k]; omega
          dsimp [a]; rw [this]; ring
        have hlin : 4 * (r : ℤ) * cb.2 = 2 * (r : ℤ) * (a - 3 * k) := by dsimp [a]; ring
        have : 2 * ((qExp1 M r k + jExp M r a : ℕ) : ℤ) = 2 * (d : ℤ) := by
          rw [h1, ← halg, ← hlin, ← h2, hsum]
        omega
      have hk_mem : k ∈ S := hmem_S_of_ge k (by have := qExp1_ge hr0 h4r k; omega)
      have ha_mem : a ∈ S := hmem_S_of_ge a (by have := jExp_ge hr0 hrM a; omega)
      refine ⟨(k, a), ?_, ?_⟩
      · simp only [A1_even, A1, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hk_mem, ha_mem⟩, hsum_A1⟩, ⟨cb.2, by dsimp [a]; ring⟩⟩
      · ext <;> dsimp [k, a] <;> omega
  -- Bijection 2: A2_even ↔ R_odd via (k, a) ↦ ((a - k - 1) / 2, (a + 3*k + 1) / 2), inverse (c, b) ↦ ((b - c - 1)/2, 2*b - 3*k - 1)
  have hcard2 : A2_even.card = R_odd.card := by
    refine Finset.card_bij (fun ka _ => ((ka.2 - ka.1 - 1) / 2, (ka.2 + 3 * ka.1 + 1) / 2)) ?_ ?_ ?_
    · intro ka hka
      simp only [A2_even, A2, Finset.mem_filter] at hka
      rcases hka with ⟨⟨_, hsum⟩, ⟨b, hb⟩⟩
      have hb_eq : (ka.2 + 3 * ka.1 + 1) / 2 = b := by omega
      let c : ℤ := -2 * ka.1 + b - 1
      have hc_eq : (ka.2 - ka.1 - 1) / 2 = c := by dsimp [c]; omega
      have hsum_R : M * pentagonal (-c) + jExp M (2 * r) b = d := by
        have h1 := h2_A2 ka.1 ka.2
        have h2 := h2_R c b
        have halg : c * (3 * c + 1) + b * (b - 1) = ka.1 * (3 * ka.1 + 1) + ka.2 * (ka.2 - 1) := by
          have : ka.2 = 2 * b - 3 * ka.1 - 1 := by omega
          dsimp [c]; rw [this]; ring
        have hlin : 4 * (r : ℤ) * b = 2 * (r : ℤ) * (ka.2 + 3 * ka.1 + 1) := by rw [hb]; ring
        have : 2 * ((M * pentagonal (-c) + jExp M (2 * r) b : ℕ) : ℤ) = 2 * (d : ℤ) := by
          rw [h2, halg, hlin, ← h1, hsum]
        omega
      have hc_mem : c ∈ S := by
        have hpc : c.natAbs ≤ pentagonal (-c) := by
          have hp := hpent_2 c
          rcases le_or_gt 0 c with h | h
          · have : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg h
            have : 2 * (c.natAbs : ℤ) ≤ 2 * (pentagonal (-c) : ℤ) := by nlinarith
            omega
          · have : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (by omega)
            have : 2 * (c.natAbs : ℤ) ≤ 2 * (pentagonal (-c) : ℤ) := by nlinarith
            omega
        have : pentagonal (-c) ≤ M * pentagonal (-c) := Nat.le_mul_of_pos_left _ (by omega)
        exact hmem_S_of_ge c (by omega)
      have hb_mem : b ∈ S := by
        have := jExp_ge (by omega : 0 < 2 * r) h2rM b
        exact hmem_S_of_ge b (by omega)
      rw [hc_eq, hb_eq]
      simp only [R_odd, R, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hc_mem, hb_mem⟩, hsum_R⟩, ?_⟩
      rintro ⟨t, ht⟩
      dsimp [c] at ht
      omega
    · intro ka₁ h₁ ka₂ h₂ heq
      simp only [A2_even, Finset.mem_filter] at h₁ h₂
      rcases h₁.2 with ⟨b₁, hb₁⟩; rcases h₂.2 with ⟨b₂, hb₂⟩
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      ext <;> omega
    · intro cb hcb
      simp only [R_odd, R, Finset.mem_filter] at hcb
      rcases hcb with ⟨⟨_, hsum⟩, hodd⟩
      obtain ⟨t, ht⟩ : ∃ t : ℤ, cb.2 - cb.1 - 1 = 2 * t := by
        rcases Int.even_or_odd (cb.1 + cb.2) with hev | ⟨u, hu⟩
        · exact absurd hev hodd
        · exact ⟨cb.2 - u - 1, by omega⟩
      let k : ℤ := t
      let a : ℤ := 2 * cb.2 - 3 * k - 1
      have hsum_A2 : qExp2 M r k + jExp M r a = d := by
        have h1 := h2_A2 k a
        have h2 := h2_R cb.1 cb.2
        have halg : cb.1 * (3 * cb.1 + 1) + cb.2 * (cb.2 - 1) = k * (3 * k + 1) + a * (a - 1) := by
          have : cb.1 = -2 * k + cb.2 - 1 := by dsimp [k]; omega
          dsimp [a]; rw [this]; ring
        have hlin : 4 * (r : ℤ) * cb.2 = 2 * (r : ℤ) * (a + 3 * k + 1) := by dsimp [a]; ring
        have : 2 * ((qExp2 M r k + jExp M r a : ℕ) : ℤ) = 2 * (d : ℤ) := by
          rw [h1, ← halg, ← hlin, ← h2, hsum]
        omega
      have hk_mem : k ∈ S := hmem_S_of_ge k (by have := qExp2_ge hr0 h4r k; omega)
      have ha_mem : a ∈ S := hmem_S_of_ge a (by have := jExp_ge hr0 hrM a; omega)
      refine ⟨(k, a), ?_, ?_⟩
      · simp only [A2_even, A2, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hk_mem, ha_mem⟩, hsum_A2⟩, ⟨cb.2, by dsimp [a]; ring⟩⟩
      · ext <;> dsimp [k, a] <;> omega
  -- Bijection 3: A1_odd ↔ A2_odd via (k, a) ↦ (k + (a - 3*k - 1)/2, a - 3*(k + (a - 3*k - 1)/2) - ... = (a - k - 1)/2, (3 - 1)...)
  -- Explicitly: if a - 3*k = 2*b + 1, map (k, a) ↦ (k + b, 2*b - 3*(k + b)) = ((a - k - 1)/2, (2*(a - 3*k - 1)/2 - 3*(a - k - 1)/2))!
  -- Wait: k2 = k + b, a2 = 2*b - 3*k2 = -3*k - b! Check: a2 + 3*k2 + 1 = 2*b + 1 = a - 3*k!
  have hcard3 : A1_odd.card = A2_odd.card := by
    refine Finset.card_bij (fun ka _ => (ka.1 + (ka.2 - 3 * ka.1 - 1) / 2, -3 * ka.1 - (ka.2 - 3 * ka.1 - 1) / 2)) ?_ ?_ ?_
    · intro ka hka
      simp only [A1_odd, A1, Finset.mem_filter] at hka
      rcases hka with ⟨⟨_, hsum⟩, hodd⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, ka.2 - 3 * ka.1 = 2 * b + 1 := by
        rcases Int.even_or_odd (ka.2 - 3 * ka.1) with hev | ⟨b, hb⟩
        · exact absurd hev hodd
        · exact ⟨b, hb⟩
      have hb_eq : (ka.2 - 3 * ka.1 - 1) / 2 = b := by omega
      let k2 : ℤ := ka.1 + b
      let a2 : ℤ := -3 * ka.1 - b
      have hsum_A2 : qExp2 M r k2 + jExp M r a2 = d := by
        have h1 := h2_A1 ka.1 ka.2
        have h2 := h2_A2 k2 a2
        have halg : k2 * (3 * k2 + 1) + a2 * (a2 - 1) = ka.1 * (3 * ka.1 + 1) + ka.2 * (ka.2 - 1) := by
          have : ka.2 = 2 * b + 1 + 3 * ka.1 := by omega
          dsimp [k2, a2]; rw [this]; ring
        have hlin : a2 + 3 * k2 + 1 = ka.2 - 3 * ka.1 := by dsimp [k2, a2]; omega
        have : 2 * ((qExp2 M r k2 + jExp M r a2 : ℕ) : ℤ) = 2 * (d : ℤ) := by
          rw [h2, halg, hlin, ← h1, hsum]
        omega
      have hk2_mem : k2 ∈ S := hmem_S_of_ge k2 (by have := qExp2_ge hr0 h4r k2; omega)
      have ha2_mem : a2 ∈ S := hmem_S_of_ge a2 (by have := jExp_ge hr0 hrM a2; omega)
      rw [hb_eq]
      simp only [A2_odd, A2, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hk2_mem, ha2_mem⟩, hsum_A2⟩, ?_⟩
      rintro ⟨t, ht⟩
      omega
    · intro ka₁ h₁ ka₂ h₂ heq
      simp only [A1_odd, Finset.mem_filter] at h₁ h₂
      have hodd1 : ∃ b : ℤ, ka₁.2 - 3 * ka₁.1 = 2 * b + 1 := by
        rcases Int.even_or_odd (ka₁.2 - 3 * ka₁.1) with hev | ⟨b, hb⟩
        · exact absurd hev h₁.2
        · exact ⟨b, hb⟩
      have hodd2 : ∃ b : ℤ, ka₂.2 - 3 * ka₂.1 = 2 * b + 1 := by
        rcases Int.even_or_odd (ka₂.2 - 3 * ka₂.1) with hev | ⟨b, hb⟩
        · exact absurd hev h₂.2
        · exact ⟨b, hb⟩
      rcases hodd1 with ⟨b₁, hb₁⟩; rcases hodd2 with ⟨b₂, hb₂⟩
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      ext <;> omega
    · intro ka2 hka2
      simp only [A2_odd, A2, Finset.mem_filter] at hka2
      rcases hka2 with ⟨⟨_, hsum⟩, hodd⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, ka2.2 + 3 * ka2.1 + 1 = 2 * b + 1 := by
        rcases Int.even_or_odd (ka2.2 + 3 * ka2.1 + 1) with hev | ⟨b, hb⟩
        · exact absurd hev hodd
        · exact ⟨b, hb⟩
      let k1 : ℤ := ka2.1 - b
      let a1 : ℤ := 2 * b + 1 + 3 * k1
      have hsum_A1 : qExp1 M r k1 + jExp M r a1 = d := by
        have h1 := h2_A1 k1 a1
        have h2 := h2_A2 ka2.1 ka2.2
        have halg : ka2.1 * (3 * ka2.1 + 1) + ka2.2 * (ka2.2 - 1) = k1 * (3 * k1 + 1) + a1 * (a1 - 1) := by
          have : ka2.2 = 2 * b - 3 * ka2.1 := by omega
          dsimp [k1, a1]; rw [this]; ring
        have hlin : ka2.2 + 3 * ka2.1 + 1 = a1 - 3 * k1 := by dsimp [a1]; omega
        have : 2 * ((qExp1 M r k1 + jExp M r a1 : ℕ) : ℤ) = 2 * (d : ℤ) := by
          rw [h1, ← halg, ← hlin, ← h2, hsum]
        omega
      have hk1_mem : k1 ∈ S := hmem_S_of_ge k1 (by have := qExp1_ge hr0 h4r k1; omega)
      have ha1_mem : a1 ∈ S := hmem_S_of_ge a1 (by have := jExp_ge hr0 hrM a1; omega)
      refine ⟨(k1, a1), ?_, ?_⟩
      · simp only [A1_odd, A1, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨⟨hk1_mem, ha1_mem⟩, hsum_A1⟩, ?_⟩
        rintro ⟨t, ht⟩
        omega
      · refine Prod.ext ?_ ?_
        · show k1 + (a1 - 3 * k1 - 1) / 2 = ka2.1
          dsimp only [k1, a1]; omega
        · show -3 * k1 - (a1 - 3 * k1 - 1) / 2 = ka2.2
          dsimp only [k1, a1]; omega
  have hA1 : A1.card = A1_even.card + A1_odd.card := (Finset.card_filter_add_card_filter_not _).symm
  have hA2 : A2.card = A2_even.card + A2_odd.card := (Finset.card_filter_add_card_filter_not _).symm
  have hR : R.card = R_even.card + R_odd.card := (Finset.card_filter_add_card_filter_not _).symm
  have h2z : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [hA1, hA2, hR, Nat.cast_add, Nat.cast_add, Nat.cast_add, hcard1, hcard2, hcard3]
  calc ((R_even.card : ZMod 2) + (A2_odd.card : ZMod 2)) + ((R_odd.card : ZMod 2) + (A2_odd.card : ZMod 2))
      = (R_even.card : ZMod 2) + (R_odd.card : ZMod 2) + ((A2_odd.card : ZMod 2) + (A2_odd.card : ZMod 2)) := by ring
    _ = (R_even.card : ZMod 2) + (R_odd.card : ZMod 2) := by rw [h2z, add_zero]

private lemma quintuple_product_mod2 {M r : ℕ} (hr0 : 0 < r) (h4r : 4 * r < M) :
    prodOfPred (QPred M r) = qSum M r := by
  have h1 := quintuple_prod_mul_jacobi hr0 h4r
  have h2 := quintuple_sum_mul_jacobi hr0 h4r
  rw [jacobi_triple_product_mod2 hr0 (by omega : 2 * r < M),
      jacobi_triple_product_mod2 (by omega : 0 < 2 * r) (by omega : 2 * (2 * r) < M),
      prodOfPred_all_dvd M (by omega)] at h1
  have heq : prodOfPred (QPred M r) * jSum M r = qSum M r * jSum M r := h1.trans h2.symm
  -- Cancel jSum M r because its constant term is 1!
  have hunit : IsUnit (jSum M r) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 : (jSum M r).coeff 0 = 1 := by
      rw [← jacobi_triple_product_mod2 hr0 (by omega : 2 * r < M)]
      exact prodOfPred_const_coeff _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, h0]
    exact isUnit_one
  exact hunit.mul_right_cancel heq

/-! ### Identify each fSeries a with jSum or qSum and prove the 7 identities -/

private lemma fSeries_eq_jSum {a M r : ℕ} (hr0 : 0 < r) (h2r : 2 * r < M)
    (hiff : ∀ d : ℕ, IsSquare (a * d + 1) ↔ ∃ t : ℤ, jExp M r t = d) :
    fSeries a = prodOfPred (JPred M r) := by
  rw [jacobi_triple_product_mod2 hr0 h2r]
  ext d
  classical
  rw [coeff_fSeries, coeff_jSum hr0 h2r]
  simp only [hiff d]

private lemma fSeries_eq_qSum {a M r c : ℕ} {u₁ u₂ : ℤ}
    (ha : 0 < a) (hr0 : 0 < r) (h4r : 4 * r < M)
    (hc : 4 ≤ c)
    (hu₁ : u₁ = 1 ∨ u₁ = -1)
    (hu₂ : 2 ≤ u₂ ∧ 2 * u₂ < (c : ℤ))
    (h1 : ∀ k : ℤ, (a : ℤ) * (qExp1 M r k : ℤ) + 1 = ((c : ℤ) * k + u₁) ^ 2)
    (h2 : ∀ k : ℤ, (a : ℤ) * (qExp2 M r k : ℤ) + 1 = ((c : ℤ) * k + u₂) ^ 2)
    (hmod : ∀ s : ℕ, 0 < s → a ∣ (s ^ 2 - 1) →
      (s : ℤ) % c = 1 ∨ (s : ℤ) % c = (c : ℤ) - 1 ∨ (s : ℤ) % c = u₂ ∨ (s : ℤ) % c = (c : ℤ) - u₂) :
    fSeries a = prodOfPred (QPred M r) := by
  rw [quintuple_product_mod2 hr0 h4r]
  have hinj1 : Function.Injective (qExp1 M r) := by
    intro k₁ k₂ h
    have heq : ((c : ℤ) * k₁ + u₁) ^ 2 = ((c : ℤ) * k₂ + u₁) ^ 2 := by
      rw [← h1 k₁, ← h1 k₂, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with e | e
    · nlinarith
    · have : (c : ℤ) * (k₁ + k₂) = -2 * u₁ := by linarith
      have hdvd : (c : ℤ) ∣ 2 * u₁ := ⟨-(k₁ + k₂), by linarith⟩
      rcases hu₁ with rfl | rfl
      · have := Int.le_of_dvd (by omega) hdvd; omega
      · have hdvd' : (c : ℤ) ∣ 2 := by simpa using dvd_neg.mp hdvd
        have := Int.le_of_dvd (by omega) hdvd'; omega
  have hinj2 : Function.Injective (qExp2 M r) := by
    intro k₁ k₂ h
    have heq : ((c : ℤ) * k₁ + u₂) ^ 2 = ((c : ℤ) * k₂ + u₂) ^ 2 := by
      rw [← h2 k₁, ← h2 k₂, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with e | e
    · nlinarith
    · have : (c : ℤ) * (k₁ + k₂) = -2 * u₂ := by linarith
      have hdvd : (c : ℤ) ∣ 2 * u₂ := ⟨-(k₁ + k₂), by linarith⟩
      have := Int.le_of_dvd (by omega) hdvd; omega
  have hdisj : ∀ k₁ k₂ : ℤ, qExp1 M r k₁ ≠ qExp2 M r k₂ := by
    intro k₁ k₂ h
    have heq : ((c : ℤ) * k₁ + u₁) ^ 2 = ((c : ℤ) * k₂ + u₂) ^ 2 := by
      rw [← h1 k₁, ← h2 k₂, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with e | e
    · have hdvd : (c : ℤ) ∣ (u₂ - u₁) := ⟨k₁ - k₂, by linarith⟩
      rcases hu₁ with rfl | rfl
      · have := Int.le_of_dvd (by omega) hdvd; omega
      · have := Int.le_of_dvd (by omega) hdvd; omega
    · have hdvd : (c : ℤ) ∣ (u₂ + u₁) := ⟨-(k₁ + k₂), by linarith⟩
      rcases hu₁ with rfl | rfl
      · have := Int.le_of_dvd (by omega) hdvd; omega
      · have := Int.le_of_dvd (by omega) hdvd; omega
  have hiff : ∀ d : ℕ, IsSquare (a * d + 1) ↔ (∃ k : ℤ, qExp1 M r k = d) ∨ (∃ k : ℤ, qExp2 M r k = d) := by
    intro d
    constructor
    · rintro ⟨s, hs⟩
      have hs2 : s ^ 2 = a * d + 1 := by rw [sq]; exact hs.symm
      have hs0 : 0 < s := by
        rcases Nat.eq_zero_or_pos s with rfl | hp
        · simp at hs2
        · exact hp
      have hadvd : a ∣ s ^ 2 - 1 := ⟨d, by omega⟩
      have hm := hmod s hs0 hadvd
      have hdiv_mod : (s : ℤ) = (c : ℤ) * ((s : ℤ) / (c : ℤ)) + (s : ℤ) % (c : ℤ) := (Int.mul_ediv_add_emod _ _).symm
      rcases hm with h | h | h | h
      · left
        rcases hu₁ with rfl | rfl
        · refine ⟨(s : ℤ) / (c : ℤ), ?_⟩
          have hq := h1 ((s : ℤ) / (c : ℤ))
          have hs_eq : (c : ℤ) * ((s : ℤ) / (c : ℤ)) + 1 = (s : ℤ) := by omega
          rw [hs_eq] at hq
          have : (a : ℤ) * (qExp1 M r ((s : ℤ) / (c : ℤ)) : ℤ) = (a : ℤ) * (d : ℤ) := by
            have : ((s : ℤ)) ^ 2 = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hs2
            omega
          exact_mod_cast (mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) this)
        · refine ⟨-((s : ℤ) / (c : ℤ)), ?_⟩
          have hq := h1 (-((s : ℤ) / (c : ℤ)))
          have hs_eq : (c : ℤ) * (-((s : ℤ) / (c : ℤ))) + (-1) = -(s : ℤ) := by linarith
          rw [hs_eq, neg_sq] at hq
          have : (a : ℤ) * (qExp1 M r (-((s : ℤ) / (c : ℤ))) : ℤ) = (a : ℤ) * (d : ℤ) := by
            have : ((s : ℤ)) ^ 2 = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hs2
            omega
          exact_mod_cast (mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) this)
      · left
        rcases hu₁ with rfl | rfl
        · refine ⟨-(((s : ℤ) / (c : ℤ)) + 1), ?_⟩
          have hq := h1 (-(((s : ℤ) / (c : ℤ)) + 1))
          have hs_eq : (c : ℤ) * (-(((s : ℤ) / (c : ℤ)) + 1)) + 1 = -(s : ℤ) := by
            have : (s : ℤ) = (c : ℤ) * ((s : ℤ) / (c : ℤ)) + ((c : ℤ) - 1) := by omega
            linarith
          rw [hs_eq, neg_sq] at hq
          have : (a : ℤ) * (qExp1 M r (-(((s : ℤ) / (c : ℤ)) + 1)) : ℤ) = (a : ℤ) * (d : ℤ) := by
            have : ((s : ℤ)) ^ 2 = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hs2
            omega
          exact_mod_cast (mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) this)
        · refine ⟨((s : ℤ) / (c : ℤ)) + 1, ?_⟩
          have hq := h1 (((s : ℤ) / (c : ℤ)) + 1)
          have hs_eq : (c : ℤ) * (((s : ℤ) / (c : ℤ)) + 1) + (-1) = (s : ℤ) := by
            have : (s : ℤ) = (c : ℤ) * ((s : ℤ) / (c : ℤ)) + ((c : ℤ) - 1) := by omega
            linarith
          rw [hs_eq] at hq
          have : (a : ℤ) * (qExp1 M r (((s : ℤ) / (c : ℤ)) + 1) : ℤ) = (a : ℤ) * (d : ℤ) := by
            have : ((s : ℤ)) ^ 2 = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hs2
            omega
          exact_mod_cast (mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) this)
      · right
        refine ⟨(s : ℤ) / (c : ℤ), ?_⟩
        have hq := h2 ((s : ℤ) / (c : ℤ))
        have hs_eq : (c : ℤ) * ((s : ℤ) / (c : ℤ)) + u₂ = (s : ℤ) := by omega
        rw [hs_eq] at hq
        have : (a : ℤ) * (qExp2 M r ((s : ℤ) / (c : ℤ)) : ℤ) = (a : ℤ) * (d : ℤ) := by
          have : ((s : ℤ)) ^ 2 = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hs2
          omega
        exact_mod_cast (mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) this)
      · right
        refine ⟨-(((s : ℤ) / (c : ℤ)) + 1), ?_⟩
        have hq := h2 (-(((s : ℤ) / (c : ℤ)) + 1))
        have hs_eq : (c : ℤ) * (-(((s : ℤ) / (c : ℤ)) + 1)) + u₂ = -(s : ℤ) := by
          have : (s : ℤ) = (c : ℤ) * ((s : ℤ) / (c : ℤ)) + ((c : ℤ) - u₂) := by omega
          linarith
        rw [hs_eq, neg_sq] at hq
        have : (a : ℤ) * (qExp2 M r (-(((s : ℤ) / (c : ℤ)) + 1)) : ℤ) = (a : ℤ) * (d : ℤ) := by
          have : ((s : ℤ)) ^ 2 = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hs2
          omega
        exact_mod_cast (mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) this)
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · refine ⟨((c : ℤ) * k + u₁).natAbs, ?_⟩
        have hq := h1 k
        have : (((((c : ℤ) * k + u₁).natAbs : ℕ) : ℤ)) ^ 2 = ((c : ℤ) * k + u₁) ^ 2 := by simp
        rw [← this] at hq
        have : a * qExp1 M r k + 1 = ((c : ℤ) * k + u₁).natAbs ^ 2 := by exact_mod_cast hq
        rw [sq] at this; exact this
      · refine ⟨((c : ℤ) * k + u₂).natAbs, ?_⟩
        have hq := h2 k
        have : (((((c : ℤ) * k + u₂).natAbs : ℕ) : ℤ)) ^ 2 = ((c : ℤ) * k + u₂) ^ 2 := by simp
        rw [← this] at hq
        have : a * qExp2 M r k + 1 = ((c : ℤ) * k + u₂).natAbs ^ 2 := by exact_mod_cast hq
        rw [sq] at this; exact this
  ext d
  classical
  rw [coeff_fSeries, qSum, PowerSeries.coeff_mk]
  have hS1 : (∑ k ∈ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2), if qExp1 M r k = d then (1 : ZMod 2) else 0) =
      if ∃ k : ℤ, qExp1 M r k = d then 1 else 0 := by
    by_cases h : ∃ k : ℤ, qExp1 M r k = d
    · rcases h with ⟨k₀, hk₀⟩
      have hmem : k₀ ∈ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2) := by
        have := qExp1_ge hr0 h4r k₀; rw [hk₀] at this; simp only [Finset.mem_Icc]; omega
      rw [if_pos ⟨k₀, hk₀⟩, Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne; rw [if_neg fun heq => hne (hinj1 (heq.trans hk₀.symm))]
      · intro hnm; exact absurd hmem hnm
    · rw [if_neg h]; refine Finset.sum_eq_zero fun k _ => if_neg fun heq => h ⟨k, heq⟩
  have hS2 : (∑ k ∈ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2), if qExp2 M r k = d then (1 : ZMod 2) else 0) =
      if ∃ k : ℤ, qExp2 M r k = d then 1 else 0 := by
    by_cases h : ∃ k : ℤ, qExp2 M r k = d
    · rcases h with ⟨k₀, hk₀⟩
      have hmem : k₀ ∈ Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2) := by
        have := qExp2_ge hr0 h4r k₀; rw [hk₀] at this; simp only [Finset.mem_Icc]; omega
      rw [if_pos ⟨k₀, hk₀⟩, Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne; rw [if_neg fun heq => hne (hinj2 (heq.trans hk₀.symm))]
      · intro hnm; exact absurd hmem hnm
    · rw [if_neg h]; refine Finset.sum_eq_zero fun k _ => if_neg fun heq => h ⟨k, heq⟩
  rw [hS1, hS2]
  simp only [hiff d]
  by_cases hA : ∃ k : ℤ, qExp1 M r k = d
  · have hA' : ∃ k : ℤ, qExp1 M r k = d := hA
    obtain ⟨k₁, hk₁⟩ := hA
    have hB : ¬ ∃ k : ℤ, qExp2 M r k = d := by rintro ⟨k₂, hk₂⟩; exact hdisj k₁ k₂ (hk₁.trans hk₂.symm)
    simp [hA', hB]
  · by_cases hB : ∃ k : ℤ, qExp2 M r k = d
    · simp [hA, hB]
    · simp [hA, hB]

-- Helper to identify fSeries a = prodOfPred (JPred M r) cleanly for the 6 J-series:
private lemma fSeries_eq_jPred_of_linear {a M r c : ℕ}
    (ha : 0 < a) (hr0 : 0 < r) (h2r : 2 * r < M)
    (_hc : 2 ≤ c)
    (h1 : ∀ t : ℤ, (a : ℤ) * (jExp M r t : ℤ) + 1 = ((c : ℤ) * t - 1) ^ 2)
    (hmod : ∀ s : ℕ, 0 < s → a ∣ (s ^ 2 - 1) → (s : ℤ) % c = 1 ∨ (s : ℤ) % c = (c : ℤ) - 1) :
    fSeries a = prodOfPred (JPred M r) := by
  refine fSeries_eq_jSum hr0 h2r fun d => ?_
  constructor
  · rintro ⟨s, hs⟩
    have hs2 : s ^ 2 = a * d + 1 := by rw [sq]; exact hs.symm
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | hp
      · simp at hs2
      · exact hp
    have hadvd : a ∣ s ^ 2 - 1 := ⟨d, by omega⟩
    have hdiv_mod : (s : ℤ) = (c : ℤ) * ((s : ℤ) / (c : ℤ)) + (s : ℤ) % (c : ℤ) := (Int.mul_ediv_add_emod _ _).symm
    rcases hmod s hs0 hadvd with h | h
    · refine ⟨-((s : ℤ) / (c : ℤ)), ?_⟩
      have hq := h1 (-((s : ℤ) / (c : ℤ)))
      have hs_eq : (c : ℤ) * (-((s : ℤ) / (c : ℤ))) - 1 = -(s : ℤ) := by linarith
      rw [hs_eq, neg_sq] at hq
      have : (a : ℤ) * (jExp M r (-((s : ℤ) / (c : ℤ))) : ℤ) = (a : ℤ) * (d : ℤ) := by
        have : ((s : ℤ)) ^ 2 = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hs2
        omega
      exact_mod_cast (mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) this)
    · refine ⟨((s : ℤ) / (c : ℤ)) + 1, ?_⟩
      have hq := h1 (((s : ℤ) / (c : ℤ)) + 1)
      have hs_eq : (c : ℤ) * (((s : ℤ) / (c : ℤ)) + 1) - 1 = (s : ℤ) := by
        have : (s : ℤ) = (c : ℤ) * ((s : ℤ) / (c : ℤ)) + ((c : ℤ) - 1) := by omega
        linarith
      rw [hs_eq] at hq
      have : (a : ℤ) * (jExp M r (((s : ℤ) / (c : ℤ)) + 1) : ℤ) = (a : ℤ) * (d : ℤ) := by
        have : ((s : ℤ)) ^ 2 = (a : ℤ) * (d : ℤ) + 1 := by exact_mod_cast hs2
        omega
      exact_mod_cast (mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) this)
  · rintro ⟨t, rfl⟩
    refine ⟨((c : ℤ) * t - 1).natAbs, ?_⟩
    have hq := h1 t
    have : (((((c : ℤ) * t - 1).natAbs : ℕ) : ℤ)) ^ 2 = ((c : ℤ) * t - 1) ^ 2 := by simp
    rw [← this] at hq
    have : a * jExp M r t + 1 = ((c : ℤ) * t - 1).natAbs ^ 2 := by exact_mod_cast hq
    rw [sq] at this; exact this

private lemma mod_sq_eq_one_of_dvd {a s : ℕ} (ha : 1 < a) (hs0 : 0 < s) (hs : a ∣ s ^ 2 - 1) :
    (s % a) ^ 2 % a = 1 := by
  rcases hs with ⟨d, hd⟩
  have hspos : 1 ≤ s ^ 2 := by nlinarith
  have hs2 : s ^ 2 = a * d + 1 := by omega
  have hmod : s ^ 2 % a = 1 := by
    rw [hs2, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  simpa [sq, Nat.mul_mod] using hmod

private lemma fSeries6_eq : fSeries 6 = prodOfPred (fun m => m % 4 = 0) := by
  have h1 : fSeries 6 = prodOfPred (JPred 12 4) := by
    refine fSeries_eq_jPred_of_linear (a := 6) (M := 12) (r := 4) (c := 6)
      (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · intro t
      rw [jExp_exact (by omega) (by omega) t]
      simp only [Nat.cast_ofNat]
      rw [show (12 : ℤ) * t * (t - 1) = 2 * (6 * t * (t - 1)) by ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    · intro s hs0 hs
      simp only [Nat.cast_ofNat]
      have h6 := mod_sq_eq_one_of_dvd (by omega : 1 < 6) hs0 hs
      have hlt : s % 6 < 6 := Nat.mod_lt s (by omega)
      have hcast : (s : ℤ) % 6 = ((s % 6 : ℕ) : ℤ) := by omega
      rw [hcast]
      have hdec : ∀ x : Fin 6, (x.val ^ 2) % 6 = 1 → x.val = 1 ∨ x.val = 5 := by decide
      have hv : s % 6 = 1 ∨ s % 6 = 5 := hdec ⟨s % 6, hlt⟩ h6
      rcases hv with h | h <;> rw [h] <;> simp
  rw [h1]
  exact prodOfPred_congr fun m _ => by simp only [JPred]; omega

private lemma fSeries8_eq : fSeries 8 = prodOfPred (JPred 4 1) := by
  refine fSeries_eq_jPred_of_linear (a := 8) (M := 4) (r := 1) (c := 4)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro t
    rw [jExp_exact (by omega) (by omega) t]
    simp only [Nat.cast_ofNat]
    rw [show (4 : ℤ) * t * (t - 1) = 2 * (2 * t * (t - 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h4 := mod_sq_eq_one_of_dvd (by omega : 1 < 4) hs0 (dvd_trans (by decide : 4 ∣ 8) hs)
    have hlt : s % 4 < 4 := Nat.mod_lt s (by omega)
    have hcast : (s : ℤ) % 4 = ((s % 4 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hdec : ∀ x : Fin 4, (x.val ^ 2) % 4 = 1 → x.val = 1 ∨ x.val = 3 := by decide
    have hv : s % 4 = 1 ∨ s % 4 = 3 := hdec ⟨s % 4, hlt⟩ h4
    rcases hv with h | h <;> rw [h] <;> simp

private lemma fSeries12_eq : fSeries 12 = prodOfPred (fun m => m % 2 = 0) := by
  have h1 : fSeries 12 = prodOfPred (JPred 6 2) := by
    refine fSeries_eq_jPred_of_linear (a := 12) (M := 6) (r := 2) (c := 6)
      (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · intro t
      rw [jExp_exact (by omega) (by omega) t]
      simp only [Nat.cast_ofNat]
      rw [show (6 : ℤ) * t * (t - 1) = 2 * (3 * t * (t - 1)) by ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    · intro s hs0 hs
      simp only [Nat.cast_ofNat]
      have h6 := mod_sq_eq_one_of_dvd (by omega : 1 < 6) hs0 (dvd_trans (by decide : 6 ∣ 12) hs)
      have hlt : s % 6 < 6 := Nat.mod_lt s (by omega)
      have hcast : (s : ℤ) % 6 = ((s % 6 : ℕ) : ℤ) := by omega
      rw [hcast]
      have hdec : ∀ x : Fin 6, (x.val ^ 2) % 6 = 1 → x.val = 1 ∨ x.val = 5 := by decide
      have hv : s % 6 = 1 ∨ s % 6 = 5 := hdec ⟨s % 6, hlt⟩ h6
      rcases hv with h | h <;> rw [h] <;> simp
  rw [h1]
  exact prodOfPred_congr fun m _ => by simp only [JPred]; omega

private lemma fSeries16_eq : fSeries 16 = prodOfPred (JPred 8 3) := by
  refine fSeries_eq_jPred_of_linear (a := 16) (M := 8) (r := 3) (c := 8)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro t
    rw [jExp_exact (by omega) (by omega) t]
    simp only [Nat.cast_ofNat]
    rw [show (8 : ℤ) * t * (t - 1) = 2 * (4 * t * (t - 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h16 := mod_sq_eq_one_of_dvd (by omega : 1 < 16) hs0 hs
    have hlt : s % 16 < 16 := Nat.mod_lt s (by omega)
    have hcast : (s : ℤ) % 8 = (((s % 16) % 8 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hdec : ∀ x : Fin 16, (x.val ^ 2) % 16 = 1 → x.val % 8 = 1 ∨ x.val % 8 = 7 := by decide
    have hv : (s % 16) % 8 = 1 ∨ (s % 16) % 8 = 7 := hdec ⟨s % 16, hlt⟩ h16
    rcases hv with h | h <;> rw [h] <;> simp

private lemma fSeries20_eq : fSeries 20 = prodOfPred (JPred 10 4) := by
  refine fSeries_eq_jPred_of_linear (a := 20) (M := 10) (r := 4) (c := 10)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro t
    rw [jExp_exact (by omega) (by omega) t]
    simp only [Nat.cast_ofNat]
    rw [show (10 : ℤ) * t * (t - 1) = 2 * (5 * t * (t - 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h20 := mod_sq_eq_one_of_dvd (by omega : 1 < 20) hs0 hs
    have hlt : s % 20 < 20 := Nat.mod_lt s (by omega)
    have hcast : (s : ℤ) % 10 = (((s % 20) % 10 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hdec : ∀ x : Fin 20, (x.val ^ 2) % 20 = 1 → x.val % 10 = 1 ∨ x.val % 10 = 9 := by decide
    have hv : (s % 20) % 10 = 1 ∨ (s % 20) % 10 = 9 := hdec ⟨s % 20, hlt⟩ h20
    rcases hv with h | h <;> rw [h] <;> simp

private lemma fSeries40_eq : fSeries 40 = prodOfPred (JPred 5 2) := by
  refine fSeries_eq_jPred_of_linear (a := 40) (M := 5) (r := 2) (c := 10)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro t
    rw [jExp_exact (by omega) (by omega) t]
    simp only [Nat.cast_ofNat]
    have hdiv : (2 : ℤ) ∣ (5 : ℤ) * t * (t - 1) := by
      rcases Int.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨5 * q * (2 * q - 1), by ring⟩
      · exact ⟨5 * (2 * q + 1) * q, by ring⟩
    rcases hdiv with ⟨q, hq⟩
    have : (5 : ℤ) * t * (t - 1) / 2 = q := by omega
    rw [this]; linear_combination -20 * hq
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h20 := mod_sq_eq_one_of_dvd (by omega : 1 < 20) hs0 (dvd_trans (by decide : 20 ∣ 40) hs)
    have hlt : s % 20 < 20 := Nat.mod_lt s (by omega)
    have hcast : (s : ℤ) % 10 = (((s % 20) % 10 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hdec : ∀ x : Fin 20, (x.val ^ 2) % 20 = 1 → x.val % 10 = 1 ∨ x.val % 10 = 9 := by decide
    have hv : (s % 20) % 10 = 1 ∨ (s % 20) % 10 = 9 := hdec ⟨s % 20, hlt⟩ h20
    rcases hv with h | h <;> rw [h] <;> simp

private lemma fSeries15_eq : fSeries 15 = prodOfPred (QPred 10 1) := by
  refine fSeries_eq_qSum (a := 15) (M := 10) (r := 1) (c := 15) (u₁ := 1) (u₂ := 4)
    (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) ?_ ?_ ?_
  · intro k
    rw [qExp1_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    rw [show (10 : ℤ) * k * (3 * k + 1) = 2 * (5 * k * (3 * k + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro k
    rw [qExp2_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    rw [show (10 : ℤ) * k * (3 * k + 1) = 2 * (5 * k * (3 * k + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h15 := mod_sq_eq_one_of_dvd (by omega : 1 < 15) hs0 hs
    have hlt : s % 15 < 15 := Nat.mod_lt s (by omega)
    have hcast : (s : ℤ) % 15 = ((s % 15 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hdec : ∀ x : Fin 15, (x.val ^ 2) % 15 = 1 →
        x.val = 1 ∨ x.val = 14 ∨ x.val = 4 ∨ x.val = 11 := by decide
    have hv : s % 15 = 1 ∨ s % 15 = 14 ∨ s % 15 = 4 ∨ s % 15 = 11 := hdec ⟨s % 15, hlt⟩ h15
    rcases hv with h | h | h | h <;> rw [h] <;> simp

private lemma fSeries21_eq : fSeries 21 = prodOfPred (QPred 14 3) := by
  refine fSeries_eq_qSum (a := 21) (M := 14) (r := 3) (c := 21) (u₁ := -1) (u₂ := 8)
    (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) ?_ ?_ ?_
  · intro k
    rw [qExp1_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    rw [show (14 : ℤ) * k * (3 * k + 1) = 2 * (7 * k * (3 * k + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro k
    rw [qExp2_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    rw [show (14 : ℤ) * k * (3 * k + 1) = 2 * (7 * k * (3 * k + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h21 := mod_sq_eq_one_of_dvd (by omega : 1 < 21) hs0 hs
    have hlt : s % 21 < 21 := Nat.mod_lt s (by omega)
    have hcast : (s : ℤ) % 21 = ((s % 21 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hdec : ∀ x : Fin 21, (x.val ^ 2) % 21 = 1 →
        x.val = 1 ∨ x.val = 20 ∨ x.val = 8 ∨ x.val = 13 := by decide
    have hv : s % 21 = 1 ∨ s % 21 = 20 ∨ s % 21 = 8 ∨ s % 21 = 13 := hdec ⟨s % 21, hlt⟩ h21
    rcases hv with h | h | h | h <;> rw [h] <;> simp

private lemma fSeries48_eq : fSeries 48 = prodOfPred (QPred 8 1) := by
  refine fSeries_eq_qSum (a := 48) (M := 8) (r := 1) (c := 24) (u₁ := 1) (u₂ := 7)
    (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) ?_ ?_ ?_
  · intro k
    rw [qExp1_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    rw [show (8 : ℤ) * k * (3 * k + 1) = 2 * (4 * k * (3 * k + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro k
    rw [qExp2_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    rw [show (8 : ℤ) * k * (3 * k + 1) = 2 * (4 * k * (3 * k + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h16 := mod_sq_eq_one_of_dvd (by omega : 1 < 16) hs0 (dvd_trans (by decide : 16 ∣ 48) hs)
    have h3 := mod_sq_eq_one_of_dvd (by omega : 1 < 3) hs0 (dvd_trans (by decide : 3 ∣ 48) hs)
    have hdec16 : ∀ x : Fin 16, (x.val ^ 2) % 16 = 1 → x.val % 8 = 1 ∨ x.val % 8 = 7 := by decide
    have hdec3 : ∀ x : Fin 3, (x.val ^ 2) % 3 = 1 → x.val = 1 ∨ x.val = 2 := by decide
    have hv8 : (s % 16) % 8 = 1 ∨ (s % 16) % 8 = 7 := hdec16 ⟨s % 16, Nat.mod_lt s (by omega)⟩ h16
    have hv3 : s % 3 = 1 ∨ s % 3 = 2 := hdec3 ⟨s % 3, Nat.mod_lt s (by omega)⟩ h3
    have hcast : (s : ℤ) % 24 = ((s % 24 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hmod24 : s % 24 = 1 ∨ s % 24 = 23 ∨ s % 24 = 7 ∨ s % 24 = 17 := by omega
    rcases hmod24 with h | h | h | h <;> rw [h] <;> simp

private lemma fSeries120_eq : fSeries 120 = prodOfPred (QPred 5 1) := by
  refine fSeries_eq_qSum (a := 120) (M := 5) (r := 1) (c := 30) (u₁ := -1) (u₂ := 11)
    (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) ?_ ?_ ?_
  · intro k
    rw [qExp1_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    have hdiv : (2 : ℤ) ∣ (5 : ℤ) * k * (3 * k + 1) := by
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨5 * q * (6 * q + 1), by ring⟩
      · exact ⟨5 * (2 * q + 1) * (3 * q + 2), by ring⟩
    rcases hdiv with ⟨q, hq⟩
    have : (5 : ℤ) * k * (3 * k + 1) / 2 = q := by omega
    rw [this]; linear_combination -60 * hq
  · intro k
    rw [qExp2_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    have hdiv : (2 : ℤ) ∣ (5 : ℤ) * k * (3 * k + 1) := by
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨5 * q * (6 * q + 1), by ring⟩
      · exact ⟨5 * (2 * q + 1) * (3 * q + 2), by ring⟩
    rcases hdiv with ⟨q, hq⟩
    have : (5 : ℤ) * k * (3 * k + 1) / 2 = q := by omega
    rw [this]; linear_combination -60 * hq
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h2 := mod_sq_eq_one_of_dvd (by omega : 1 < 2) hs0 (dvd_trans (by decide : 2 ∣ 120) hs)
    have h3 := mod_sq_eq_one_of_dvd (by omega : 1 < 3) hs0 (dvd_trans (by decide : 3 ∣ 120) hs)
    have h5 := mod_sq_eq_one_of_dvd (by omega : 1 < 5) hs0 (dvd_trans (by decide : 5 ∣ 120) hs)
    have hdec2 : ∀ x : Fin 2, (x.val ^ 2) % 2 = 1 → x.val = 1 := by decide
    have hdec3 : ∀ x : Fin 3, (x.val ^ 2) % 3 = 1 → x.val = 1 ∨ x.val = 2 := by decide
    have hdec5 : ∀ x : Fin 5, (x.val ^ 2) % 5 = 1 → x.val = 1 ∨ x.val = 4 := by decide
    have hv2 : s % 2 = 1 := hdec2 ⟨s % 2, Nat.mod_lt s (by omega)⟩ h2
    have hv3 : s % 3 = 1 ∨ s % 3 = 2 := hdec3 ⟨s % 3, Nat.mod_lt s (by omega)⟩ h3
    have hv5 : s % 5 = 1 ∨ s % 5 = 4 := hdec5 ⟨s % 5, Nat.mod_lt s (by omega)⟩ h5
    have hcast : (s : ℤ) % 30 = ((s % 30 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hmod30 : s % 30 = 1 ∨ s % 30 = 29 ∨ s % 30 = 11 ∨ s % 30 = 19 := by omega
    rcases hmod30 with h | h | h | h <;> rw [h] <;> simp

private lemma fSeries168_eq : fSeries 168 = prodOfPred (QPred 7 1) := by
  refine fSeries_eq_qSum (a := 168) (M := 7) (r := 1) (c := 42) (u₁ := 1) (u₂ := 13)
    (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) ?_ ?_ ?_
  · intro k
    rw [qExp1_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    have hdiv : (2 : ℤ) ∣ (7 : ℤ) * k * (3 * k + 1) := by
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨7 * q * (6 * q + 1), by ring⟩
      · exact ⟨7 * (2 * q + 1) * (3 * q + 2), by ring⟩
    rcases hdiv with ⟨q, hq⟩
    have : (7 : ℤ) * k * (3 * k + 1) / 2 = q := by omega
    rw [this]; linear_combination -84 * hq
  · intro k
    rw [qExp2_exact (by omega) (by omega) k]
    simp only [Nat.cast_ofNat]
    have hdiv : (2 : ℤ) ∣ (7 : ℤ) * k * (3 * k + 1) := by
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨7 * q * (6 * q + 1), by ring⟩
      · exact ⟨7 * (2 * q + 1) * (3 * q + 2), by ring⟩
    rcases hdiv with ⟨q, hq⟩
    have : (7 : ℤ) * k * (3 * k + 1) / 2 = q := by omega
    rw [this]; linear_combination -84 * hq
  · intro s hs0 hs
    simp only [Nat.cast_ofNat]
    have h2 := mod_sq_eq_one_of_dvd (by omega : 1 < 2) hs0 (dvd_trans (by decide : 2 ∣ 168) hs)
    have h3 := mod_sq_eq_one_of_dvd (by omega : 1 < 3) hs0 (dvd_trans (by decide : 3 ∣ 168) hs)
    have h7 := mod_sq_eq_one_of_dvd (by omega : 1 < 7) hs0 (dvd_trans (by decide : 7 ∣ 168) hs)
    have hdec2 : ∀ x : Fin 2, (x.val ^ 2) % 2 = 1 → x.val = 1 := by decide
    have hdec3 : ∀ x : Fin 3, (x.val ^ 2) % 3 = 1 → x.val = 1 ∨ x.val = 2 := by decide
    have hdec7 : ∀ x : Fin 7, (x.val ^ 2) % 7 = 1 → x.val = 1 ∨ x.val = 6 := by decide
    have hv2 : s % 2 = 1 := hdec2 ⟨s % 2, Nat.mod_lt s (by omega)⟩ h2
    have hv3 : s % 3 = 1 ∨ s % 3 = 2 := hdec3 ⟨s % 3, Nat.mod_lt s (by omega)⟩ h3
    have hv7 : s % 7 = 1 ∨ s % 7 = 6 := hdec7 ⟨s % 7, Nat.mod_lt s (by omega)⟩ h7
    have hcast : (s : ℤ) % 42 = ((s % 42 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hmod42 : s % 42 = 1 ∨ s % 42 = 41 ∨ s % 42 = 13 ∨ s % 42 = 29 := by omega
    rcases hmod42 with h | h | h | h <;> rw [h] <;> simp

/-! ### The 7 product identities via prodOfPred_mul -/

private lemma pair_12_24 : fSeries 12 = fSeries 24 * fSeries 24 := by
  rw [fSeries12_eq, fSeries24_eq_prodOfPred_all, prodOfPred_sq]
  exact prodOfPred_congr fun m _ => by simp [Nat.dvd_iff_mod_eq_zero]

private lemma pair_6_8 : fSeries 6 = fSeries 8 * fSeries 24 := by
  rw [fSeries6_eq, fSeries8_eq, fSeries24_eq_prodOfPred_all]
  rw [prodOfPred_mul, prodOfPred_mul]
  have h1 : prodOfPred (fun m =>
      (((JPred 4 1 m ∧ ¬ True) ∨ (¬ JPred 4 1 m ∧ True)) ∧ ¬ (2 ∣ m ∧ JPred 4 1 (m / 2) ∧ True)) ∨
      (¬ ((JPred 4 1 m ∧ ¬ True) ∨ (¬ JPred 4 1 m ∧ True)) ∧ (2 ∣ m ∧ JPred 4 1 (m / 2) ∧ True))) =
      prodOfPred (fun m => m % 8 = 0) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [JPred, Nat.dvd_iff_mod_eq_zero, not_true_eq_false, and_false, false_or, and_true]
    omega
  have h2 : prodOfPred (fun m =>
      2 ∣ m ∧
      ((JPred 4 1 (m / 2) ∧ ¬ True) ∨ (¬ JPred 4 1 (m / 2) ∧ True)) ∧
      (2 ∣ m / 2 ∧ JPred 4 1 (m / 2 / 2) ∧ True)) =
      prodOfPred (fun m => m % 16 = 4 ∨ m % 16 = 12) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [JPred, Nat.dvd_iff_mod_eq_zero, not_true_eq_false, and_false, false_or, and_true]
    omega
  rw [h1, h2, ← prodOfPred_disj_union]
  · exact prodOfPred_congr fun m _ => by omega
  · intro m _; omega

private lemma pair_8_12 : fSeries 8 = fSeries 12 * fSeries 24 := by
  have h6 : fSeries 6 = fSeries 12 * fSeries 12 := by
    rw [fSeries6_eq, fSeries12_eq, prodOfPred_sq]
    exact prodOfPred_congr fun m _ => by simp [Nat.dvd_iff_mod_eq_zero]; omega
  have heq : fSeries 8 * fSeries 24 = (fSeries 12 * fSeries 24) * fSeries 24 := by
    rw [← pair_6_8, h6, mul_assoc, ← pair_12_24]
  have hunit : IsUnit (fSeries 24) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fSeries_zero]
    exact isUnit_one
  exact hunit.mul_right_cancel heq

private lemma pair_15_40 : fSeries 15 = fSeries 40 * fSeries 24 := by
  rw [fSeries15_eq, fSeries40_eq, fSeries24_eq_prodOfPred_all]
  rw [prodOfPred_mul, prodOfPred_mul]
  have h1 : prodOfPred (fun m =>
      (((JPred 5 2 m ∧ ¬ True) ∨ (¬ JPred 5 2 m ∧ True)) ∧ ¬ (2 ∣ m ∧ JPred 5 2 (m / 2) ∧ True)) ∨
      (¬ ((JPred 5 2 m ∧ ¬ True) ∨ (¬ JPred 5 2 m ∧ True)) ∧ (2 ∣ m ∧ JPred 5 2 (m / 2) ∧ True))) =
      prodOfPred (fun m => JPred 10 1 m) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [JPred, Nat.dvd_iff_mod_eq_zero, not_true_eq_false, and_false, false_or, and_true]
    omega
  have h2 : prodOfPred (fun m =>
      2 ∣ m ∧
      ((JPred 5 2 (m / 2) ∧ ¬ True) ∨ (¬ JPred 5 2 (m / 2) ∧ True)) ∧
      (2 ∣ m / 2 ∧ JPred 5 2 (m / 2 / 2) ∧ True)) =
      prodOfPred (fun m => m % 20 = 8 ∨ m % 20 = 12) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [JPred, Nat.dvd_iff_mod_eq_zero, not_true_eq_false, and_false, false_or, and_true]
    omega
  rw [h1, h2, ← prodOfPred_disj_union]
  · exact prodOfPred_congr fun m _ => by simp only [QPred, JPred]
  · intro m _; simp only [JPred]; omega

private lemma pair_16_48 : fSeries 16 = fSeries 48 * fSeries 24 := by
  rw [fSeries16_eq, fSeries48_eq, fSeries24_eq_prodOfPred_all]
  have s1 : prodOfPred (QPred 8 1) * prodOfPred (fun _ => True) =
      prodOfPred (fun m => m % 16 = 2 ∨ m % 16 = 3 ∨ m % 16 = 4 ∨ m % 16 = 5 ∨
                           m % 16 = 11 ∨ m % 16 = 12 ∨ m % 16 = 13 ∨ m % 16 = 14) *
      prodOfPred (fun m => m % 32 = 0 ∨ m % 32 = 2 ∨ m % 32 = 12 ∨ m % 32 = 14 ∨
                           m % 32 = 16 ∨ m % 32 = 18 ∨ m % 32 = 20 ∨ m % 32 = 30) := by
    rw [prodOfPred_mul]
    congr 1
    · refine prodOfPred_congr fun m _ => ?_
      simp only [QPred, JPred, not_true_eq_false, and_false, false_or, and_true]; omega
    · refine prodOfPred_congr fun m _ => ?_
      simp only [QPred, JPred, Nat.dvd_iff_mod_eq_zero, and_true]; omega
  rw [s1, prodOfPred_mul]
  have s2a : prodOfPred (fun m =>
      ((m % 16 = 2 ∨ m % 16 = 3 ∨ m % 16 = 4 ∨ m % 16 = 5 ∨
        m % 16 = 11 ∨ m % 16 = 12 ∨ m % 16 = 13 ∨ m % 16 = 14) ∧
       ¬ (m % 32 = 0 ∨ m % 32 = 2 ∨ m % 32 = 12 ∨ m % 32 = 14 ∨
          m % 32 = 16 ∨ m % 32 = 18 ∨ m % 32 = 20 ∨ m % 32 = 30)) ∨
      (¬ (m % 16 = 2 ∨ m % 16 = 3 ∨ m % 16 = 4 ∨ m % 16 = 5 ∨
          m % 16 = 11 ∨ m % 16 = 12 ∨ m % 16 = 13 ∨ m % 16 = 14) ∧
       (m % 32 = 0 ∨ m % 32 = 2 ∨ m % 32 = 12 ∨ m % 32 = 14 ∨
        m % 32 = 16 ∨ m % 32 = 18 ∨ m % 32 = 20 ∨ m % 32 = 30))) =
      prodOfPred (fun m => m % 8 = 3 ∨ m % 8 = 5 ∨ m % 16 = 0 ∨ m % 32 = 4 ∨ m % 32 = 28) := by
    refine prodOfPred_congr fun m _ => ?_; omega
  have s2b : prodOfPred (fun m =>
      2 ∣ m ∧
      (m / 2 % 16 = 2 ∨ m / 2 % 16 = 3 ∨ m / 2 % 16 = 4 ∨ m / 2 % 16 = 5 ∨
       m / 2 % 16 = 11 ∨ m / 2 % 16 = 12 ∨ m / 2 % 16 = 13 ∨ m / 2 % 16 = 14) ∧
      (m / 2 % 32 = 0 ∨ m / 2 % 32 = 2 ∨ m / 2 % 32 = 12 ∨ m / 2 % 32 = 14 ∨
       m / 2 % 32 = 16 ∨ m / 2 % 32 = 18 ∨ m / 2 % 32 = 20 ∨ m / 2 % 32 = 30)) =
      prodOfPred (fun m => m % 32 = 4 ∨ m % 32 = 28 ∨ m % 64 = 24 ∨ m % 64 = 40) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  rw [s2a, s2b, prodOfPred_mul]
  have s3a : prodOfPred (fun m =>
      ((m % 8 = 3 ∨ m % 8 = 5 ∨ m % 16 = 0 ∨ m % 32 = 4 ∨ m % 32 = 28) ∧
       ¬ (m % 32 = 4 ∨ m % 32 = 28 ∨ m % 64 = 24 ∨ m % 64 = 40)) ∨
      (¬ (m % 8 = 3 ∨ m % 8 = 5 ∨ m % 16 = 0 ∨ m % 32 = 4 ∨ m % 32 = 28) ∧
       (m % 32 = 4 ∨ m % 32 = 28 ∨ m % 64 = 24 ∨ m % 64 = 40))) =
      prodOfPred (fun m => m % 8 = 3 ∨ m % 8 = 5 ∨ m % 16 = 0 ∨ m % 64 = 24 ∨ m % 64 = 40) := by
    refine prodOfPred_congr fun m _ => ?_; omega
  have s3b : prodOfPred (fun m =>
      2 ∣ m ∧
      (m / 2 % 8 = 3 ∨ m / 2 % 8 = 5 ∨ m / 2 % 16 = 0 ∨ m / 2 % 32 = 4 ∨ m / 2 % 32 = 28) ∧
      (m / 2 % 32 = 4 ∨ m / 2 % 32 = 28 ∨ m / 2 % 64 = 24 ∨ m / 2 % 64 = 40)) =
      prodOfPred (fun m => m % 64 = 8 ∨ m % 64 = 56) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  rw [s3a, s3b, ← prodOfPred_disj_union]
  · exact prodOfPred_congr fun m _ => by simp only [JPred]; omega
  · intro m _; omega

private lemma pair_20_120 : fSeries 20 = fSeries 120 * fSeries 24 := by
  rw [fSeries20_eq, fSeries120_eq, fSeries24_eq_prodOfPred_all]
  have s1 : prodOfPred (QPred 5 1) * prodOfPred (fun _ => True) =
      prodOfPred (fun m => m % 10 = 2 ∨ m % 10 = 8) *
      prodOfPred (fun m => m % 20 = 0 ∨ m % 20 = 2 ∨ m % 20 = 6 ∨ m % 20 = 8 ∨
                           m % 20 = 10 ∨ m % 20 = 12 ∨ m % 20 = 14 ∨ m % 20 = 18) := by
    rw [prodOfPred_mul]
    congr 1
    · refine prodOfPred_congr fun m _ => ?_
      simp only [QPred, JPred, not_true_eq_false, and_false, false_or, and_true]; omega
    · refine prodOfPred_congr fun m _ => ?_
      simp only [QPred, JPred, Nat.dvd_iff_mod_eq_zero, and_true]; omega
  rw [s1, prodOfPred_mul]
  have s2a : prodOfPred (fun m =>
      ((m % 10 = 2 ∨ m % 10 = 8) ∧
       ¬ (m % 20 = 0 ∨ m % 20 = 2 ∨ m % 20 = 6 ∨ m % 20 = 8 ∨
          m % 20 = 10 ∨ m % 20 = 12 ∨ m % 20 = 14 ∨ m % 20 = 18)) ∨
      (¬ (m % 10 = 2 ∨ m % 10 = 8) ∧
       (m % 20 = 0 ∨ m % 20 = 2 ∨ m % 20 = 6 ∨ m % 20 = 8 ∨
        m % 20 = 10 ∨ m % 20 = 12 ∨ m % 20 = 14 ∨ m % 20 = 18))) =
      prodOfPred (fun m => m % 20 = 0 ∨ m % 20 = 6 ∨ m % 20 = 10 ∨ m % 20 = 14) := by
    refine prodOfPred_congr fun m _ => ?_; omega
  have s2b : prodOfPred (fun m =>
      2 ∣ m ∧
      (m / 2 % 10 = 2 ∨ m / 2 % 10 = 8) ∧
      (m / 2 % 20 = 0 ∨ m / 2 % 20 = 2 ∨ m / 2 % 20 = 6 ∨ m / 2 % 20 = 8 ∨
       m / 2 % 20 = 10 ∨ m / 2 % 20 = 12 ∨ m / 2 % 20 = 14 ∨ m / 2 % 20 = 18)) =
      prodOfPred (fun m => m % 20 = 4 ∨ m % 20 = 16) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  rw [s2a, s2b, ← prodOfPred_disj_union]
  · exact prodOfPred_congr fun m _ => by simp only [JPred]; omega
  · intro m _; omega

private lemma pair_21_168 : fSeries 21 = fSeries 168 * fSeries 24 := by
  rw [fSeries21_eq, fSeries168_eq, fSeries24_eq_prodOfPred_all]
  have s1 : prodOfPred (QPred 7 1) * prodOfPred (fun _ => True) =
      prodOfPred (fun m => m % 14 = 2 ∨ m % 14 = 3 ∨ m % 14 = 4 ∨
                           m % 14 = 10 ∨ m % 14 = 11 ∨ m % 14 = 12) *
      prodOfPred (fun m => m % 28 = 0 ∨ m % 28 = 2 ∨ m % 28 = 10 ∨ m % 28 = 12 ∨
                           m % 28 = 14 ∨ m % 28 = 16 ∨ m % 28 = 18 ∨ m % 28 = 26) := by
    rw [prodOfPred_mul]
    congr 1
    · refine prodOfPred_congr fun m _ => ?_
      simp only [QPred, JPred, not_true_eq_false, and_false, false_or, and_true]; omega
    · refine prodOfPred_congr fun m _ => ?_
      simp only [QPred, JPred, Nat.dvd_iff_mod_eq_zero, and_true]; omega
  rw [s1, prodOfPred_mul]
  have s2a : prodOfPred (fun m =>
      ((m % 14 = 2 ∨ m % 14 = 3 ∨ m % 14 = 4 ∨ m % 14 = 10 ∨ m % 14 = 11 ∨ m % 14 = 12) ∧
       ¬ (m % 28 = 0 ∨ m % 28 = 2 ∨ m % 28 = 10 ∨ m % 28 = 12 ∨
          m % 28 = 14 ∨ m % 28 = 16 ∨ m % 28 = 18 ∨ m % 28 = 26)) ∨
      (¬ (m % 14 = 2 ∨ m % 14 = 3 ∨ m % 14 = 4 ∨ m % 14 = 10 ∨ m % 14 = 11 ∨ m % 14 = 12) ∧
       (m % 28 = 0 ∨ m % 28 = 2 ∨ m % 28 = 10 ∨ m % 28 = 12 ∨
        m % 28 = 14 ∨ m % 28 = 16 ∨ m % 28 = 18 ∨ m % 28 = 26))) =
      prodOfPred (fun m => m % 14 = 0 ∨ m % 14 = 3 ∨ m % 14 = 11 ∨ m % 28 = 4 ∨ m % 28 = 24) := by
    refine prodOfPred_congr fun m _ => ?_; omega
  have s2b : prodOfPred (fun m =>
      2 ∣ m ∧
      (m / 2 % 14 = 2 ∨ m / 2 % 14 = 3 ∨ m / 2 % 14 = 4 ∨ m / 2 % 14 = 10 ∨ m / 2 % 14 = 11 ∨ m / 2 % 14 = 12) ∧
      (m / 2 % 28 = 0 ∨ m / 2 % 28 = 2 ∨ m / 2 % 28 = 10 ∨ m / 2 % 28 = 12 ∨
       m / 2 % 28 = 14 ∨ m / 2 % 28 = 16 ∨ m / 2 % 28 = 18 ∨ m / 2 % 28 = 26)) =
      prodOfPred (fun m => m % 28 = 4 ∨ m % 28 = 24 ∨ m % 56 = 20 ∨ m % 56 = 36) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  rw [s2a, s2b, prodOfPred_mul]
  have s3a : prodOfPred (fun m =>
      ((m % 14 = 0 ∨ m % 14 = 3 ∨ m % 14 = 11 ∨ m % 28 = 4 ∨ m % 28 = 24) ∧
       ¬ (m % 28 = 4 ∨ m % 28 = 24 ∨ m % 56 = 20 ∨ m % 56 = 36)) ∨
      (¬ (m % 14 = 0 ∨ m % 14 = 3 ∨ m % 14 = 11 ∨ m % 28 = 4 ∨ m % 28 = 24) ∧
       (m % 28 = 4 ∨ m % 28 = 24 ∨ m % 56 = 20 ∨ m % 56 = 36))) =
      prodOfPred (fun m => m % 14 = 0 ∨ m % 14 = 3 ∨ m % 14 = 11 ∨ m % 56 = 20 ∨ m % 56 = 36) := by
    refine prodOfPred_congr fun m _ => ?_; omega
  have s3b : prodOfPred (fun m =>
      2 ∣ m ∧
      (m / 2 % 14 = 0 ∨ m / 2 % 14 = 3 ∨ m / 2 % 14 = 11 ∨ m / 2 % 28 = 4 ∨ m / 2 % 28 = 24) ∧
      (m / 2 % 28 = 4 ∨ m / 2 % 28 = 24 ∨ m / 2 % 56 = 20 ∨ m / 2 % 56 = 36)) =
      prodOfPred (fun m => m % 56 = 8 ∨ m % 56 = 48) := by
    refine prodOfPred_congr fun m _ => ?_
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  rw [s3a, s3b, ← prodOfPred_disj_union]
  · exact prodOfPred_congr fun m _ => by simp only [QPred, JPred]; omega
  · intro m _; omega

private lemma not_isSquare_of_between {n k : ℕ} (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) :
    ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hlt : k < r := by nlinarith
  have hgt : r < k + 1 := by nlinarith
  omega

theorem main_proof :
    ∀ a b : ℕ, 0 < a → 0 < b →
      (ParityIdentity a b ↔
        (a, b) ∈ ({(6, 8), (8, 12), (12, 24), (15, 40), (16, 48), (20, 120), (21, 168)} :
          Finset (ℕ × ℕ))) := by
  intro a b ha hb
  constructor
  · intro hpar
    have hser := (parityIdentity_iff_series a b).mp hpar
    have hharm := forward_harmonic_eq ha hb hser
    have ha_lt : a < 24 := by nlinarith
    have hb_eq : (24 - a) * b = 24 * a := by
      zify [le_of_lt ha_lt]
      have : (a : ℤ) * ((b : ℤ) + 24) = 24 * (b : ℤ) := by exact_mod_cast hharm
      linarith
    interval_cases a
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · have : b = 8 := by omega
      subst this; decide
    · exfalso; omega
    · have : b = 12 := by omega
      subst this; decide
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · have : b = 24 := by omega
      subst this; decide
    · exfalso; omega
    · exfalso; omega
    · have : b = 40 := by omega
      subst this; decide
    · have : b = 48 := by omega
      subst this; decide
    · exfalso; omega
    · have : b = 72 := by omega
      subst this
      exfalso
      exact not_parityIdentity_of_n1_fail
        (not_isSquare_of_between (k := 4) (by norm_num) (by norm_num))
        (not_isSquare_of_between (k := 8) (by norm_num) (by norm_num)) hpar
    · exfalso; omega
    · have : b = 120 := by omega
      subst this; decide
    · have : b = 168 := by omega
      subst this; decide
    · have : b = 264 := by omega
      subst this
      exfalso
      exact not_parityIdentity_of_n1_fail
        (not_isSquare_of_between (k := 4) (by norm_num) (by norm_num))
        (not_isSquare_of_between (k := 16) (by norm_num) (by norm_num)) hpar
    · have : b = 552 := by omega
      subst this
      exfalso
      exact not_parityIdentity_of_n1_fail
        (not_isSquare_of_between (k := 4) (by norm_num) (by norm_num))
        (not_isSquare_of_between (k := 23) (by norm_num) (by norm_num)) hpar
  · intro hmem
    rw [parityIdentity_iff_series]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact pair_6_8
    · exact pair_8_12
    · exact pair_12_24
    · exact pair_15_40
    · exact pair_16_48
    · exact pair_20_120
    · exact pair_21_168

end OMA.S_oeis_a328537.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a328537.main :=
  OMA.S_oeis_a328537.Proof.main_proof

