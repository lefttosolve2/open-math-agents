import OMAStatements.S_mo_446886
import Mathlib

open scoped BigOperators Topology
open Complex Filter Metric Set

namespace Mo446886

private lemma centralBinom_succ (m : ℕ) :
    Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) = (2 * m + 2) * Nat.choose (2 * m + 1) m :=
    (Nat.add_one_mul_choose_eq (2 * m + 1) m).symm
  have h2 : Nat.choose (2 * m + 1) m * (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m := by
    have h := (Nat.add_one_mul_choose_eq (2 * m) m).symm
    have hs : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      simpa [show m + (m + 1) = 2 * m + 1 by omega] using (@Nat.choose_symm_add m (m + 1)).symm
    rwa [hs] at h
  have h3 : Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) * (m + 1) =
      2 * (2 * m + 1) * Nat.choose (2 * m) m * (m + 1) := by
    calc Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) * (m + 1)
        = (2 * m + 2) * (Nat.choose (2 * m + 1) m * (m + 1)) := by
            simpa [Nat.mul_add, mul_assoc] using congrArg (· * (m + 1)) h1
      _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [h2]
      _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m * (m + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h3

private lemma choose_add_right_succ (k j : ℕ) :
    Nat.choose (k + j + 1) k * (j + 1) = (k + j + 1) * Nat.choose (k + j) k := by
  have h1 : Nat.choose (k + j + 1) (j + 1) * (j + 1) = (k + j + 1) * Nat.choose (k + j) j :=
    (Nat.add_one_mul_choose_eq (k + j) j).symm
  have hs1 : Nat.choose (k + j + 1) k = Nat.choose (k + j + 1) (j + 1) := by
    simpa [Nat.add_assoc] using @Nat.choose_symm_add k (j + 1)
  have hs2 : Nat.choose (k + j) k = Nat.choose (k + j) j := @Nat.choose_symm_add k j
  rw [hs1, hs2]; exact h1

/-- Exact identity expressing the central-binomial ratio in terms of `Ring.choose (-k - 1/2) j`. -/
private lemma half_binom_coeff (k j : ℕ) :
    Ring.choose (-(k : ℂ) - 1 / 2) j * (-4 : ℂ) ^ j =
      ((Nat.choose (2 * (k + j)) (k + j) : ℂ) * (Nat.choose (k + j) k : ℂ)) /
        (Nat.choose (2 * k) k : ℂ) := by
  have hck : (Nat.choose (2 * k) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  induction j with
  | zero =>
      simp [hck]
  | succ j ih =>
      have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have hmj1 : ((k + j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + j)
      have hring : Ring.choose (-(k : ℂ) - 1 / 2) (j + 1) * ((j : ℂ) + 1) =
          Ring.choose (-(k : ℂ) - 1 / 2) j * (-(k : ℂ) - 1 / 2 - (j : ℂ)) := by
        have hfac : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-(k : ℂ) - 1 / 2) (j + 1)
        have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-(k : ℂ) - 1 / 2) j
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, h2, Nat.factorial_succ,
          nsmul_eq_mul, nsmul_eq_mul] at h1
        push_cast at h1
        apply mul_right_cancel₀ hfac
        linear_combination -h1
      have hcb : (Nat.choose (2 * (k + j + 1)) (k + j + 1) : ℂ) * ((k + j + 1 : ℕ) : ℂ) =
          2 * (2 * ((k + j : ℕ) : ℂ) + 1) * (Nat.choose (2 * (k + j)) (k + j) : ℂ) := by
        exact_mod_cast centralBinom_succ (k + j)
      have hcr : (Nat.choose (k + j + 1) k : ℂ) * ((j : ℂ) + 1) =
          ((k + j + 1 : ℕ) : ℂ) * (Nat.choose (k + j) k : ℂ) := by
        exact_mod_cast choose_add_right_succ k j
      apply mul_right_cancel₀ hj1
      apply mul_right_cancel₀ hmj1
      calc Ring.choose (-(k : ℂ) - 1 / 2) (j + 1) * (-4 : ℂ) ^ (j + 1) * ((j : ℂ) + 1) *
              ((k + j + 1 : ℕ) : ℂ)
          = (Ring.choose (-(k : ℂ) - 1 / 2) (j + 1) * ((j : ℂ) + 1)) *
              ((-4 : ℂ) ^ j * (-4 : ℂ)) * ((k + j + 1 : ℕ) : ℂ) := by ring
        _ = (Ring.choose (-(k : ℂ) - 1 / 2) j * (-4 : ℂ) ^ j) *
              ((-(k : ℂ) - 1 / 2 - (j : ℂ)) * (-4 : ℂ)) * ((k + j + 1 : ℕ) : ℂ) := by
            rw [hring]; ring
        _ = ((Nat.choose (2 * (k + j)) (k + j) : ℂ) * (Nat.choose (k + j) k : ℂ)) /
              (Nat.choose (2 * k) k : ℂ) *
              (2 * (2 * ((k + j : ℕ) : ℂ) + 1)) * ((k + j + 1 : ℕ) : ℂ) := by
            rw [ih]; push_cast; ring
        _ = ((2 * (2 * ((k + j : ℕ) : ℂ) + 1) * (Nat.choose (2 * (k + j)) (k + j) : ℂ)) *
              (((k + j + 1 : ℕ) : ℂ) * (Nat.choose (k + j) k : ℂ))) /
              (Nat.choose (2 * k) k : ℂ) := by ring
        _ = ((Nat.choose (2 * (k + (j + 1))) (k + (j + 1)) : ℂ) *
              (Nat.choose (k + (j + 1)) k : ℂ)) / (Nat.choose (2 * k) k : ℂ) *
              ((j : ℂ) + 1) * ((k + j + 1 : ℕ) : ℂ) := by
            rw [← hcb, ← hcr, show k + (j + 1) = k + j + 1 by omega]; ring

/-- Elementary dominance bound for the central-binomial ratio. -/
private lemma half_binom_bound (k j : ℕ) :
    (Nat.choose (2 * (k + j)) (k + j) : ℝ) * (Nat.choose (k + j) k : ℝ) /
        (Nat.choose (2 * k) k : ℝ) ≤ 4 ^ j * (Nat.choose (k + j) j : ℝ) := by
  have hck : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_iff₀ hck]
  suffices h : Nat.choose (2 * (k + j)) (k + j) * Nat.choose (k + j) k ≤
      4 ^ j * Nat.choose (k + j) j * Nat.choose (2 * k) k by exact_mod_cast h
  induction j with
  | zero => simp
  | succ j ih =>
      have hcb := centralBinom_succ (k + j)
      have hcr := choose_add_right_succ k j
      have hcj := Nat.add_one_mul_choose_eq (k + j) j
      have hstep :
          Nat.choose (2 * (k + j + 1)) (k + j + 1) * Nat.choose (k + j + 1) k *
              (j + 1) * (k + j + 1) ≤
            4 ^ (j + 1) * Nat.choose (k + j + 1) (j + 1) * Nat.choose (2 * k) k *
              (j + 1) * (k + j + 1) := by
        calc Nat.choose (2 * (k + j + 1)) (k + j + 1) * Nat.choose (k + j + 1) k *
                (j + 1) * (k + j + 1)
            = (Nat.choose (2 * (k + j + 1)) (k + j + 1) * (k + j + 1)) *
                (Nat.choose (k + j + 1) k * (j + 1)) := by ring
          _ = 2 * (2 * (k + j) + 1) * (k + j + 1) *
                (Nat.choose (2 * (k + j)) (k + j) * Nat.choose (k + j) k) := by
              rw [hcb, hcr]; ring
          _ ≤ 2 * (2 * (k + j) + 1) * (k + j + 1) *
                (4 ^ j * Nat.choose (k + j) j * Nat.choose (2 * k) k) :=
              Nat.mul_le_mul_left _ ih
          _ ≤ 4 * (k + j + 1) * (k + j + 1) *
                (4 ^ j * Nat.choose (k + j) j * Nat.choose (2 * k) k) := by
              apply Nat.mul_le_mul_right
              apply Nat.mul_le_mul_right
              omega
          _ = 4 ^ (j + 1) * ((k + j + 1) * Nat.choose (k + j) j) *
                Nat.choose (2 * k) k * (k + j + 1) := by ring
          _ = 4 ^ (j + 1) * (Nat.choose (k + j + 1) (j + 1) * (j + 1)) *
                Nat.choose (2 * k) k * (k + j + 1) := by rw [hcj]
          _ = 4 ^ (j + 1) * Nat.choose (k + j + 1) (j + 1) * Nat.choose (2 * k) k *
                (j + 1) * (k + j + 1) := by ring
      have h1 := Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos (k + j))
      simpa [Nat.add_assoc] using Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos j)

/-- Negative-integer binomial series on `[0, 1)`. -/
private lemma hasSum_choose_mul_pow (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun j : ℕ => (Nat.choose (k + j) j : ℝ) * q ^ j) ((1 - q)⁻¹ ^ (k + 1)) := by
  induction k with
  | zero =>
      simpa using hasSum_geometric_of_lt_one hq0 hq1
  | succ k ih =>
      have hg : HasSum (fun j : ℕ => q ^ j) (1 - q)⁻¹ := hasSum_geometric_of_lt_one hq0 hq1
      let a : ℕ → ℝ := fun j => (Nat.choose (k + j) j : ℝ) * q ^ j
      let b : ℕ → ℝ := fun j => q ^ j
      have ha : Summable (fun j : ℕ => ‖a j‖) :=
        ih.summable.congr fun j => by
          rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 j))]
      have hb : Summable (fun j : ℕ => ‖b j‖) :=
        hg.summable.congr fun j => by rw [Real.norm_of_nonneg (pow_nonneg hq0 j)]
      have hsc : Summable (fun m : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, a ij.1 * b ij.2) :=
        summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm ha hb)
      have htc : (∑' m : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, a ij.1 * b ij.2) =
          (1 - q)⁻¹ ^ (k + 1) * (1 - q)⁻¹ := by
        rw [← ih.tsum_eq, ← hg.tsum_eq,
          tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
      have hmul : HasSum (fun m : ℕ => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, a ij.1 * b ij.2)
          ((1 - q)⁻¹ ^ (k + 1) * (1 - q)⁻¹) := htc ▸ hsc.hasSum
      have hcoef : ∀ m : ℕ,
          (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, a ij.1 * b ij.2) =
            (Nat.choose (k + 1 + m) m : ℝ) * q ^ m := by
        intro m
        have hsum : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, a ij.1 * b ij.2) =
            (∑ i ∈ Finset.range (m + 1), (Nat.choose (k + i) i : ℝ)) * q ^ m := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j),
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          dsimp only [a, b]
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le him]
        rw [hsum]; clear hsum; congr 1
        norm_cast
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]
            have h1 : Nat.choose (k + 1 + m) m = Nat.choose (k + 1 + m) (k + 1) :=
              (@Nat.choose_symm_add (k + 1) m).symm
            have h2 : Nat.choose (k + (m + 1)) (m + 1) = Nat.choose (k + 1 + m) k := by
              rw [show k + (m + 1) = k + (m + 1) from rfl, ← @Nat.choose_symm_add k (m + 1)]
              congr 1; omega
            have h3 : Nat.choose (k + 1 + (m + 1)) (m + 1) =
                Nat.choose (k + 1 + m + 1) (k + 1) := by
              rw [← @Nat.choose_symm_add (k + 1) (m + 1), ← Nat.add_assoc (k + 1) m 1]
            rw [h1, h2, h3, add_comm]
            exact (Nat.choose_succ_succ (k + 1 + m) k).symm
      simpa only [hcoef, pow_succ] using hmul

/-- Negative half-integer binomial series on the open unit disk in `ℂ`. -/
private lemma hasSum_half_binom (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ =>
      ((Nat.choose (2 * (k + j)) (k + j) : ℂ) * (Nat.choose (k + j) k : ℂ)) /
        (Nat.choose (2 * k) k : ℂ) * (z / 4) ^ j)
      ((1 - z) ^ (-(1 / 2 : ℂ)) * ((1 - z)⁻¹) ^ k) := by
  have hp := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(k : ℂ) - 1 / 2)
  have hmem : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hz
  have hs : HasSum (fun j : ℕ => Ring.choose (-(k : ℂ) - 1 / 2) j * (-z) ^ j)
      ((1 - z) ^ (-(k : ℂ) - 1 / 2)) := by
    simpa [binomialSeries, sub_eq_add_neg, smul_eq_mul, mul_comm] using hp.hasSum hmem
  have hterm : ∀ j : ℕ,
      Ring.choose (-(k : ℂ) - 1 / 2) j * (-z) ^ j =
        ((Nat.choose (2 * (k + j)) (k + j) : ℂ) * (Nat.choose (k + j) k : ℂ)) /
          (Nat.choose (2 * k) k : ℂ) * (z / 4) ^ j := by
    intro j
    rw [← half_binom_coeff k j, mul_assoc, ← mul_pow]
    congr 2; ring
  have hre : 0 < (1 - z).re := by
    have : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [sub_re, one_re]; linarith
  have hne : 1 - z ≠ 0 := by intro h; rw [h, zero_re] at hre; linarith
  have hval : (1 - z) ^ (-(k : ℂ) - 1 / 2) = (1 - z) ^ (-(1 / 2 : ℂ)) * ((1 - z)⁻¹) ^ k := by
    rw [show (-(k : ℂ) - 1 / 2) = -(1 / 2 : ℂ) + ((-(k : ℤ) : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ hne, Complex.cpow_intCast, zpow_neg, zpow_natCast, inv_pow]
  rw [← hval]
  exact hs.congr_fun fun j => (hterm j).symm

/-- Weighted summability `∑ n, n * a_n * r^n` strictly inside the convergence disk. -/
private lemma summable_mul_nat_of_lt {a : ℕ → ℝ} {R r : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hr0 : 0 ≤ r) (hrR : r < R) (hs : Summable (fun n : ℕ => a n * R ^ n)) :
    Summable (fun n : ℕ => (n : ℝ) * a n * r ^ n) := by
  have hR0 : 0 < R := lt_of_le_of_lt hr0 hrR
  have hq0 : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hq1 : r / R < 1 := (div_lt_one hR0).mpr hrR
  have hgeom : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (r / R) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0])
  have htend : Tendsto (fun n : ℕ => (n : ℝ) * (r / R) ^ n) atTop (𝓝 0) := by
    simpa using hgeom.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha _)) (pow_nonneg hr0 _))
    (fun k => ?_) ((summable_nat_add_iff N).mpr hs)
  have hk : (↑(k + N) : ℝ) * (r / R) ^ (k + N) ≤ 1 := by
    have := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))] at this
    exact this.le
  have hpow : r ^ (k + N) = (r / R) ^ (k + N) * R ^ (k + N) := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR0.ne')]
  rw [hpow]
  calc (↑(k + N) : ℝ) * a (k + N) * ((r / R) ^ (k + N) * R ^ (k + N))
      = ((↑(k + N) : ℝ) * (r / R) ^ (k + N)) * (a (k + N) * R ^ (k + N)) := by ring
    _ ≤ 1 * (a (k + N) * R ^ (k + N)) :=
        mul_le_mul_of_nonneg_right hk (mul_nonneg (ha _) (pow_nonneg hR0.le _))
    _ = a (k + N) * R ^ (k + N) := one_mul _

/-- Holomorphicity and term-by-term derivative of a convergent power series on `ball 0 R`. -/
private lemma hasDerivAt_powerSeries {c : ℕ → ℂ} {R : ℝ}
    (hs : Summable (fun m : ℕ => ‖c m‖ * R ^ m)) {x : ℂ} (hx : ‖x‖ < R) :
    HasDerivAt (fun z : ℂ => ∑' m : ℕ, c m * z ^ m)
      (∑' m : ℕ, (m : ℂ) * c m * x ^ (m - 1)) x := by
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg x) hx
  set ρ : ℝ := (‖x‖ + R) / 2
  have hxρ : ‖x‖ < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg x) hxρ
  have hsρ : Summable (fun m : ℕ => ‖c m‖ * ρ ^ m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _))
      (fun m => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hρ0.le hρR.le m) (norm_nonneg _)) hs
  have hunif : TendstoUniformlyOn
      (fun N (z : ℂ) => ∑ m ∈ Finset.range N, c m * z ^ m)
      (fun z : ℂ => ∑' m : ℕ, c m * z ^ m) atTop (Metric.ball 0 ρ) :=
    tendstoUniformlyOn_tsum_nat hsρ fun m z hz => by
      rw [mem_ball_zero_iff] at hz
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le m) (norm_nonneg _)
  have hloc := hunif.tendstoLocallyUniformlyOn
  have hdiff_part : ∀ᶠ N in atTop,
      DifferentiableOn ℂ (fun z : ℂ => ∑ m ∈ Finset.range N, c m * z ^ m) (Metric.ball 0 ρ) :=
    Eventually.of_forall fun N => by fun_prop
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => ∑' m : ℕ, c m * z ^ m) (Metric.ball 0 ρ) :=
    hloc.differentiableOn hdiff_part isOpen_ball
  have hxmem : x ∈ Metric.ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr hxρ
  have hd_tend : Tendsto
      (fun N => deriv (fun z : ℂ => ∑ m ∈ Finset.range N, c m * z ^ m) x)
      atTop (𝓝 (deriv (fun z : ℂ => ∑' m : ℕ, c m * z ^ m) x)) :=
    (hloc.deriv hdiff_part isOpen_ball).tendsto_at hxmem
  have hd_part : ∀ N : ℕ,
      deriv (fun z : ℂ => ∑ m ∈ Finset.range N, c m * z ^ m) x =
        ∑ m ∈ Finset.range N, (m : ℂ) * c m * x ^ (m - 1) := by
    intro N
    have hd : HasDerivAt (fun z : ℂ => ∑ m ∈ Finset.range N, c m * z ^ m)
        (∑ m ∈ Finset.range N, (m : ℂ) * c m * x ^ (m - 1)) x := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      rcases m with _ | m
      · simpa using hasDerivAt_const x (c 0)
      · have hp := (hasDerivAt_pow (m + 1) x).const_mul (c (m + 1))
        have he : c (m + 1) * (((m + 1 : ℕ) : ℂ) * x ^ (m + 1 - 1)) =
            ((m + 1 : ℕ) : ℂ) * c (m + 1) * x ^ (m + 1 - 1) := by ring
        rwa [he] at hp
    exact hd.deriv
  have hsd : Summable (fun m : ℕ => (m : ℂ) * c m * x ^ (m - 1)) := by
    refine Summable.of_norm ?_
    have h1 := summable_mul_nat_of_lt (fun m => norm_nonneg (c m)) hρ0.le hρR hs
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (h1.mul_left ρ⁻¹)
    rcases m with _ | m
    · simp
    · simp only [norm_mul, Complex.norm_natCast, norm_pow, Nat.add_sub_cancel]
      calc (↑(m + 1) : ℝ) * ‖c (m + 1)‖ * ‖x‖ ^ m
          ≤ (↑(m + 1) : ℝ) * ‖c (m + 1)‖ * ρ ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hxρ.le m)
              (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        _ = ρ⁻¹ * ((↑(m + 1) : ℝ) * ‖c (m + 1)‖ * ρ ^ (m + 1)) := by
            rw [pow_succ]; field_simp
  have hderiv_eq : deriv (fun z : ℂ => ∑' m : ℕ, c m * z ^ m) x =
      ∑' m : ℕ, (m : ℂ) * c m * x ^ (m - 1) := by
    simp_rw [hd_part] at hd_tend
    exact tendsto_nhds_unique hd_tend hsd.hasSum.tendsto_sum_nat
  rw [← hderiv_eq]
  exact (hdiff.differentiableAt (isOpen_ball.mem_nhds hxmem)).hasDerivAt

private lemma differentiableOn_powerSeries {c : ℕ → ℂ} {R : ℝ}
    (hs : Summable (fun m : ℕ => ‖c m‖ * R ^ m)) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' m : ℕ, c m * z ^ m) (Metric.ball 0 R) :=
  fun _ hz => (hasDerivAt_powerSeries hs (mem_ball_zero_iff.mp hz)).differentiableAt
    |>.differentiableWithinAt

private lemma mul_deriv_powerSeries {c : ℕ → ℂ} {R : ℝ}
    (hs : Summable (fun m : ℕ => ‖c m‖ * R ^ m)) {x : ℂ} (hx : ‖x‖ < R) :
    x * deriv (fun z : ℂ => ∑' m : ℕ, c m * z ^ m) x =
      ∑' m : ℕ, (m : ℂ) * c m * x ^ m := by
  rw [(hasDerivAt_powerSeries hs hx).deriv, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; ring

private lemma differentiableOn_mul_deriv_powerSeries {c : ℕ → ℂ} {R : ℝ}
    (hs : Summable (fun m : ℕ => ‖c m‖ * R ^ m)) :
    DifferentiableOn ℂ (fun z : ℂ => z * deriv (fun w : ℂ => ∑' m : ℕ, c m * w ^ m) z)
      (Metric.ball 0 R) := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  set ρ : ℝ := (‖x‖ + R) / 2
  have hxρ : ‖x‖ < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg x) hxρ.le
  have hs1 : Summable (fun m : ℕ => ‖(m : ℂ) * c m‖ * ρ ^ m) := by
    simpa only [norm_mul, Complex.norm_natCast] using
      summable_mul_nat_of_lt (fun m => norm_nonneg (c m)) hρ0 hρR hs
  have hd : DifferentiableAt ℂ (fun z : ℂ => ∑' m : ℕ, ((m : ℂ) * c m) * z ^ m) x :=
    (hasDerivAt_powerSeries hs1 hxρ).differentiableAt
  have heq : (fun z : ℂ => ∑' m : ℕ, ((m : ℂ) * c m) * z ^ m) =ᶠ[𝓝 x]
      (fun z : ℂ => z * deriv (fun w : ℂ => ∑' m : ℕ, c m * w ^ m) z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with z hz
    exact (mul_deriv_powerSeries hs (mem_ball_zero_iff.mp hz)).symm
  exact (hd.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- Fundamental local generating-function identity for Method 2 near the origin. -/
private lemma piezas_genfun_local {p : ℕ} (hp : 0 < p) (r : ℝ) (s₁ : ℕ → ℝ)
    {R₁ ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρp : ρ₁ ^ p = R₁)
    (hs₁ : Summable (fun n : ℕ => |s₁ n| * R₁ ^ n))
    {x : ℂ} (hx1 : 4 * |r| * ‖x‖ ≤ 1 / 2) (hx2 : 2 * ‖x‖ ≤ ρ₁) :
    (∑' m : ℕ, (OMA.S_mo_446886.piezasSeq s₁ p r m : ℂ) * x ^ m) =
      (1 - 4 * (r : ℂ) * x) ^ (-(1 / 2 : ℂ)) *
        ∑' n : ℕ, (s₁ n : ℂ) * (x / (1 - 4 * (r : ℂ) * x)) ^ (p * n) := by
  let term : ℕ × ℕ → ℂ := fun q =>
    (s₁ q.1 : ℂ) *
      (((Nat.choose (2 * (p * q.1 + q.2)) (p * q.1 + q.2) : ℂ) *
        (Nat.choose (p * q.1 + q.2) (p * q.1) : ℂ)) /
        (Nat.choose (2 * (p * q.1)) (p * q.1) : ℂ)) *
      (r : ℂ) ^ q.2 * x ^ (p * q.1 + q.2)
  set q : ℝ := 4 * |r| * ‖x‖
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hratio : ‖x‖ / (1 - q) ≤ ρ₁ := by
    rw [div_le_iff₀ h1q]
    have : 1 / 2 ≤ 1 - q := by linarith
    calc ‖x‖ = 2 * ‖x‖ * (1 / 2) := by ring
      _ ≤ ρ₁ * (1 / 2) := mul_le_mul_of_nonneg_right hx2 (by positivity)
      _ ≤ ρ₁ * (1 - q) := mul_le_mul_of_nonneg_left this hρ₁.le
  have hnorm_le : ∀ n j : ℕ,
      ‖term (n, j)‖ ≤ |s₁ n| * ‖x‖ ^ (p * n) * ((Nat.choose (p * n + j) j : ℝ) * q ^ j) := by
    intro n j
    have hb := half_binom_bound (p * n) j
    have hrat_norm :
        ‖(((Nat.choose (2 * (p * n + j)) (p * n + j) : ℂ) *
            (Nat.choose (p * n + j) (p * n) : ℂ)) /
            (Nat.choose (2 * (p * n)) (p * n) : ℂ))‖ =
          (Nat.choose (2 * (p * n + j)) (p * n + j) : ℝ) *
            (Nat.choose (p * n + j) (p * n) : ℝ) /
            (Nat.choose (2 * (p * n)) (p * n) : ℝ) := by
      simp only [norm_div, norm_mul, Complex.norm_natCast]
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hrat_norm,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_add]
    calc |s₁ n| * ((Nat.choose (2 * (p * n + j)) (p * n + j) : ℝ) *
            (Nat.choose (p * n + j) (p * n) : ℝ) /
            (Nat.choose (2 * (p * n)) (p * n) : ℝ)) * |r| ^ j *
            (‖x‖ ^ (p * n) * ‖x‖ ^ j)
        ≤ |s₁ n| * (4 ^ j * (Nat.choose (p * n + j) j : ℝ)) * |r| ^ j *
            (‖x‖ ^ (p * n) * ‖x‖ ^ j) := by gcongr
      _ = |s₁ n| * ‖x‖ ^ (p * n) * ((Nat.choose (p * n + j) j : ℝ) * q ^ j) := by
          dsimp [q]; rw [mul_pow, mul_pow]; ring
  have hsum_norm : Summable (fun ij : ℕ × ℕ => ‖term ij‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => ?_, ?_⟩
    · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hnorm_le n)
        ((hasSum_choose_mul_pow (p * n) hq0 hq1).summable.mul_left _)
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (hs₁.mul_left (1 - q)⁻¹)
      have h1 : (∑' j : ℕ, ‖term (n, j)‖) ≤
          |s₁ n| * ‖x‖ ^ (p * n) * ((1 - q)⁻¹ ^ (p * n + 1)) := by
        calc (∑' j : ℕ, ‖term (n, j)‖)
            ≤ ∑' j : ℕ, |s₁ n| * ‖x‖ ^ (p * n) * ((Nat.choose (p * n + j) j : ℝ) * q ^ j) :=
              Summable.tsum_le_tsum (hnorm_le n)
                (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hnorm_le n)
                  ((hasSum_choose_mul_pow (p * n) hq0 hq1).summable.mul_left _))
                ((hasSum_choose_mul_pow (p * n) hq0 hq1).summable.mul_left _)
          _ = |s₁ n| * ‖x‖ ^ (p * n) * ((1 - q)⁻¹ ^ (p * n + 1)) := by
              rw [tsum_mul_left, (hasSum_choose_mul_pow (p * n) hq0 hq1).tsum_eq]
      refine h1.trans ?_
      have h2 : (‖x‖ / (1 - q)) ^ (p * n) ≤ R₁ ^ n := by
        rw [pow_mul, ← hρp]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) hratio p) n
      calc |s₁ n| * ‖x‖ ^ (p * n) * ((1 - q)⁻¹ ^ (p * n + 1))
          = (1 - q)⁻¹ * (|s₁ n| * (‖x‖ / (1 - q)) ^ (p * n)) := by
              rw [pow_succ, div_eq_mul_inv, mul_pow]; ring
        _ ≤ (1 - q)⁻¹ * (|s₁ n| * R₁ ^ n) := by gcongr
  have hsum : Summable term := Summable.of_norm hsum_norm
  -- Regroup by m = p * n + j to get the LHS power series.
  have hLHS_eq : (∑' m : ℕ, (OMA.S_mo_446886.piezasSeq s₁ p r m : ℂ) * x ^ m) =
      ∑' ij : ℕ × ℕ, term ij := by
    rw [← (hsum.hasSum.tsum_fiberwise (fun ij : ℕ × ℕ => p * ij.1 + ij.2)).tsum_eq]
    refine tsum_congr fun m => ?_
    let S : Finset (ℕ × ℕ) :=
      ((Finset.range (m + 1)).filter (fun n => p * n ≤ m)).image (fun n => (n, m - p * n))
    have hfin : ∀ ij : ℕ × ℕ, p * ij.1 + ij.2 = m ↔ ij ∈ S := by
      intro ⟨n, j⟩
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro h
        have : 1 * n ≤ p * n := Nat.mul_le_mul_right n hp
        exact ⟨n, ⟨by omega, by omega⟩, rfl, by omega⟩
      · rintro ⟨_, ⟨_, _⟩, rfl, rfl⟩; omega
    let g : ℕ × ℕ → ℕ := fun ij => p * ij.1 + ij.2
    let _ : Fintype (g ⁻¹' {m}) := Fintype.ofFinset S fun ij => (hfin ij).symm
    change (OMA.S_mo_446886.piezasSeq s₁ p r m : ℂ) * x ^ m = ∑' ij : g ⁻¹' {m}, term ij.1
    rw [tsum_fintype]
    have h1 : (∑ ij : g ⁻¹' {m}, term ij.1) = ∑ ij ∈ S, term ij := by
      refine Finset.sum_bij (fun a _ => a.1) (fun a _ => (hfin a.1).mp a.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, (hfin b).mpr hb⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [h1, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    simp only [OMA.S_mo_446886.piezasSeq, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_inv]
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (m + 1)) (fun n => p * n ≤ m)]
    have hzero : (∑ n ∈ (Finset.range (m + 1)).filter (fun n => ¬p * n ≤ m),
        (Nat.choose (2 * m) m : ℂ) *
          (((r : ℂ) ^ (m - p * n) * (Nat.choose m (p * n) : ℂ) *
            ((Nat.choose (2 * p * n) (p * n) : ℂ))⁻¹ * (s₁ n : ℂ)) * x ^ m)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hgt : m < p * n := Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : p * n ≤ m := (Finset.mem_filter.mp hn).2
    dsimp only [term]
    rw [Nat.add_sub_of_le hle, mul_assoc 2 p n, div_eq_mul_inv]
    ring
  -- Sum over j first, then n, to obtain the RHS.
  have hz : ‖4 * (r : ℂ) * x‖ < 1 := by
    have : ‖4 * (r : ℂ) * x‖ = q := by
      simp only [q, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hRHS : (∑' ij : ℕ × ℕ, term ij) =
      (1 - 4 * (r : ℂ) * x) ^ (-(1 / 2 : ℂ)) *
        ∑' n : ℕ, (s₁ n : ℂ) * (x / (1 - 4 * (r : ℂ) * x)) ^ (p * n) := by
    rw [hsum.tsum_prod' fun n => hsum.comp_injective (Prod.mk_right_injective n)]
    have dinner : ∀ n : ℕ, (∑' j : ℕ, term (n, j)) =
        (1 - 4 * (r : ℂ) * x) ^ (-(1 / 2 : ℂ)) *
          ((s₁ n : ℂ) * (x / (1 - 4 * (r : ℂ) * x)) ^ (p * n)) := by
      intro n
      have hb := (hasSum_half_binom (p * n) hz).mul_left ((s₁ n : ℂ) * x ^ (p * n))
      have hcongr : ∀ j : ℕ,
          term (n, j) = (s₁ n : ℂ) * x ^ (p * n) *
            (((Nat.choose (2 * (p * n + j)) (p * n + j) : ℂ) *
              (Nat.choose (p * n + j) (p * n) : ℂ)) /
              (Nat.choose (2 * (p * n)) (p * n) : ℂ) * ((4 * (r : ℂ) * x) / 4) ^ j) := by
        intro j
        dsimp only [term]
        rw [show (4 * (r : ℂ) * x) / 4 = (r : ℂ) * x by ring, mul_pow, pow_add]
        ring
      simp_rw [hcongr]
      rw [hb.tsum_eq, show x / (1 - 4 * (r : ℂ) * x) = x * (1 - 4 * (r : ℂ) * x)⁻¹ from
        div_eq_mul_inv _ _, mul_pow]
      ring
    simp_rw [dinner, tsum_mul_left]
  rw [hLHS_eq, hRHS]

/-- Complement of two strictly disjoint closed disks in `ℂ` is preconnected. -/
private lemma isPreconnected_compl_two_disks {r₁ r₂ c : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hc : r₁ + r₂ < c) :
    IsPreconnected ({v : ℂ | r₁ < ‖v‖} ∩ {v : ℂ | r₂ < ‖v - (c : ℂ)‖}) := by
  set W : Set ℂ := {v : ℂ | r₁ < ‖v‖} ∩ {v : ℂ | r₂ < ‖v - (c : ℂ)‖}
  have hc0 : 0 < c := by linarith
  have hmem_of_im_gt : ∀ z : ℂ, max r₁ r₂ < z.im → z ∈ W := by
    intro z hz
    have h1 : r₁ < z.im := lt_of_le_of_lt (le_max_left _ _) hz
    have h2 : r₂ < z.im := lt_of_le_of_lt (le_max_right _ _) hz
    refine ⟨lt_of_lt_of_le h1 (le_trans (le_abs_self _) (Complex.abs_im_le_norm z)), ?_⟩
    have him : (z - (c : ℂ)).im = z.im := by simp
    exact lt_of_lt_of_le h2 (him ▸ le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
  have hmem_of_im_lt : ∀ z : ℂ, z.im < -max r₁ r₂ → z ∈ W := by
    intro z hz
    have hneg_im : z.im < 0 := by linarith [le_max_left r₁ r₂]
    have h1 : r₁ < |z.im| := by rw [abs_of_neg hneg_im]; linarith [le_max_left r₁ r₂]
    have h2 : r₂ < |z.im| := by rw [abs_of_neg hneg_im]; linarith [le_max_right r₁ r₂]
    refine ⟨lt_of_lt_of_le h1 (Complex.abs_im_le_norm z), ?_⟩
    have him : (z - (c : ℂ)).im = z.im := by simp
    exact lt_of_lt_of_le h2 (him ▸ Complex.abs_im_le_norm _)
  have hmem_left : ∀ y : ℝ, ((-(r₁ + 1) : ℝ) : ℂ) + (y : ℂ) * I ∈ W := by
    intro y
    have hre1 : (((-(r₁ + 1) : ℝ) : ℂ) + (y : ℂ) * I).re = -(r₁ + 1) := by simp
    have hre2 : (((-(r₁ + 1) : ℝ) : ℂ) + (y : ℂ) * I - (c : ℂ)).re = -(r₁ + 1 + c) := by
      simp; ring
    refine ⟨?_, ?_⟩
    · calc r₁ < |-(r₁ + 1)| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
        _ = |(((-(r₁ + 1) : ℝ) : ℂ) + (y : ℂ) * I).re| := by rw [hre1]
        _ ≤ ‖((-(r₁ + 1) : ℝ) : ℂ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
    · calc r₂ < |-(r₁ + 1 + c)| := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
        _ = |(((-(r₁ + 1) : ℝ) : ℂ) + (y : ℂ) * I - (c : ℂ)).re| := by rw [hre2]
        _ ≤ ‖((-(r₁ + 1) : ℝ) : ℂ) + (y : ℂ) * I - (c : ℂ)‖ := Complex.abs_re_le_norm _
  set M : ℝ := max r₁ r₂ + 1
  have hM : max r₁ r₂ < M := by dsimp [M]; linarith
  have hbase : ((M : ℂ) * I) ∈ W := hmem_of_im_gt _ (by simpa using hM)
  have hseg : ∀ a b : ℂ, (∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ W) →
      JoinedIn W a b := by
    intro a b h
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => h t t.2⟩
  have hjoin : ∀ v ∈ W, JoinedIn W v ((M : ℂ) * I) := by
    intro v hv
    by_cases him : 0 ≤ v.im
    · set v₁ : ℂ := v + (M : ℂ) * I
      have j1 : JoinedIn W v v₁ := hseg v v₁ fun t ht => by
        have hpt : (1 - (t : ℂ)) * v + (t : ℂ) * v₁ = v + ((t * M : ℝ) : ℂ) * I := by
          dsimp [v₁]; push_cast; ring
        rw [hpt]
        have htM : 0 ≤ t * M := mul_nonneg ht.1 (by linarith [le_max_left r₁ r₂])
        have hn1 : ‖v‖ ≤ ‖v + ((t * M : ℝ) : ℂ) * I‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
            ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
          simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im]
          nlinarith
        have hn2 : ‖v - (c : ℂ)‖ ≤ ‖v + ((t * M : ℝ) : ℂ) * I - (c : ℂ)‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
            ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
          simp only [sub_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, sub_im, add_im, mul_im, sub_zero]
          nlinarith
        exact ⟨lt_of_lt_of_le hv.1 hn1, lt_of_lt_of_le hv.2 hn2⟩
      have j2 : JoinedIn W v₁ ((M : ℂ) * I) := hseg v₁ ((M : ℂ) * I) fun t ht =>
        hmem_of_im_gt _ (by
          have : ((1 - (t : ℂ)) * v₁ + (t : ℂ) * ((M : ℂ) * I)).im = (1 - t) * v.im + M := by
            dsimp [v₁]; simp; ring
          rw [this]; nlinarith [ht.1, ht.2])
      exact j1.trans j2
    · rw [not_le] at him
      set v₁ : ℂ := v - (M : ℂ) * I
      set v₂ : ℂ := ((-(r₁ + 1) : ℝ) : ℂ) + ((-M : ℝ) : ℂ) * I
      set v₃ : ℂ := ((-(r₁ + 1) : ℝ) : ℂ) + (M : ℂ) * I
      have j1 : JoinedIn W v v₁ := hseg v v₁ fun t ht => by
        have hpt : (1 - (t : ℂ)) * v + (t : ℂ) * v₁ = v - ((t * M : ℝ) : ℂ) * I := by
          dsimp [v₁]; push_cast; ring
        rw [hpt]
        have htM : 0 ≤ t * M := mul_nonneg ht.1 (by linarith [le_max_left r₁ r₂])
        have hn1 : ‖v‖ ≤ ‖v - ((t * M : ℝ) : ℂ) * I‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
            ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
          simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, sub_zero, sub_im, mul_im, add_zero]
          nlinarith
        have hn2 : ‖v - (c : ℂ)‖ ≤ ‖v - ((t * M : ℝ) : ℂ) * I - (c : ℂ)‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
            ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
          simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, sub_zero, sub_im, mul_im, add_zero]
          nlinarith
        exact ⟨lt_of_lt_of_le hv.1 hn1, lt_of_lt_of_le hv.2 hn2⟩
      have j2 : JoinedIn W v₁ v₂ := hseg v₁ v₂ fun t ht =>
        hmem_of_im_lt _ (by
          have : ((1 - (t : ℂ)) * v₁ + (t : ℂ) * v₂).im = (1 - t) * v.im - M := by
            dsimp [v₁, v₂]; simp; ring
          rw [this]; nlinarith [ht.1, ht.2])
      have j3 : JoinedIn W v₂ v₃ := hseg v₂ v₃ fun t _ => by
        have : (1 - (t : ℂ)) * v₂ + (t : ℂ) * v₃ =
            ((-(r₁ + 1) : ℝ) : ℂ) + (((2 * t - 1) * M : ℝ) : ℂ) * I := by
          dsimp [v₂, v₃]; push_cast; ring
        rw [this]; exact hmem_left _
      have j4 : JoinedIn W v₃ ((M : ℂ) * I) := hseg v₃ ((M : ℂ) * I) fun t _ =>
        hmem_of_im_gt _ (by
          have : ((1 - (t : ℂ)) * v₃ + (t : ℂ) * ((M : ℂ) * I)).im = M := by
            dsimp [v₃]; simp; ring
          rw [this]; exact hM)
      exact ((j1.trans j2).trans j3).trans j4
  exact (show IsPathConnected W from ⟨(M : ℂ) * I, hbase, fun {v} hv => (hjoin v hv).symm⟩)
    |>.isConnected.isPreconnected

/-- Liouville rigidity on the Riemann sphere: if `w > 0` and `w + 4 * r < 0`, no nonzero sequence
can have both `1 / w^p` and `1 / (w + 4 * r)` strictly inside the two radii of convergence. -/
private lemma eq_zero_of_neg_denom {p : ℕ} (hp : 0 < p) {r w R₁ ρ₁ R₂ : ℝ}
    (hw : 0 < w) (hneg : w + 4 * r < 0) (hρ₁ : 1 / w < ρ₁) (hρp : ρ₁ ^ p = R₁)
    (hR₂ : |1 / (w + 4 * r)| < R₂) {s₁ : ℕ → ℝ}
    (hs₁ : Summable (fun n : ℕ => |s₁ n| * R₁ ^ n))
    (hs₂ : Summable (fun m : ℕ => |OMA.S_mo_446886.piezasSeq s₁ p r m| * R₂ ^ m)) :
    ∀ n : ℕ, s₁ n = 0 := by
  have hρ₁0 : 0 < ρ₁ := lt_trans (one_div_pos.mpr hw) hρ₁
  have hR₂0 : 0 < R₂ := lt_of_le_of_lt (abs_nonneg _) hR₂
  set c : ℝ := -4 * r
  have hc_pos : 0 < c := by dsimp [c]; linarith
  set r₁ : ℝ := ρ₁⁻¹
  set r₂ : ℝ := R₂⁻¹
  have hr₁0 : 0 < r₁ := inv_pos.mpr hρ₁0
  have hr₂0 : 0 < r₂ := inv_pos.mpr hR₂0
  have hr₁w : r₁ < w := by
    dsimp [r₁]; rw [one_div] at hρ₁; exact inv_strictAnti₀ (inv_pos.mpr hw) hρ₁ |> fun h => by
      simpa using h
  have hr₂w : r₂ < -(w + 4 * r) := by
    have habs : |1 / (w + 4 * r)| = (-(w + 4 * r))⁻¹ := by
      rw [one_div, abs_inv, abs_of_neg hneg]
    rw [habs] at hR₂
    have := inv_strictAnti₀ (inv_pos.mpr (neg_pos.mpr hneg)) hR₂
    simpa [r₂] using this
  have hsum_lt : r₁ + r₂ < c := by dsimp [c]; linarith
  -- Holomorphic generating functions F and G.
  let F : ℂ → ℂ := fun u => ∑' n : ℕ, (s₁ n : ℂ) * u ^ (p * n)
  let G : ℂ → ℂ := fun x => ∑' m : ℕ, (OMA.S_mo_446886.piezasSeq s₁ p r m : ℂ) * x ^ m
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 ρ₁) := by
    have hFp : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * z ^ n)
        (Metric.ball 0 R₁) :=
      differentiableOn_powerSeries (by simpa using hs₁)
    have hcomp : DifferentiableOn ℂ ((fun z : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * z ^ n) ∘
        fun u : ℂ => u ^ p) (Metric.ball 0 ρ₁) :=
      hFp.comp (differentiableOn_id.pow p) fun u hu => by
        rw [mem_ball_zero_iff] at hu ⊢
        rw [norm_pow, ← hρp]
        exact pow_lt_pow_left₀ hu (norm_nonneg u) hp.ne'
    exact hcomp.congr fun u _ => by simp [F, Function.comp, pow_mul]
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R₂) :=
    differentiableOn_powerSeries (by simpa using hs₂)
  set U₁ : Set ℂ := {v : ℂ | r₁ < ‖v‖}
  set U₂ : Set ℂ := {v : ℂ | r₂ < ‖v - (c : ℂ)‖}
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const continuous_norm
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const (by fun_prop)
  let K₁ : ℂ → ℂ := fun v => ((v - (c : ℂ)) / v) * (F v⁻¹) ^ 2
  let K₂ : ℂ → ℂ := fun v => (G (v - (c : ℂ))⁻¹) ^ 2
  have hK₁_diff : DifferentiableOn ℂ K₁ U₁ := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => by simp [U₁, h, hr₁0.not_gt] at hv
    have hinv : v⁻¹ ∈ Metric.ball (0 : ℂ) ρ₁ := by
      rw [mem_ball_zero_iff, norm_inv]
      have := inv_strictAnti₀ hr₁0 hv
      simpa [r₁] using this
    have hF1 : DifferentiableAt ℂ (fun z => F z⁻¹) v :=
      (hF_diff.differentiableAt (isOpen_ball.mem_nhds hinv)).comp v (differentiableAt_inv hv0)
    have hrat : DifferentiableAt ℂ (fun z => (z - (c : ℂ)) / z) v :=
      ((differentiableAt_id.sub (differentiableAt_const _)).div differentiableAt_id hv0)
    exact (hrat.mul (hF1.pow 2)).differentiableWithinAt
  have hK₂_diff : DifferentiableOn ℂ K₂ U₂ := by
    intro v hv
    have hvc : v - (c : ℂ) ≠ 0 := fun h => by simp [U₂, h, hr₂0.not_gt] at hv
    have hinv : (v - (c : ℂ))⁻¹ ∈ Metric.ball (0 : ℂ) R₂ := by
      rw [mem_ball_zero_iff, norm_inv]
      have := inv_strictAnti₀ hr₂0 hv
      simpa [r₂] using this
    have hsub : DifferentiableAt ℂ (fun z : ℂ => (z - (c : ℂ))⁻¹) v :=
      (differentiableAt_id.sub (differentiableAt_const _)).inv hvc
    exact ((hG_diff.differentiableAt (isOpen_ball.mem_nhds hinv)).comp v hsub |>.pow 2)
      |>.differentiableWithinAt
  -- Match K₁ and K₂ at large ‖v‖, hence on all of U₁ ∩ U₂.
  set M₀ : ℝ := max (max r₁ (r₂ + c)) (max (8 * |r| + c) (2 / ρ₁ + c)) + 1
  have hmatch : ∀ v : ℂ, M₀ < ‖v‖ → K₁ v = K₂ v := by
    intro v hv
    have hv_sub : M₀ - c < ‖v - (c : ℂ)‖ := by
      have h1 : ‖v‖ - ‖(c : ℂ)‖ ≤ ‖v - (c : ℂ)‖ := norm_sub_norm_le v (c : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos] at h1
      linarith
    have h1 : 8 * |r| < ‖v - (c : ℂ)‖ := by
      have : 8 * |r| + c ≤ max (max r₁ (r₂ + c)) (max (8 * |r| + c) (2 / ρ₁ + c)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have h2 : 2 / ρ₁ < ‖v - (c : ℂ)‖ := by
      have : 2 / ρ₁ + c ≤ max (max r₁ (r₂ + c)) (max (8 * |r| + c) (2 / ρ₁ + c)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hvc_pos : 0 < ‖v - (c : ℂ)‖ := lt_of_le_of_lt (by positivity) h1
    have hvc0 : v - (c : ℂ) ≠ 0 := norm_ne_zero_iff.mp hvc_pos.ne'
    have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (lt_trans (by linarith [hr₁0, le_trans (le_max_left r₁ (r₂ + c)) (le_max_left _ (max (8 * |r| + c) (2 / ρ₁ + c)))]) hv).ne'
    set x : ℂ := (v - (c : ℂ))⁻¹
    have hx1 : 4 * |r| * ‖x‖ ≤ 1 / 2 := by
      dsimp [x]; rw [norm_inv]
      rw [show 4 * |r| * ‖v - (c : ℂ)‖⁻¹ = (4 * |r|) / ‖v - (c : ℂ)‖ from rfl,
        div_le_iff₀ hvc_pos]
      linarith
    have hx2 : 2 * ‖x‖ ≤ ρ₁ := by
      dsimp [x]; rw [norm_inv,
        show 2 * ‖v - (c : ℂ)‖⁻¹ = 2 / ‖v - (c : ℂ)‖ from rfl, div_le_iff₀ hvc_pos]
      rw [div_lt_iff₀ hρ₁0] at h2
      linarith [mul_comm ρ₁ ‖v - (c : ℂ)‖]
    have hgf := piezas_genfun_local hp r s₁ hρ₁0 hρp hs₁ hx1 hx2
    have h4rx : 1 - 4 * (r : ℂ) * x = v / (v - (c : ℂ)) := by
      have hrc : (c : ℂ) = -4 * (r : ℂ) := by dsimp [c]; push_cast; ring
      dsimp [x]; field_simp [hvc0]; rw [hrc]; ring
    have hux : x / (1 - 4 * (r : ℂ) * x) = v⁻¹ := by
      rw [h4rx]; dsimp [x]; field_simp [hvc0, hv0]
    have hne1 : 1 - 4 * (r : ℂ) * x ≠ 0 := by rw [h4rx]; exact div_ne_zero hv0 hvc0
    have hsq : ((1 - 4 * (r : ℂ) * x) ^ (-(1 / 2 : ℂ))) ^ 2 = (1 - 4 * (r : ℂ) * x)⁻¹ := by
      rw [sq, ← Complex.cpow_add _ _ hne1, show (-(1 / 2 : ℂ)) + -(1 / 2 : ℂ) = (-1 : ℤ) by
        push_cast; ring, Complex.cpow_intCast, zpow_neg_one]
    dsimp only [K₁, K₂, G, F]
    change ((v - (c : ℂ)) / v) * (F v⁻¹) ^ 2 = (G x) ^ 2
    have hgf' : G x = (1 - 4 * (r : ℂ) * x) ^ (-(1 / 2 : ℂ)) * F v⁻¹ := by
      simpa [G, F, hux] using hgf
    rw [hgf', mul_pow, hsq, h4rx, inv_div]
  set v₀ : ℂ := ((M₀ + 1 : ℝ) : ℂ)
  have hv₀_norm : ‖v₀‖ = M₀ + 1 := by
    have hM₀ : 0 < M₀ := by
      have : r₁ ≤ max (max r₁ (r₂ + c)) (max (8 * |r| + c) (2 / ρ₁ + c)) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    dsimp [v₀]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hv₀_mem : v₀ ∈ U₁ ∩ U₂ := by
    have h1 : r₁ ≤ max (max r₁ (r₂ + c)) (max (8 * |r| + c) (2 / ρ₁ + c)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : r₂ + c ≤ max (max r₁ (r₂ + c)) (max (8 * |r| + c) (2 / ρ₁ + c)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨by change r₁ < ‖v₀‖; rw [hv₀_norm]; linarith, ?_⟩
    change r₂ < ‖v₀ - (c : ℂ)‖
    have hsub := norm_sub_norm_le v₀ (c : ℂ)
    rw [hv₀_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos] at hsub
    linarith
  have hopen12 : IsOpen (U₁ ∩ U₂) := hU₁_open.inter hU₂_open
  have heq12 : EqOn K₁ K₂ (U₁ ∩ U₂) :=
    (hK₁_diff.mono inter_subset_left |>.analyticOnNhd hopen12).eqOn_of_preconnected_of_eventuallyEq
      (hK₂_diff.mono inter_subset_right |>.analyticOnNhd hopen12)
      (isPreconnected_compl_two_disks hr₁0 hr₂0 hsum_lt) hv₀_mem
      (by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show M₀ < ‖v₀‖ by rw [hv₀_norm]; linarith)] with v hv
        exact hmatch v hv)
  -- Glue K₁ and K₂ into a bounded entire function K.
  open Classical in
  let K : ℂ → ℂ := fun v => if v ∈ U₁ then K₁ v else K₂ v
  have hcover : ∀ v : ℂ, v ∈ U₁ ∨ v ∈ U₂ := by
    intro v
    by_contra h
    rw [not_or] at h
    have h1 : ‖v‖ ≤ r₁ := not_lt.mp h.1
    have h2 : ‖v - (c : ℂ)‖ ≤ r₂ := not_lt.mp h.2
    have htri : c ≤ ‖v‖ + ‖v - (c : ℂ)‖ := by
      calc c = ‖(c : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
        _ = ‖v - (v - (c : ℂ))‖ := by ring_nf
        _ ≤ ‖v‖ + ‖v - (c : ℂ)‖ := norm_sub_le _ _
    linarith
  have hK_eq₂ : ∀ v ∈ U₂, K v = K₂ v := by
    intro v hv
    by_cases h1 : v ∈ U₁
    · simp only [K, if_pos h1]; exact heq12 ⟨h1, hv⟩
    · simp only [K, if_neg h1]
  have hK_entire : Differentiable ℂ K := by
    intro v
    rcases hcover v with h1 | h2
    · exact ((hK₁_diff.differentiableAt (hU₁_open.mem_nhds h1)).congr_of_eventuallyEq
        (by filter_upwards [hU₁_open.mem_nhds h1] with z hz; simp [K, hz]))
    · exact ((hK₂_diff.differentiableAt (hU₂_open.mem_nhds h2)).congr_of_eventuallyEq
        (by filter_upwards [hU₂_open.mem_nhds h2] with z hz; exact hK_eq₂ z hz))
  have hK_bdd : Bornology.IsBounded (Set.range K) := by
    set R₀ : ℝ := r₁ + 1
    have hR₀ : r₁ < R₀ := by dsimp [R₀]; linarith
    have hR₀_pos : 0 < R₀ := lt_trans hr₁0 hR₀
    obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) R₀).image hK_entire.continuous
      |>.isBounded.subset_closedBall 0
    set S₁ : ℝ := ∑' n : ℕ, |s₁ n| * R₁ ^ n
    have hS₁0 : 0 ≤ S₁ := tsum_nonneg fun n => mul_nonneg (abs_nonneg _)
      (pow_nonneg (hρp ▸ pow_nonneg hρ₁0.le p) n)
    set B₂ : ℝ := (1 + c / R₀) * S₁ ^ 2
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max B₁ B₂, ?_⟩
    rintro _ ⟨v, rfl⟩
    by_cases hv : ‖v‖ ≤ R₀
    · have : K v ∈ Metric.closedBall (0 : ℂ) B₁ :=
        hB₁ ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩
      exact le_trans (mem_closedBall_zero_iff.mp this) (le_max_left _ _)
    · rw [not_le] at hv
      have hv1 : v ∈ U₁ := lt_trans hR₀ hv
      simp only [K, if_pos hv1, K₁, norm_mul, norm_pow]
      have hrat_le : ‖(v - (c : ℂ)) / v‖ ≤ 1 + c / R₀ := by
        have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (lt_trans hR₀_pos hv).ne'
        rw [show (v - (c : ℂ)) / v = 1 - (c : ℂ) / v by field_simp [hv0]]
        calc ‖(1 : ℂ) - (c : ℂ) / v‖
            ≤ ‖(1 : ℂ)‖ + ‖(c : ℂ) / v‖ := norm_sub_le _ _
          _ = 1 + c / ‖v‖ := by
              rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
          _ ≤ 1 + c / R₀ :=
              by linarith [div_le_div_of_nonneg_left hc_pos.le hR₀_pos hv.le]
      have hF_le : ‖F v⁻¹‖ ≤ S₁ := by
        have hup : ‖v⁻¹‖ ^ p ≤ R₁ := by
          rw [norm_inv, ← hρp]
          refine pow_le_pow_left₀ (by positivity) ?_ p
          have := inv_anti₀ hr₁0 (lt_trans hR₀ hv).le
          simpa [r₁] using this
        have hterm_le : ∀ n : ℕ, ‖(s₁ n : ℂ) * (v⁻¹) ^ (p * n)‖ ≤ |s₁ n| * R₁ ^ n := fun n => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hup n) (abs_nonneg _)
        exact le_trans (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          hterm_le hs₁)) (Summable.tsum_le_tsum hterm_le
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hs₁) hs₁)
      have : ‖(v - (c : ℂ)) / v‖ * ‖F v⁻¹‖ ^ 2 ≤ B₂ :=
        mul_le_mul hrat_le (pow_le_pow_left₀ (norm_nonneg _) hF_le 2) (by positivity) (by positivity)
      exact le_trans this (le_max_right _ _)
  -- K vanishes at v = c ∈ U₁, hence K ≡ 0 by Liouville's theorem.
  have hc_mem : (c : ℂ) ∈ U₁ := by
    change r₁ < ‖(c : ℂ)‖; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    linarith
  have hKc : K (c : ℂ) = 0 := by simp [K, if_pos hc_mem, K₁]
  have hK_zero : ∀ v : ℂ, K v = 0 := fun v =>
    (hK_entire.apply_eq_apply_of_bounded hK_bdd v (c : ℂ)).trans hKc
  -- Deduce F(u) = 0 for all small u, hence s₁(n) = 0 for every n.
  have hF_zero : ∀ t : ℝ, 0 < t → t < min (ρ₁ ^ p) ((c⁻¹) ^ p) →
      (∑' n : ℕ, (s₁ n : ℂ) * (t : ℂ) ^ n) = 0 := by
    intro t ht0 ht
    set u : ℝ := t ^ ((1 : ℝ) / (p : ℝ))
    have hu0 : 0 < u := Real.rpow_pos_of_pos ht0 _
    have hup : u ^ p = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hp.ne'),
        Real.rpow_one]
    have huρ : u < ρ₁ := by
      by_contra h; rw [not_lt] at h
      have : ρ₁ ^ p ≤ t := hup ▸ pow_le_pow_left₀ hρ₁0.le h p
      linarith [lt_min_iff.mp ht]
    have huc : u < c⁻¹ := by
      by_contra h; rw [not_lt] at h
      have : (c⁻¹) ^ p ≤ t := hup ▸ pow_le_pow_left₀ (inv_nonneg.mpr hc_pos.le) h p
      linarith [lt_min_iff.mp ht]
    have hinv_mem : ((u : ℂ))⁻¹ ∈ U₁ := by
      change r₁ < ‖((u : ℂ))⁻¹‖; rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      exact inv_strictAnti₀ hu0 huρ
    have h0 := hK_zero ((u : ℂ))⁻¹
    simp only [K, if_pos hinv_mem, K₁, inv_inv] at h0
    have hne : (((u : ℂ))⁻¹ - (c : ℂ)) / ((u : ℂ))⁻¹ ≠ 0 := by
      refine div_ne_zero (sub_ne_zero.mpr fun heq => ?_) (inv_ne_zero (ofReal_ne_zero.mpr hu0.ne'))
      have : u⁻¹ = c := Complex.ofReal_injective (by simpa using heq)
      have : u = c⁻¹ := by rw [← this, inv_inv]
      exact huc.ne this
    have hFu : F (u : ℂ) = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hne)
    simpa [F, pow_mul, ← Complex.ofReal_pow, hup] using hFu
  set δ : ℝ := min (ρ₁ ^ p) ((c⁻¹) ^ p)
  have hδ : 0 < δ := lt_min (pow_pos hρ₁0 p) (pow_pos (inv_pos.mpr hc_pos) p)
  have hR₁_eq : ρ₁ ^ p = R₁ := hρp
  have hfn_zero : ∀ z ∈ Metric.ball (0 : ℂ) R₁, (∑' n : ℕ, (s₁ n : ℂ) * z ^ n) = 0 := by
    have hg_diff : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * z ^ n)
        (Metric.ball 0 R₁) := differentiableOn_powerSeries (by simpa using hs₁)
    have hR₁0 : 0 < R₁ := hρp ▸ pow_pos hρ₁0 p
    have hg_an := hg_diff.analyticOnNhd isOpen_ball
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (∑' n : ℕ, (s₁ n : ℂ) * z ^ n) = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [Metric.mem_nhdsWithin_iff] at hU
      obtain ⟨ε, hε, hball⟩ := hU
      set t : ℝ := min (ε / 2) (δ / 2)
      have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hδ)
      have htε : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        linarith [min_le_left (ε / 2) (δ / 2)]
      exact ⟨(t : ℂ), hball ⟨htε, ofReal_ne_zero.mpr ht0.ne'⟩,
        hF_zero t ht0 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))⟩
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R₁ := mem_ball_self hR₁0
    have heq0 := hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) R₁).isPreconnected h0_mem hfreq
    exact fun z hz => heq0 hz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have htail : ∀ t : ℝ, 0 < t → t < R₁ →
          (∑' k : ℕ, (s₁ (k + n) : ℂ) * (t : ℂ) ^ k) = 0 := by
        intro t ht0 htR
        have hst : Summable (fun m : ℕ => (s₁ m : ℂ) * (t : ℂ) ^ m) :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun m => by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_of_pos ht0]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htR.le m) (abs_nonneg _))
            hs₁)
        have hsplit := hst.sum_add_tsum_nat_add n
        have hinit : (∑ i ∈ Finset.range n, (s₁ i : ℂ) * (t : ℂ) ^ i) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [ih i (Finset.mem_range.mp hi)]
        have htot : (∑' m : ℕ, (s₁ m : ℂ) * (t : ℂ) ^ m) = 0 :=
          hfn_zero (t : ℂ) (by
            rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact htR)
        rw [hinit, zero_add, htot] at hsplit
        have hfac : (∑' k : ℕ, (s₁ (k + n) : ℂ) * (t : ℂ) ^ (k + n)) =
            (t : ℂ) ^ n * ∑' k : ℕ, (s₁ (k + n) : ℂ) * (t : ℂ) ^ k := by
          rw [← tsum_mul_left]; refine tsum_congr fun k => by rw [pow_add]; ring
        rw [hfac] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_left (pow_ne_zero n (ofReal_ne_zero.mpr ht0.ne'))
      have hR₁0 : 0 < R₁ := hρp ▸ pow_pos hρ₁0 p
      have hsc : Summable (fun k : ℕ => ‖(s₁ (k + n) : ℂ)‖ * (R₁ / 2) ^ k) := by
        have h1 := (summable_nat_add_iff n).mpr hs₁
        refine Summable.of_nonneg_of_le
          (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _))
          (fun k => ?_) (h1.mul_left ((R₁ ^ n)⁻¹))
        simp only [Complex.norm_real, Real.norm_eq_abs]
        calc |s₁ (k + n)| * (R₁ / 2) ^ k
            ≤ |s₁ (k + n)| * R₁ ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
                (abs_nonneg _)
          _ = (R₁ ^ n)⁻¹ * (|s₁ (k + n)| * R₁ ^ (k + n)) := by
              rw [pow_add]; field_simp [pow_ne_zero n hR₁0.ne']
      have hcont : ContinuousAt (fun z : ℂ => ∑' k : ℕ, (s₁ (k + n) : ℂ) * z ^ k) 0 :=
        (hasDerivAt_powerSeries hsc (by rw [norm_zero]; exact half_pos hR₁0)).continuousAt
      have hseq : Tendsto (fun m : ℕ => ((R₁ / (4 * ((m : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have hr : Tendsto (fun m : ℕ => R₁ / (4 * ((m : ℝ) + 1))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        exact (Complex.ofReal_zero ▸ (Complex.continuous_ofReal.continuousAt.tendsto.comp hr))
      have hlim := hcont.tendsto.comp hseq
      have hzero_seq : ∀ m : ℕ,
          (∑' k : ℕ, (s₁ (k + n) : ℂ) * ((R₁ / (4 * ((m : ℝ) + 1)) : ℝ) : ℂ) ^ k) = 0 := by
        intro m
        refine htail _ (by positivity) ?_
        rw [div_lt_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      simp_rw [Function.comp_def, hzero_seq] at hlim
      have hval0 : (∑' k : ℕ, (s₁ (k + n) : ℂ) * (0 : ℂ) ^ k) = (s₁ n : ℂ) := by
        rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]; simp
      rw [hval0] at hlim
      exact Complex.ofReal_injective (by simpa using tendsto_nhds_unique hlim tendsto_const_nhds)

end Mo446886

theorem OMA.solution : type_of% @OMA.S_mo_446886.main := by
  intro p hp r A B C hC hdenom s₁ ⟨R₁, hR₁, hs₁⟩ ⟨R₂, hR₂, hs₂⟩
  open Mo446886 in
  set w : ℝ := C ^ ((1 : ℝ) / (p : ℝ))
  have hw : 0 < w := Real.rpow_pos_of_pos hC _
  have hwp : w ^ p = C := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
  have hR₁_gt : 1 / C < R₁ := lt_of_le_of_lt (le_abs_self _) hR₁
  have hR₁0 : 0 < R₁ := lt_trans (one_div_pos.mpr hC) hR₁_gt
  set ρ₁ : ℝ := R₁ ^ ((1 : ℝ) / (p : ℝ))
  have hρ₁0 : 0 < ρ₁ := Real.rpow_pos_of_pos hR₁0 _
  have hρp : ρ₁ ^ p = R₁ := by
    dsimp [ρ₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₁0.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
  have hρ₁_gt : 1 / w < ρ₁ := by
    by_contra h; rw [not_lt] at h
    have : R₁ ≤ 1 / C := by
      calc R₁ = ρ₁ ^ p := hρp.symm
        _ ≤ (1 / w) ^ p := pow_le_pow_left₀ hρ₁0.le h p
        _ = 1 / C := by rw [one_div_pow, hwp]
    linarith
  -- Case 1: w + 4 * r < 0 forces s₁ ≡ 0 (and hence s₂ ≡ 0) by Liouville rigidity.
  rcases lt_or_gt_of_ne hdenom with hneg | hpos
  · have hz : ∀ n : ℕ, s₁ n = 0 :=
      Mo446886.eq_zero_of_neg_denom hp hw hneg hρ₁_gt hρp hR₂ hs₁ hs₂
    have hz₂ : ∀ m : ℕ, OMA.S_mo_446886.piezasSeq s₁ p r m = 0 := fun m => by
      simp [OMA.S_mo_446886.piezasSeq, hz]
    simp [hz, hz₂]
  -- Case 2: w + 4 * r > 0 — analytic continuation along the real segment [0, (w + 4 * r)⁻¹].
  · set x₀ : ℝ := 1 / (w + 4 * r)
    have hx₀ : 0 < x₀ := one_div_pos.mpr hpos
    have hx₀R₂ : x₀ < R₂ := by rwa [abs_of_pos hx₀] at hR₂
    have hR₂0 : 0 < R₂ := lt_trans hx₀ hx₀R₂
    set c₀ : ℝ := w / (w + 4 * r)
    have hc₀ : 0 < c₀ := div_pos hw hpos
    have h1mx₀ : 1 - 4 * r * x₀ = c₀ := by dsimp [x₀, c₀]; field_simp [hpos.ne']; ring
    set D₂ : ℝ := OMA.S_mo_446886.piezasShift p r A B C
    let s₂ : ℕ → ℝ := OMA.S_mo_446886.piezasSeq s₁ p r
    let F : ℂ → ℂ := fun u => ∑' n : ℕ, (s₁ n : ℂ) * u ^ (p * n)
    let F₁ : ℂ → ℂ := fun u => ∑' n : ℕ, ((p * n : ℕ) : ℂ) * (s₁ n : ℂ) * u ^ (p * n)
    let G : ℂ → ℂ := fun x => ∑' m : ℕ, (s₂ m : ℂ) * x ^ m
    let ufn : ℂ → ℂ := fun x => x / (1 - 4 * (r : ℂ) * x)
    let L : ℂ → ℂ := fun x =>
      ((A / (p : ℝ) : ℝ) : ℂ) * (x * deriv G x) + ((B - D₂ : ℝ) : ℂ) * G x
    let R : ℂ → ℂ := fun x =>
      (1 - 4 * (r : ℂ) * x) ^ (-(3 / 2 : ℂ)) *
        (((A / (p : ℝ) : ℝ) : ℂ) * F₁ (ufn x) +
          (((A / (p : ℝ) : ℝ) : ℂ) * (2 * (r : ℂ) * x) +
            ((B - D₂ : ℝ) : ℂ) * (1 - 4 * (r : ℂ) * x)) * F (ufn x))
    let V : Set ℂ :=
      {x : ℂ | ‖x‖ < R₂ ∧ 0 < (1 - 4 * (r : ℂ) * x).re ∧ ‖ufn x‖ < ρ₁}
    have hV_open : IsOpen V := by
      refine (isOpen_lt continuous_norm continuous_const).inter ?_
      have hopen_re : IsOpen {x : ℂ | 0 < (1 - 4 * (r : ℂ) * x).re} :=
        isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨hre, hu⟩
      have hne : 1 - 4 * (r : ℂ) * x ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
      have hcont : ContinuousAt (fun z : ℂ => ‖ufn z‖) x :=
        continuous_norm.continuousAt.comp
          (continuousAt_id.div (by fun_prop) hne)
      filter_upwards [hopen_re.mem_nhds hre, hcont.eventually (gt_mem_nhds hu)] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    -- Holomorphicity of L and R on V.
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R₂) :=
      Mo446886.differentiableOn_powerSeries (by simpa [s₂] using hs₂)
    have hG1_diff : DifferentiableOn ℂ (fun x => x * deriv G x) (Metric.ball 0 R₂) :=
      Mo446886.differentiableOn_mul_deriv_powerSeries (by simpa [s₂] using hs₂)
    have hL_diff : DifferentiableOn ℂ L V := by
      have hsub : V ⊆ Metric.ball 0 R₂ := fun x hx => mem_ball_zero_iff.mpr hx.1
      exact ((hG1_diff.mono hsub).const_mul _).add ((hG_diff.mono hsub).const_mul _)
    have hP_diff : DifferentiableOn ℂ (fun z : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * z ^ n)
        (Metric.ball 0 R₁) :=
      Mo446886.differentiableOn_powerSeries (by simpa using hs₁)
    have hP1_diff : DifferentiableOn ℂ
        (fun z : ℂ => z * deriv (fun y : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * y ^ n) z)
        (Metric.ball 0 R₁) :=
      Mo446886.differentiableOn_mul_deriv_powerSeries (by simpa using hs₁)
    have hF_eq : ∀ u : ℂ, F u = (fun z : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * z ^ n) (u ^ p) :=
      fun u => by simp [F, pow_mul]
    have hF1_eq : ∀ u : ℂ, ‖u‖ < ρ₁ → F₁ u =
        (p : ℂ) * ((u ^ p) * deriv (fun y : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * y ^ n) (u ^ p)) := by
      intro u hu
      have hup : ‖u ^ p‖ < R₁ := by
        rw [norm_pow, ← hρp]; exact pow_lt_pow_left₀ hu (norm_nonneg u) hp.ne'
      rw [Mo446886.mul_deriv_powerSeries (by simpa using hs₁) hup, ← tsum_mul_left]
      refine tsum_congr fun n => by push_cast; rw [pow_mul]; ring
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 ρ₁) :=
      (hP_diff.comp (differentiableOn_id.pow p) fun u hu => by
        rw [mem_ball_zero_iff] at hu ⊢
        simp only [Pi.pow_apply, norm_pow, ← hρp]
        exact pow_lt_pow_left₀ hu (norm_nonneg u) hp.ne').congr fun u _ => hF_eq u
    have hF1_diff : DifferentiableOn ℂ F₁ (Metric.ball 0 ρ₁) :=
      ((hP1_diff.comp (differentiableOn_id.pow p) fun u hu => by
        rw [mem_ball_zero_iff] at hu ⊢
        simp only [Pi.pow_apply, norm_pow, ← hρp]
        exact pow_lt_pow_left₀ hu (norm_nonneg u) hp.ne').const_mul (p : ℂ)).congr
        fun u hu => hF1_eq u (mem_ball_zero_iff.mp hu)
    have hF_deriv : ∀ u : ℂ, ‖u‖ < ρ₁ → u * deriv F u = F₁ u := by
      intro u hu
      have hup : ‖u ^ p‖ < R₁ := by
        rw [norm_pow, ← hρp]; exact pow_lt_pow_left₀ hu (norm_nonneg u) hp.ne'
      have hd2 : HasDerivAt F
          (deriv (fun y : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * y ^ n) (u ^ p) *
            ((p : ℂ) * u ^ (p - 1))) u :=
        ((hP_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hup))).hasDerivAt
          |>.comp u (hasDerivAt_pow p u)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => by
            change F z = ∑' n : ℕ, (s₁ n : ℂ) * (z ^ p) ^ n
            simp [F, pow_mul])
      rw [hd2.deriv, hF1_eq u hu]
      have hpow : u * u ^ (p - 1) = u ^ p := by
        rcases p with _ | p'; · cases hp
        simp [pow_succ, mul_comm]
      calc u * (deriv (fun y : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * y ^ n) (u ^ p) *
              ((p : ℂ) * u ^ (p - 1)))
          = (p : ℂ) * ((u * u ^ (p - 1)) *
              deriv (fun y : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * y ^ n) (u ^ p)) := by ring
        _ = (p : ℂ) * (u ^ p *
              deriv (fun y : ℂ => ∑' n : ℕ, (s₁ n : ℂ) * y ^ n) (u ^ p)) := by rw [hpow]
    have hR_diff : DifferentiableOn ℂ R V := by
      intro x hx
      have hslit : 1 - 4 * (r : ℂ) * x ∈ Complex.slitPlane := Or.inl hx.2.1
      have hne : 1 - 4 * (r : ℂ) * x ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hlin : DifferentiableAt ℂ (fun z : ℂ => 1 - 4 * (r : ℂ) * z) x := by fun_prop
      have hcpow : DifferentiableAt ℂ
          (fun z : ℂ => (1 - 4 * (r : ℂ) * z) ^ (-(3 / 2 : ℂ))) x :=
        hlin.cpow_const hslit
      have huf : DifferentiableAt ℂ ufn x := differentiableAt_id.div hlin hne
      have hu_mem : ufn x ∈ Metric.ball (0 : ℂ) ρ₁ := mem_ball_zero_iff.mpr hx.2.2
      have hcF : DifferentiableAt ℂ (fun z => F (ufn z)) x :=
        (hF_diff.differentiableAt (isOpen_ball.mem_nhds hu_mem)).comp x huf
      have hcF1 : DifferentiableAt ℂ (fun z => F₁ (ufn z)) x :=
        (hF1_diff.differentiableAt (isOpen_ball.mem_nhds hu_mem)).comp x huf
      have hpoly : DifferentiableAt ℂ (fun z : ℂ =>
          ((A / (p : ℝ) : ℝ) : ℂ) * (2 * (r : ℂ) * z) +
            ((B - D₂ : ℝ) : ℂ) * (1 - 4 * (r : ℂ) * z)) x := by fun_prop
      exact (hcpow.mul ((hcF1.const_mul _).add (hpoly.mul hcF))).differentiableWithinAt
    -- L =ᶠ[𝓝 0] R by differentiating the local generating-function identity.
    have hev : L =ᶠ[𝓝 (0 : ℂ)] R := by
      set δ : ℝ := min (min R₂ (ρ₁ / 3)) (1 / (8 * |r| + 1))
      have hδ : 0 < δ := lt_min (lt_min hR₂0 (by positivity)) (by positivity)
      have hsmall : ∀ z ∈ Metric.ball (0 : ℂ) δ,
          G z = (1 - 4 * (r : ℂ) * z) ^ (-(1 / 2 : ℂ)) * F (ufn z) := by
        intro z hz
        rw [mem_ball_zero_iff] at hz
        have h1 : 4 * |r| * ‖z‖ ≤ 1 / 2 := by
          have hz' : ‖z‖ < 1 / (8 * |r| + 1) := lt_of_lt_of_le hz (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at hz'
          nlinarith [abs_nonneg r, norm_nonneg z]
        have h2 : 2 * ‖z‖ ≤ ρ₁ := by
          have hz' : ‖z‖ < ρ₁ / 3 := lt_of_lt_of_le hz (le_trans (min_le_left _ _) (min_le_right _ _))
          linarith
        exact Mo446886.piezas_genfun_local hp r s₁ hρ₁0 hρp hs₁ h1 h2
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with x hx
      have hx_norm : ‖x‖ < δ := mem_ball_zero_iff.mp hx
      have h4rx : ‖4 * (r : ℂ) * x‖ < 1 / 2 := by
        have hx' : ‖x‖ < 1 / (8 * |r| + 1) := lt_of_lt_of_le hx_norm (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at hx'
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg r, norm_nonneg x]
      have hre : 0 < (1 - 4 * (r : ℂ) * x).re := by
        have := Complex.re_le_norm (4 * (r : ℂ) * x)
        simp only [sub_re, one_re]; linarith
      have hslit : 1 - 4 * (r : ℂ) * x ∈ Complex.slitPlane := Or.inl hre
      have hne : 1 - 4 * (r : ℂ) * x ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hu_lt : ‖ufn x‖ < ρ₁ := by
        have hden : 1 / 2 ≤ ‖1 - 4 * (r : ℂ) * x‖ := by
          have := norm_sub_norm_le (1 : ℂ) (4 * (r : ℂ) * x)
          rw [norm_one] at this; linarith
        have hx' : ‖x‖ < ρ₁ / 3 :=
          lt_of_lt_of_le hx_norm (le_trans (min_le_left _ _) (min_le_right _ _))
        dsimp [ufn]; rw [norm_div, div_lt_iff₀ (by linarith)]
        nlinarith [norm_nonneg x]
      have hd_lin : HasDerivAt (fun z : ℂ => 1 - 4 * (r : ℂ) * z) (-4 * (r : ℂ)) x := by
        simpa using (hasDerivAt_id x |>.const_mul (4 * (r : ℂ))).const_sub (1 : ℂ)
      have hd_cpow : HasDerivAt (fun z : ℂ => (1 - 4 * (r : ℂ) * z) ^ (-(1 / 2 : ℂ)))
          (2 * (r : ℂ) * (1 - 4 * (r : ℂ) * x) ^ (-(3 / 2 : ℂ))) x := by
        convert hd_lin.cpow_const hslit using 1
        rw [show (-(1 / 2 : ℂ)) - 1 = -(3 / 2 : ℂ) by ring]; ring
      have hd_u : HasDerivAt ufn (((1 - 4 * (r : ℂ) * x) ^ 2)⁻¹) x := by
        have h : HasDerivAt ufn
            ((1 * (1 - 4 * (r : ℂ) * x) - x * (-4 * (r : ℂ))) /
              (1 - 4 * (r : ℂ) * x) ^ 2) x :=
          (hasDerivAt_id' x).div hd_lin hne
        have heq : (1 * (1 - 4 * (r : ℂ) * x) - x * (-4 * (r : ℂ))) /
            (1 - 4 * (r : ℂ) * x) ^ 2 = ((1 - 4 * (r : ℂ) * x) ^ 2)⁻¹ := by
          rw [show 1 * (1 - 4 * (r : ℂ) * x) - x * (-4 * (r : ℂ)) = 1 by ring, one_div]
        rwa [heq] at h
      have hd_Fu : HasDerivAt (fun z => F (ufn z))
          (deriv F (ufn x) * ((1 - 4 * (r : ℂ) * x) ^ 2)⁻¹) x :=
        (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt))).hasDerivAt
          |>.comp x hd_u
      have hd_G : HasDerivAt G
          (2 * (r : ℂ) * (1 - 4 * (r : ℂ) * x) ^ (-(3 / 2 : ℂ)) * F (ufn x) +
            (1 - 4 * (r : ℂ) * x) ^ (-(1 / 2 : ℂ)) *
              (deriv F (ufn x) * ((1 - 4 * (r : ℂ) * x) ^ 2)⁻¹)) x :=
        (hd_cpow.mul hd_Fu).congr_of_eventuallyEq
          (by filter_upwards [isOpen_ball.mem_nhds hx] with z hz; exact hsmall z hz)
      have hcpow1 : (1 - 4 * (r : ℂ) * x) ^ (-(1 / 2 : ℂ)) =
          (1 - 4 * (r : ℂ) * x) ^ (-(3 / 2 : ℂ)) * (1 - 4 * (r : ℂ) * x) := by
        calc (1 - 4 * (r : ℂ) * x) ^ (-(1 / 2 : ℂ))
            = (1 - 4 * (r : ℂ) * x) ^ (-(3 / 2 : ℂ) + 1) := by congr 1; ring
          _ = (1 - 4 * (r : ℂ) * x) ^ (-(3 / 2 : ℂ)) * (1 - 4 * (r : ℂ) * x) ^ (1 : ℂ) :=
              Complex.cpow_add _ _ hne
          _ = (1 - 4 * (r : ℂ) * x) ^ (-(3 / 2 : ℂ)) * (1 - 4 * (r : ℂ) * x) := by
              rw [Complex.cpow_one]
      have hxdG : x * deriv G x =
          (1 - 4 * (r : ℂ) * x) ^ (-(3 / 2 : ℂ)) *
            (F₁ (ufn x) + 2 * (r : ℂ) * x * F (ufn x)) := by
        rw [hd_G.deriv, ← hF_deriv (ufn x) hu_lt, hcpow1]
        dsimp only [ufn]
        field_simp [hne]; ring
      dsimp only [L, R]
      rw [hxdG, hsmall x hx, hcpow1]
      ring
    -- The entire real segment [0, x₀] lies inside V, so L x₀ = R x₀.
    let seg : Set ℂ := (fun t : ℝ => ((t * x₀ : ℝ) : ℂ)) '' Icc (0 : ℝ) 1
    have hseg_sub : seg ⊆ V := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have htx : 0 ≤ t * x₀ := mul_nonneg ht0 hx₀.le
      have hden : 1 - 4 * r * (t * x₀) = (1 - t) + t * c₀ := by
        linear_combination t * h1mx₀
      have hden_pos : 0 < 1 - 4 * r * (t * x₀) := by
        rw [hden]
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · simp
        · linarith [mul_pos ht0' hc₀]
      refine ⟨?_, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htx]
        exact lt_of_le_of_lt (mul_le_of_le_one_left hx₀.le ht1) hx₀R₂
      · have : (1 - 4 * (r : ℂ) * ((t * x₀ : ℝ) : ℂ)).re = 1 - 4 * r * (t * x₀) := by simp
        rw [this]; exact hden_pos
      · have huf_real : ufn ((t * x₀ : ℝ) : ℂ) =
            (((t * x₀) / (1 - 4 * r * (t * x₀)) : ℝ) : ℂ) := by
          dsimp [ufn]; push_cast; rfl
        rw [huf_real, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg htx hden_pos.le)]
        have hle : (t * x₀) / (1 - 4 * r * (t * x₀)) ≤ 1 / w := by
          rw [div_le_div_iff₀ hden_pos hw, hden]
          have hxc : x₀ * w = c₀ := by dsimp [x₀, c₀]; ring
          calc t * x₀ * w = t * c₀ := by rw [mul_assoc, hxc]
            _ ≤ 1 * (1 - t + t * c₀) := by linarith
        exact lt_of_le_of_lt hle hρ₁_gt
    have h0_seg : (0 : ℂ) ∈ seg := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hx₀_seg : (x₀ : ℂ) ∈ seg := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hseg_conn : IsPreconnected seg :=
      isPreconnected_Icc.image _ (by fun_prop)
    have heq_x₀ : L (x₀ : ℂ) = R (x₀ : ℂ) :=
      ((hL_diff.analyticOnNhd hV_open).mono hseg_sub).eqOn_of_preconnected_of_eventuallyEq
        ((hR_diff.analyticOnNhd hV_open).mono hseg_sub) hseg_conn h0_seg hev hx₀_seg
    -- Evaluate L(x₀) and R(x₀) back into the real tsums.
    have hx₀_norm : ‖(x₀ : ℂ)‖ < R₂ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx₀]; exact hx₀R₂
    have hLx₀ : L (x₀ : ℂ) =
        ((∑' m : ℕ, s₂ m * (A / (p : ℝ) * (m : ℝ) + B - D₂) / (w + 4 * r) ^ m : ℝ) : ℂ) := by
      have hsm0 : Summable (fun m : ℕ => s₂ m * x₀ ^ m) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun m => by
            rw [abs_mul, abs_pow, abs_of_pos hx₀]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hx₀R₂.le m) (abs_nonneg _))
          hs₂)
      have hsm1 : Summable (fun m : ℕ => (m : ℝ) * s₂ m * x₀ ^ m) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun m => by
            rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_of_pos hx₀])
          (Mo446886.summable_mul_nat_of_lt (fun m => abs_nonneg (s₂ m)) hx₀.le hx₀R₂ hs₂))
      have hsm0c : Summable (fun m : ℕ => (s₂ m : ℂ) * (x₀ : ℂ) ^ m) := by
        simpa using Complex.hasSum_ofReal.mpr hsm0.hasSum |>.summable
      have hsm1c : Summable (fun m : ℕ => (m : ℂ) * (s₂ m : ℂ) * (x₀ : ℂ) ^ m) := by
        simpa using Complex.hasSum_ofReal.mpr hsm1.hasSum |>.summable
      dsimp only [L, G]
      rw [Mo446886.mul_deriv_powerSeries (by simpa [s₂] using hs₂) hx₀_norm,
        ← tsum_mul_left, ← tsum_mul_left, ← hsm1c.mul_left _ |>.tsum_add (hsm0c.mul_left _)]
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m => ?_
      dsimp only [x₀]
      push_cast
      rw [one_div_pow, div_eq_mul_inv]
      ring
    have hux₀ : ufn (x₀ : ℂ) = ((1 / w : ℝ) : ℂ) := by
      have h1 : 1 - 4 * (r : ℂ) * (x₀ : ℂ) = (c₀ : ℂ) := by exact_mod_cast h1mx₀
      dsimp only [ufn]; rw [h1]
      have : x₀ / c₀ = 1 / w := by dsimp [x₀, c₀]; field_simp [hpos.ne', hw.ne']
      exact_mod_cast this
    have hcoefB : ((A / (p : ℝ) : ℝ) : ℂ) * (2 * (r : ℂ) * (x₀ : ℂ)) +
        ((B - D₂ : ℝ) : ℂ) * (1 - 4 * (r : ℂ) * (x₀ : ℂ)) = (B : ℂ) := by
      have h1 : 1 - 4 * (r : ℂ) * (x₀ : ℂ) = (c₀ : ℂ) := by exact_mod_cast h1mx₀
      rw [h1]
      suffices h : A / (p : ℝ) * (2 * r * x₀) + (B - D₂) * c₀ = B by exact_mod_cast h
      have hD₂ : D₂ = 2 * r * (A / (p : ℝ) - 2 * B) / w := rfl
      have hpos_ne : w + 4 * r ≠ 0 := hpos.ne'
      apply mul_right_cancel₀ hpos_ne
      calc (A / (p : ℝ) * (2 * r * x₀) + (B - D₂) * c₀) * (w + 4 * r)
          = A / (p : ℝ) * (2 * r * (x₀ * (w + 4 * r))) +
              (B * w - D₂ * w) * (c₀ * (w + 4 * r) / w) := by
              field_simp [hw.ne']
        _ = A / (p : ℝ) * (2 * r * 1) +
              (B * w - 2 * r * (A / (p : ℝ) - 2 * B)) * 1 := by
              rw [show x₀ * (w + 4 * r) = 1 by dsimp [x₀]; exact one_div_mul_cancel hpos_ne,
                show c₀ * (w + 4 * r) / w = 1 by
                  dsimp [c₀]; rw [div_mul_cancel₀ _ hpos_ne, div_self hw.ne'],
                hD₂, div_mul_cancel₀ _ hw.ne']
        _ = B * (w + 4 * r) := by ring
    have hRx₀ : R (x₀ : ℂ) =
        ((c₀ ^ (-(3 / 2 : ℝ)) *
          ∑' n : ℕ, s₁ n * (A * (n : ℝ) + B) / C ^ n : ℝ) : ℂ) := by
      have h1 : 1 - 4 * (r : ℂ) * (x₀ : ℂ) = (c₀ : ℂ) := by exact_mod_cast h1mx₀
      have hcpow : (c₀ : ℂ) ^ (-(3 / 2 : ℂ)) = ((c₀ ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow hc₀.le]
      have hC_pos : 0 < 1 / C := one_div_pos.mpr hC
      have hsn0 : Summable (fun n : ℕ => s₁ n * (1 / C) ^ n) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun n => by
            rw [abs_mul, abs_pow, abs_of_pos hC_pos]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC_pos.le hR₁_gt.le n) (abs_nonneg _))
          hs₁)
      have hsn1 : Summable (fun n : ℕ => (n : ℝ) * s₁ n * (1 / C) ^ n) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun n => by rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_of_pos hC_pos])
          (Mo446886.summable_mul_nat_of_lt (fun n => abs_nonneg (s₁ n)) hC_pos.le hR₁_gt hs₁))
      have hupC : ∀ n : ℕ, (((1 / w : ℝ) : ℂ)) ^ (p * n) = (((1 / C : ℝ) : ℂ)) ^ n := fun n => by
        rw [pow_mul, ← Complex.ofReal_pow, one_div_pow, hwp]
      have hsn0c : Summable (fun n : ℕ => (s₁ n : ℂ) * (((1 / C : ℝ) : ℂ)) ^ n) := by
        simpa using Complex.hasSum_ofReal.mpr hsn0.hasSum |>.summable
      have hsn1c : Summable (fun n : ℕ =>
          ((p * n : ℕ) : ℂ) * (s₁ n : ℂ) * (((1 / C : ℝ) : ℂ)) ^ n) := by
        have := (hsn1.mul_left (p : ℝ))
        have hc := Complex.hasSum_ofReal.mpr this.hasSum |>.summable
        exact hc.congr fun n => by push_cast; ring
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      dsimp only [R]
      rw [hcoefB, h1, hcpow, hux₀]
      simp only [F, F₁, hupC]
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hsn1c.mul_left _).tsum_add (hsn0c.mul_left _),
        Complex.ofReal_mul, Complex.ofReal_tsum]
      congr 1
      refine tsum_congr fun n => ?_
      push_cast
      rw [one_div_pow, div_eq_mul_inv]
      field_simp [hp0]
    rw [hLx₀, hRx₀] at heq_x₀
    have hreal := Complex.ofReal_injective heq_x₀
    have hmul : c₀ ^ ((3 : ℝ) / 2) * c₀ ^ (-(3 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc₀, show (3 : ℝ) / 2 + -(3 / 2 : ℝ) = 0 by ring, Real.rpow_zero]
    calc (∑' n : ℕ, s₁ n * (A * (n : ℝ) + B) / C ^ n)
        = c₀ ^ ((3 : ℝ) / 2) *
            (c₀ ^ (-(3 / 2 : ℝ)) * ∑' n : ℕ, s₁ n * (A * (n : ℝ) + B) / C ^ n) := by
            rw [← mul_assoc, hmul, one_mul]
      _ = c₀ ^ ((3 : ℝ) / 2) *
            ∑' m : ℕ, s₂ m * (A / (p : ℝ) * (m : ℝ) + B - D₂) / (w + 4 * r) ^ m := by
            rw [hreal]
