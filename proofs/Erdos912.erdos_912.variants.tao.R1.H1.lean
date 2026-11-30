import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1

open Filter Topology Nat

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R1.H1 := by
  unfold OMA.R_Erdos912_erdos_912_variants_tao_R1.H1
  intro hH
  have hfr : ∀ n : ℕ, (n !).factorization.frange = ((Finset.Icc 1 n).filter Nat.Prime).image
      (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k) := by
    intro n
    have e : ∀ x : ℕ, Finset.Ico 1 (Nat.log x n + 1) = Finset.Icc 1 (Nat.log x n) := by
      intro x; ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    ext y
    rw [Finsupp.mem_frange, Finset.mem_image]
    constructor
    · rintro ⟨hy, x, rfl⟩
      have hx : x ∈ (n !).factorization.support := Finsupp.mem_support_iff.mpr hy
      rw [Nat.support_factorization] at hx
      have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
      have hxdvd : x ∣ n ! := Nat.dvd_of_mem_primeFactors hx
      have hxn : x ≤ n := (Nat.Prime.dvd_factorial hxp).mp hxdvd
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxp.one_lt.le, hxn⟩, hxp⟩, ?_⟩
      rw [Nat.factorization_factorial hxp (Nat.lt_succ_self _), e]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
      have hpn := (Finset.mem_Icc.mp hpI).2
      have hfac : (n !).factorization p = ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k := by
        rw [Nat.factorization_factorial hpp (Nat.lt_succ_self _), e]
      refine ⟨?_, p, hfac⟩
      rw [← hfac]
      exact (Nat.Prime.factorization_pos_of_dvd hpp (Nat.factorial_ne_zero n)
        ((Nat.Prime.dvd_factorial hpp).mpr hpn)).ne'
  set S : ℕ → ℝ := fun n => ((((Finset.Icc 1 n).filter Nat.Prime).image
      (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)).card : ℕ) with hS
  have hh : ∀ n : ℕ, (Erdos912.h n : ℝ) = S n := by
    intro n; unfold Erdos912.h; rw [hfr n]
  set w : ℕ → ℝ := fun n => S n ^ 2 * Real.log n / (2 * Real.pi * n) with hw
  have hwt : Tendsto w atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN⟩ := hH (k + 1) (by omega)
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have h1 := hN n (le_of_max_le_left hn)
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hA : 0 < 2 * Real.pi * (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn1
      positivity
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.dist_eq]
    have hrw : w n - 1 = (S n ^ 2 * Real.log n - 2 * Real.pi * n) / (2 * Real.pi * n) := by
      simp only [hw]; field_simp
    rw [hrw, abs_div, abs_of_pos hA, div_lt_iff₀ hA]
    have h2 : |S n ^ 2 * Real.log n - 2 * Real.pi * n| ≤ 2 * Real.pi * n / ((k + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hk1]; exact h1
    have h3 : 2 * Real.pi * n / ((k + 1 : ℕ) : ℝ) < ε * (2 * Real.pi * n) := by
      rw [div_lt_iff₀ hk1]
      have hk' : 1 < ε * ((k + 1 : ℕ) : ℝ) := by
        push_cast; rw [div_lt_iff₀ (by positivity)] at hk; linarith
      nlinarith
    linarith
  have hsqrt : Tendsto (fun n => Real.sqrt (w n)) atTop (𝓝 1) := by
    have := hwt.sqrt
    rwa [Real.sqrt_one] at this
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x hx; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]
  have hvpos : 0 < Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (div_pos hn0 hL) _)
  simp only [Pi.div_apply]
  have hnn : 0 ≤ (Erdos912.h n : ℝ) / (Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) hvpos.le
  have hsq2 : ((Erdos912.h n : ℝ) / (Real.sqrt (2 * Real.pi) *
      ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ))) ^ 2 = w n := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), hsq _ (div_pos hn0 hL).le, hh n]
    simp only [hw]
    field_simp
  rw [← hsq2, Real.sqrt_sq hnn]
