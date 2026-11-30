import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1

/-!
Proves via Legendre's formula (`padicValNat_factorial`) that `Erdos912.h n` equals the number
of distinct values of `∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k` over primes `p ≤ n`,
and transfers the squared-ratio bound `|h(n)^2 * log n - 2 * π * n| * M ≤ 2 * π * n` to
`h(n) ~ √(2π) * (n / log n)^(1/2)` using `|a - b| ≤ |a^2 - b^2| / b` for `a ≥ 0, b > 0`.
-/

namespace OMA.R_Erdos912_erdos_912_variants_tao_R1

private lemma h_eq_legendre_card (n : ℕ) :
    Erdos912.h n =
      (((Finset.Icc 1 n).filter Nat.Prime).image
        (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k)).card := by
  unfold Erdos912.h
  have hsupp : (Nat.factorial n).factorization.support = (Finset.Icc 1 n).filter Nat.Prime := by
    rw [Nat.support_factorization]
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Nat.factorial_ne_zero, not_false_eq_true, and_true,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd⟩
      exact ⟨⟨hp.one_le, hp.dvd_factorial.mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hpn⟩
  have hfrange : (Nat.factorial n).factorization.frange =
      ((Finset.Icc 1 n).filter Nat.Prime).image
        (fun p => ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k) := by
    ext m
    simp only [Finsupp.mem_frange, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm0, p, rfl⟩
      have hp_mem : p ∈ (Nat.factorial n).factorization.support := Finsupp.mem_support_iff.mpr hm0
      rw [hsupp, Finset.mem_filter, Finset.mem_Icc] at hp_mem
      refine ⟨p, hp_mem, ?_⟩
      have hp_prime : Nat.Prime p := hp_mem.2
      have : Fact p.Prime := ⟨hp_prime⟩
      rw [Nat.factorization_def _ hp_prime]
      exact (padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)).symm
    · rintro ⟨p, ⟨⟨hp1, hpn⟩, hp_prime⟩, rfl⟩
      have : Fact p.Prime := ⟨hp_prime⟩
      have hfac : (Nat.factorial n).factorization p = ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k := by
        rw [Nat.factorization_def _ hp_prime]
        exact padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
      have hp_mem : p ∈ (Nat.factorial n).factorization.support := by
        rw [hsupp, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp1, hpn⟩, hp_prime⟩
      exact ⟨hfac ▸ Finsupp.mem_support_iff.mp hp_mem, p, hfac⟩
  rw [hfrange]

end OMA.R_Erdos912_erdos_912_variants_tao_R1

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R1.H1 := by
  intro h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  set M : ℕ := Nat.ceil (1 / c) + 1 with hM_def
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1M_le : 1 / (M : ℝ) ≤ c := by
    have h1 : 1 / c ≤ (M : ℝ) :=
      (Nat.le_ceil (1 / c)).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ hM_pos]
    have h2' := (div_le_iff₀ hc).mp h1
    linarith
  obtain ⟨N₀, hN₀⟩ := h2 M hM1
  refine Filter.eventually_atTop.mpr ⟨max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set a : ℝ := (Erdos912.h n : ℝ) with ha_def
  set b : ℝ := Real.sqrt (2 * Real.pi) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) with hb_def
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _
  have hb_pos : 0 < b := by
    rw [hb_def]
    exact mul_pos (Real.sqrt_pos.mpr h2pi_pos) (Real.rpow_pos_of_pos (div_pos hn_pos hlog_pos) _)
  have hb_sq : b ^ 2 = 2 * Real.pi * (n : ℝ) / Real.log (n : ℝ) := by
    rw [hb_def, mul_pow, Real.sq_sqrt h2pi_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_pos hn_pos hlog_pos).le]
    norm_num
    ring
  have hsq_bound : |a ^ 2 * Real.log (n : ℝ) - 2 * Real.pi * (n : ℝ)| * (M : ℝ) ≤
      2 * Real.pi * (n : ℝ) := by
    simpa [ha_def, OMA.R_Erdos912_erdos_912_variants_tao_R1.h_eq_legendre_card n] using hN₀ n hn0
  have hdiff_sq : |a ^ 2 - b ^ 2| * (M : ℝ) ≤ b ^ 2 := by
    have hrew : a ^ 2 - b ^ 2 = (a ^ 2 * Real.log (n : ℝ) - 2 * Real.pi * (n : ℝ)) / Real.log (n : ℝ) := by
      rw [hb_sq]
      field_simp
    rw [hrew, abs_div, abs_of_pos hlog_pos, hb_sq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsq_bound hlog_pos.le
  have hab_diff : |a - b| * b ≤ |a ^ 2 - b ^ 2| := by
    have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < a + b)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hkey : |a - b| * (M : ℝ) ≤ b := by
    have hmul : (|a - b| * (M : ℝ)) * b ≤ b * b := by
      calc (|a - b| * (M : ℝ)) * b
          = (|a - b| * b) * (M : ℝ) := by ring
        _ ≤ |a ^ 2 - b ^ 2| * (M : ℝ) := mul_le_mul_of_nonneg_right hab_diff hM_pos.le
        _ ≤ b ^ 2 := hdiff_sq
        _ = b * b := sq b
    exact le_of_mul_le_mul_right hmul hb_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hb_pos.le]
  calc |a - b|
      ≤ (1 / (M : ℝ)) * b := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hM_pos]
        exact hkey
    _ ≤ c * b := mul_le_mul_of_nonneg_right h1M_le hb_pos.le
