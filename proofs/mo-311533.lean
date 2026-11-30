import OMAStatements.S_mo_311533
import Mathlib

open Real Filter Topology

theorem OMA.d311533_lower (m : ℕ) :
    1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) <
      log (Stirling.stirlingSeq (m + 1)) - log (Stirling.stirlingSeq (m + 2)) := by
  have hs := Stirling.log_stirlingSeq_sdiff_hasSum m
  set r : ℝ := (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle
  have e0 : (1 : ℝ) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) * r ^ (0 + 1) = r / 3 := by
    push_cast; ring
  have e1 : (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * r ^ (1 + 1) = r ^ 2 / 5 := by
    push_cast; ring
  rw [e0, e1] at hle
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : 1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) ≤ r / 3 := by
    rw [hr]
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity), div_pow, one_pow, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    ring_nf
    nlinarith
  have : 0 < r ^ 2 / 5 := by positivity
  linarith

theorem OMA.d311533_upper (m : ℕ) :
    log (Stirling.stirlingSeq (m + 1)) - log (Stirling.stirlingSeq (m + 2)) <
      1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
  have hs := Stirling.log_stirlingSeq_sdiff_hasSum m
  set r : ℝ := (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr1 : r < 1 := by
    rw [hr]
    push_cast
    rw [div_pow, one_pow, div_lt_one (by positivity)]
    nlinarith
  have hg : HasSum (fun k : ℕ => r / 3 * r ^ k) (r / 3 * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (r / 3)
  have hfg : ∀ k : ℕ, (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * (r ^ 2) ^ 0 * r ^ (k + 1) ≤
      r / 3 * r ^ k := by
    intro k
    rw [pow_zero, mul_one, pow_succ]
    have hk : (3 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h1 : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hk
    have hp : 0 ≤ r ^ k * r := by positivity
    calc (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * (r ^ k * r) ≤ 1 / 3 * (r ^ k * r) :=
          mul_le_mul_of_nonneg_right h1 hp
      _ = r / 3 * r ^ k := by ring
  have hs' : HasSum (fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * (r ^ 2) ^ 0 *
      r ^ (k + 1)) (log (Stirling.stirlingSeq (m + 1)) - log (Stirling.stirlingSeq (m + 2))) := by
    simpa only [pow_zero, mul_one] using hs
  have hlt1 : (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * (r ^ 2) ^ 0 * r ^ (1 + 1) <
      r / 3 * r ^ 1 := by
    push_cast
    nlinarith
  have hlt := hasSum_lt hfg hlt1 hs' hg
  have hval : r / 3 * (1 - r)⁻¹ = 1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
    rw [hr]
    push_cast
    have hA : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
    have hB : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hC : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h1m : (1 : ℝ) - (1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2 =
        4 * ((m : ℝ) + 1) * ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1) + 1) ^ 2 := by
      field_simp
      ring
    rw [h1m, inv_div, div_pow, one_pow]
    have hA' : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := hA.ne'
    have hB' : ((m : ℝ) + 1) ≠ 0 := hB.ne'
    have hC' : ((m : ℝ) + 2) ≠ 0 := hC.ne'
    field_simp
    ring
  linarith

theorem OMA.lim311533 :
    Tendsto (fun m : ℕ => log (Stirling.stirlingSeq (m + 1))) atTop (𝓝 (log √π)) := by
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  exact h.log (by positivity)

theorem OMA.zero311533 (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun m : ℕ => 1 / (12 * ((m : ℝ) + 1) + c)) atTop (𝓝 0) := by
  apply squeeze_zero (fun m => by positivity) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem OMA.key311533 (m : ℕ) :
    1 / (12 * ((m : ℝ) + 1) + 1) < log (Stirling.stirlingSeq (m + 1)) - log √π ∧
      log (Stirling.stirlingSeq (m + 1)) - log √π < 1 / (12 * ((m : ℝ) + 1)) := by
  constructor
  · let b : ℕ → ℝ := fun k => log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k : ℝ) + 1) + 1)
    have hstep : ∀ k, b (k + 1) < b k := by
      intro k
      have := OMA.d311533_lower k
      simp only [b]
      push_cast
      have e : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
      rw [e]
      linarith
    have hanti : Antitone b := antitone_nat_of_succ_le fun k => (hstep k).le
    have hlim : Tendsto b atTop (𝓝 (log √π)) := by
      have := OMA.lim311533.sub (OMA.zero311533 1 zero_le_one)
      simpa [b] using this
    have h1 := hanti.le_of_tendsto hlim (m + 1)
    have h2 := hstep m
    simp only [b] at h1 h2
    linarith
  · let c : ℕ → ℝ := fun k => log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k : ℝ) + 1))
    have hstep : ∀ k, c k < c (k + 1) := by
      intro k
      have := OMA.d311533_upper k
      simp only [c]
      push_cast
      have e : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
      rw [e]
      linarith
    have hmono : Monotone c := monotone_nat_of_le_succ fun k => (hstep k).le
    have hlim : Tendsto c atTop (𝓝 (log √π)) := by
      have h0 := OMA.zero311533 0 le_rfl
      simp only [add_zero] at h0
      have := OMA.lim311533.sub h0
      simpa [c] using this
    have h1 := hmono.ge_of_tendsto hlim (m + 1)
    have h2 := hstep m
    simp only [c] at h1 h2
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hlo, hhi⟩ := OMA.key311533 m
  have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hDpos : (0 : ℝ) < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
    positivity
  have hspos : 0 < Stirling.stirlingSeq (m + 1) := Stirling.stirlingSeq'_pos m
  have hsx : Stirling.stirlingSeq (m + 1) =
      √π * exp (log (Stirling.stirlingSeq (m + 1)) - log √π) := by
    rw [exp_sub, exp_log hspos, exp_log (by positivity)]
    field_simp
  have hdef : Stirling.stirlingSeq (m + 1) = (((m + 1).factorial : ℕ) : ℝ) /
      (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) := rfl
  have hfact : (((m + 1).factorial : ℕ) : ℝ) =
      √π * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) *
        exp (log (Stirling.stirlingSeq (m + 1)) - log √π) := by
    set y := exp (log (Stirling.stirlingSeq (m + 1)) - log √π) with hy
    rw [hdef, div_eq_iff hDpos.ne'] at hsx
    rw [hsx]
    ring
  have hE : ∀ c : ℝ, √(2 * π) * ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) *
      exp (-((m + 1 : ℕ) : ℝ) + c) =
      √π * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) * exp c := by
    intro c
    rw [rpow_add hNpos, rpow_natCast, ← sqrt_eq_rpow, exp_add, exp_neg, ← exp_one_pow,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ((m + 1 : ℕ) : ℝ), div_pow]
    field_simp
  have hc1 : (1 : ℝ) / (12 * ((m + 1 : ℕ) : ℝ) + 1) = 1 / (12 * ((m : ℝ) + 1) + 1) := by
    push_cast; ring
  have hc2 : (1 : ℝ) / (12 * ((m + 1 : ℕ) : ℝ)) = 1 / (12 * ((m : ℝ) + 1)) := by
    push_cast; ring
  rw [hfact, hE, hE, hc1, hc2]
  have hP : 0 < √π * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) := by
    positivity
  exact ⟨mul_lt_mul_of_pos_left (exp_lt_exp.mpr hlo) hP,
    mul_lt_mul_of_pos_left (exp_lt_exp.mpr hhi) hP⟩
