import OMAReductions.R_Erdos683_erdos_683_variant_exp_sqrt_R1

-- Step Erdos683.erdos_683.variant.exp_sqrt.R1.H1: hypothesis H1 of reduction Erdos683.erdos_683.variant.exp_sqrt.R1
-- Credit: @shenxicao
import Mathlib

open scoped Classical

theorem OMA.prime_le_P {n k p : ℕ} (hkn : k ≤ n) (hp : p.Prime) (hdvd : p ∣ n.choose k) :
    p ≤ Erdos683.P n k := by
  unfold Erdos683.P
  have hpos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hmem : p ∈ (n.choose k).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hpos⟩
  exact Finset.le_sup (f := id) hmem

theorem OMA.two_le_choose {n k : ℕ} (hk : 0 < k) (hkn : k < n) : 2 ≤ n.choose k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show j ≤ m by omega)
  have h2 := Nat.choose_pos (show j + 1 ≤ m by omega)
  omega

theorem OMA.solution : OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1.H1 := by
  rintro ⟨C, K₀, hC, h⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hK1 : (0 : ℝ) < (K₀ : ℝ) + 1 := by positivity
  set c : ℝ := Real.log 2 / (4 * C * ((K₀ : ℝ) + 1)) with hcdef
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  rintro n k ⟨hk0, hkn2⟩
  have h2k : 2 * k ≤ n := by omega
  have hkn : k ≤ n := by omega
  suffices hs : ∃ p, p.Prime ∧ p ∣ n.choose k ∧
      min ((n - k + 1 : ℕ) : ℝ) (Real.exp (c * Real.sqrt k)) < p by
    obtain ⟨p, hp, hd, hlt⟩ := hs
    exact lt_of_lt_of_le hlt (by exact_mod_cast OMA.prime_le_P hkn hp hd)
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  by_cases hK : K₀ ≤ k
  · obtain ⟨p, hp, hd, hcase⟩ := h n k hK h2k
    refine ⟨p, hp, hd, ?_⟩
    rcases hcase with hlt | hpow
    · exact lt_of_le_of_lt (min_le_left _ _) (by exact_mod_cast hlt)
    · apply lt_of_le_of_lt (min_le_right _ _)
      set s := Nat.sqrt k with hsdef
      set q := s / C with hqdef
      have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
      have hks : k < (s + 1) ^ 2 := Nat.lt_succ_sqrt' k
      have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      have hksR : (k : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast hks
      have hsq : Real.sqrt k < 2 * s := by
        rw [Real.sqrt_lt' (by positivity)]
        nlinarith
      have hqs : s < C * (q + 1) := Nat.lt_mul_div_succ s (by omega)
      have hqsR : (s : ℝ) < C * ((q : ℝ) + 1) := by exact_mod_cast hqs
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hpq : (2 : ℝ) ^ q ≤ p := by exact_mod_cast hpow
      have hlogp : Real.log 2 * ((q : ℝ) + 1) / 2 ≤ Real.log p := by
        have h1 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
        have h2 : (q : ℝ) * Real.log 2 ≤ Real.log p := by
          have := Real.log_le_log (by positivity) hpq
          rwa [Real.log_pow] at this
        nlinarith
      have hcs1 : c * Real.sqrt k < c * (2 * (C * ((q : ℝ) + 1))) :=
        mul_lt_mul_of_pos_left (by linarith) hc
      have hcs2 : c * (2 * (C * ((q : ℝ) + 1))) =
          Real.log 2 * ((q : ℝ) + 1) / (2 * ((K₀ : ℝ) + 1)) := by
        rw [hcdef]; field_simp; ring
      have hcs3 : Real.log 2 * ((q : ℝ) + 1) / (2 * ((K₀ : ℝ) + 1)) ≤
          Real.log 2 * ((q : ℝ) + 1) / 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        have : (0 : ℝ) ≤ K₀ := by positivity
        linarith
      calc Real.exp (c * Real.sqrt k) < Real.exp (Real.log p) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ = p := Real.exp_log (by positivity)
  · push_neg at hK
    have hch : 2 ≤ n.choose k := OMA.two_le_choose hk0 (by omega)
    have hp : (n.choose k).minFac.Prime := Nat.minFac_prime (by omega)
    refine ⟨_, hp, Nat.minFac_dvd _, ?_⟩
    apply lt_of_le_of_lt (min_le_right _ _)
    have hp2 : (2 : ℝ) ≤ ((n.choose k).minFac : ℝ) := by exact_mod_cast hp.two_le
    have hsk : Real.sqrt k ≤ k := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hkK : (k : ℝ) ≤ K₀ := by exact_mod_cast hK.le
    have hcK : c * (K₀ : ℝ) < Real.log 2 := by
      rw [hcdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ K₀ := by positivity
      have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have hK4 : (K₀ : ℝ) < 4 * C * ((K₀ : ℝ) + 1) := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left hK4 hlog2]
    have hlt : c * Real.sqrt k < Real.log 2 := by
      have := mul_le_mul_of_nonneg_left (hsk.trans hkK) hc.le
      linarith
    calc Real.exp (c * Real.sqrt k) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ _ := hp2
