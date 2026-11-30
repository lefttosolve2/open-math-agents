import OMAStatements.S_mo_336959
import Mathlib

/-!
# Proof for mo-336959 (MathOverflow 336959)

AI-assisted (Claude). Credit: @timlantin.

The phase `exp (i π log log k)` varies slowly. For `3 ≤ n` and `n / log n ≤ k ≤ n`,
`log log n - log log k ≤ (log n - log k) / log k ≤ 2 log log n / log n`, and
`‖exp (i a) - exp (i b)‖ ≤ |a - b|`. At most `n / log n + 1` indices lie below
`n / log n`, each contributing at most `2`. Hence
`‖partialSum n / n - phase n‖ ≤ 2 / log n + 3 / n + 2 π log log n / log n → 0`.
If `partialSum` had a finite limit then `partialSum n / n → 0`, forcing
`phase n → 0`, which contradicts `‖phase n‖ = 1`.
-/

namespace OMA.P336959

open OMA.S_mo_336959 Filter
open scoped Topology

theorem norm_phase (n : ℕ) : ‖phase n‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exp_diff (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have : Complex.I * (b : ℂ) + Complex.I * ((a - b : ℝ) : ℂ) = Complex.I * (a : ℂ) := by
      push_cast; ring
    rw [this]
  rw [h, norm_mul]
  have h1 : ‖Complex.exp (Complex.I * (b : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

theorem log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  have := Real.log_two_lt_d9
  linarith

theorem phase_diff {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ‖phase k - phase n‖ ≤ Real.pi * ((Real.log n - Real.log k) / Real.log k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hlk : 0 < Real.log k := Real.log_pos (by linarith)
  have hln : Real.log k ≤ Real.log n := Real.log_le_log (by linarith) hkn'
  have hll : Real.log (Real.log k) ≤ Real.log (Real.log n) := Real.log_le_log hlk hln
  have h1 : Real.log (Real.log n) - Real.log (Real.log k) ≤
      (Real.log n - Real.log k) / Real.log k := by
    rw [← Real.log_div (by linarith) hlk.ne', sub_div, div_self hlk.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hlk)
  unfold phase
  refine (exp_diff _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le

theorem key {n : ℕ} (hn : 3 ≤ n) :
    ‖partialSum n / (n : ℂ) - phase n‖ ≤
      2 / Real.log n + 3 / n + (2 * Real.pi) * (Real.log (Real.log n) / Real.log n) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log n := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log L := ⟨_, rfl⟩
  rw [← hL, ← hl]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hnpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < L := by linarith
  have hl0 : 0 ≤ l := hl ▸ Real.log_nonneg hL1
  have hl2 : l ≤ L / 2 := hl ▸ log_le_half hLpos
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (n : ℝ) / L := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = Real.pi * (2 * l / L) := ⟨_, rfl⟩
  have hMpos : 0 < M := hMdef ▸ div_pos hnpos hLpos
  have hG : 0 ≤ G :=
    hGdef ▸ mul_nonneg Real.pi_pos.le (div_nonneg (by linarith) hLpos.le)
  have hpt : ∀ k ∈ Finset.Icc 2 n,
      ‖phase k - phase n‖ ≤ (if (k : ℝ) < M then (2 : ℝ) else 0) + G := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    split_ifs with h
    · calc ‖phase k - phase n‖ ≤ ‖phase k‖ + ‖phase n‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_phase, norm_phase]; norm_num
        _ ≤ 2 + G := by linarith
    · rw [zero_add, hGdef]
      refine (phase_diff hk.1 hk.2).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      have hMk : M ≤ k := not_lt.mp h
      have h3 : L - l ≤ Real.log k := by
        have := Real.log_le_log hMpos hMk
        rw [hMdef, Real.log_div hnpos.ne' hLpos.ne', ← hL, ← hl] at this
        exact this
      have h4 : 0 < Real.log k := by linarith
      rw [← hL, div_le_div_iff₀ h4 hLpos]
      have e1 : (L - Real.log k) * L ≤ l * L :=
        mul_le_mul_of_nonneg_right (by linarith) hLpos.le
      have e2 : l * (L / 2) ≤ l * Real.log k :=
        mul_le_mul_of_nonneg_left (by linarith) hl0
      nlinarith
  have hsum : ∑ k ∈ Finset.Icc 2 n, ‖phase k - phase n‖ ≤ 2 * (M + 1) + n * G := by
    calc ∑ k ∈ Finset.Icc 2 n, ‖phase k - phase n‖
        ≤ ∑ k ∈ Finset.Icc 2 n, ((if (k : ℝ) < M then (2 : ℝ) else 0) + G) :=
          Finset.sum_le_sum hpt
      _ = 2 * (((Finset.Icc 2 n).filter (fun k : ℕ => (k : ℝ) < M)).card : ℝ)
            + ((Finset.Icc 2 n).card : ℝ) * G := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 2 * (M + 1) + n * G := by
          have hc1 : (((Finset.Icc 2 n).filter (fun k : ℕ => (k : ℝ) < M)).card : ℝ)
              ≤ M + 1 := by
            have hsub : (Finset.Icc 2 n).filter (fun k : ℕ => (k : ℝ) < M) ⊆
                Finset.range ⌈M⌉₊ := by
              intro k hk
              rw [Finset.mem_filter] at hk
              exact Finset.mem_range.mpr (Nat.lt_ceil.mpr hk.2)
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_range] at hcard
            calc (((Finset.Icc 2 n).filter (fun k : ℕ => (k : ℝ) < M)).card : ℝ)
                ≤ (⌈M⌉₊ : ℝ) := by exact_mod_cast hcard
              _ ≤ M + 1 := (Nat.ceil_lt_add_one hMpos.le).le
          have hc2 : (((Finset.Icc 2 n).card : ℕ) : ℝ) ≤ n := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 2 ≤ n)
          have := mul_le_mul_of_nonneg_right hc2 hG
          linarith
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hid : partialSum n / (n : ℂ) - phase n =
      (∑ k ∈ Finset.Icc 2 n, (phase k - phase n) - phase n) / (n : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hc : ((n + 1 - 2 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [show n + 1 - 2 = n - 1 by omega, Nat.cast_sub (by omega)]; simp
    rw [hc]; unfold partialSum; field_simp; ring
  rw [hid, norm_div, Complex.norm_natCast, div_le_iff₀ hnpos]
  calc ‖∑ k ∈ Finset.Icc 2 n, (phase k - phase n) - phase n‖
      ≤ ‖∑ k ∈ Finset.Icc 2 n, (phase k - phase n)‖ + ‖phase n‖ := norm_sub_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 2 n, ‖phase k - phase n‖ + 1 := by
        rw [norm_phase]; linarith [norm_sum_le (Finset.Icc 2 n) (fun k => phase k - phase n)]
    _ ≤ 2 * (M + 1) + n * G + 1 := by linarith
    _ = (2 / L + 3 / n + 2 * Real.pi * (l / L)) * n := by
        rw [hMdef, hGdef]; field_simp; ring

theorem partB :
    Tendsto (fun n : ℕ => partialSum n / (n : ℂ) - phase n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h2 : Tendsto (fun n : ℕ => (3 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3 : Tendsto (fun n : ℕ => (2 * Real.pi) *
      (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 ((2 * Real.pi) * 0)) :=
    (h0.comp hlog).const_mul (2 * Real.pi)
  have hb := (h1.add h2).add h3
  simp only [add_zero, mul_zero] at hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact key hn

theorem partA : ¬ ∃ z : ℂ, Tendsto partialSum atTop (𝓝 z) := by
  rintro ⟨z, hz⟩
  have hinv : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hdiv : Tendsto (fun n : ℕ => partialSum n / (n : ℂ)) atTop (𝓝 0) := by
    have := hz.mul hinv
    simpa [div_eq_mul_inv] using this
  have hph : Tendsto (fun n : ℕ => phase n) atTop (𝓝 0) := by
    have := hdiv.sub partB
    simpa using this
  have hnorm := hph.norm
  simp only [norm_phase, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end OMA.P336959

theorem OMA.solution : type_of% @OMA.S_mo_336959.main := ⟨OMA.P336959.partA, OMA.P336959.partB⟩
