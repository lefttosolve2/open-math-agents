import OMAReductions.R_Erdos995_erdos_995_R1
import Mathlib

/-! Proof of Erdos995.erdos_995.R1.H1.
Normalizes `f ∈ L²([0, 1])` by `M = (eLpNorm f 2 μ).toReal + 1 > 0` so `eLpNorm (M⁻¹ • f) 2 μ ≤ 1`,
and uses `Nat.log 2 (Nat.log 2 N) ≤ 4 * Real.log (Real.log N)` for `N ≥ 16` to recover
`IsLittleO atTop (partialSum n f α) (fun N => N * √(log (log N)))`. -/

open MeasureTheory Filter Asymptotics Set

private lemma nat_log2_le_two_mul_log {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 m)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  nlinarith

private lemma nat_log2_log2_le {N : ℕ} (hN : 16 ≤ N) :
    (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ 4 * Real.log (Real.log (N : ℝ)) := by
  have hlogN_ge : 4 ≤ Nat.log 2 N := by
    rw [Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : N ≠ 0)]
    omega
  have h1 : (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ 2 * Real.log (Nat.log 2 N : ℝ) :=
    nat_log2_le_two_mul_log (by omega)
  have h2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) :=
    nat_log2_le_two_mul_log (by omega)
  have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    exact Real.log_pos this
  have h3 : Real.log (Nat.log 2 N : ℝ) ≤ Real.log (2 * Real.log (N : ℝ)) :=
    Real.log_le_log (by exact_mod_cast (show 0 < Nat.log 2 N by omega)) h2
  rw [Real.log_mul (by norm_num) hlogN_pos.ne'] at h3
  have hlog2_le : Real.log 2 ≤ Real.log (Real.log (N : ℝ)) := by
    apply Real.log_le_log (by norm_num)
    have h16 : (2 : ℝ) ^ 4 ≤ (N : ℝ) := by
      have : (16 : ℕ) ≤ N := hN
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hlog16 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at hlog16
    have := Real.log_two_gt_d9
    norm_num at hlog16
    linarith
  linarith

theorem OMA.solution : OMA.R_Erdos995_erdos_995_R1.H1 := by
  intro hunit n hn f hf hint
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  set M : ℝ := (eLpNorm f 2 μ).toReal + 1
  have hM_pos : 0 < M := by positivity
  let g : ℝ → ℝ := fun x => M⁻¹ * f x
  have hg_mem : MemLp g 2 μ := hf.const_mul M⁻¹
  have hg_norm : eLpNorm g 2 μ ≤ 1 := by
    have hmul : eLpNorm g 2 μ = ENNReal.ofReal ‖M⁻¹‖ * eLpNorm f 2 μ := by
      rw [ofReal_norm]
      exact eLpNorm_const_smul M⁻¹ f 2 μ
    rw [hmul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    have hlt : eLpNorm f 2 μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
    have hfle : eLpNorm f 2 μ ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal hlt]
      exact ENNReal.ofReal_le_ofReal (by simp [M])
    calc ENNReal.ofReal M⁻¹ * eLpNorm f 2 μ
        ≤ ENNReal.ofReal M⁻¹ * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal (M⁻¹ * M) := (ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)).symm
      _ = 1 := by rw [inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
  have hg_int : ∫ x in (0 : ℝ)..1, g x = 0 := by
    simp only [g, intervalIntegral.integral_const_mul, hint, mul_zero]
  have hps : ∀ α N, Erdos995.partialSum n g α N = M⁻¹ * Erdos995.partialSum n f α N := by
    intro α N
    simp only [Erdos995.partialSum, g, Finset.mul_sum]
  filter_upwards [hunit n hn g hg_mem hg_norm hg_int] with α hα
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℕ := max 1 (Nat.ceil (2 * M / c))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge : 2 * M / c ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (2 * M / c)))
  obtain ⟨N₀, hN₀⟩ := hα K hK1
  refine eventually_atTop.mpr ⟨max N₀ 16, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hsq := hN₀ N hN0
  rw [hps] at hsq
  have hll_le : (Nat.log 2 (Nat.log 2 N) : ℝ) ≤ 4 * Real.log (Real.log (N : ℝ)) :=
    nat_log2_log2_le hN16
  have hll_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := by
    have hlog2 := Real.log_two_gt_d9
    have h16 : (2 : ℝ) ^ 4 ≤ (N : ℝ) := by
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      linarith
    have hlog16 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at hlog16
    norm_num at hlog16
    exact Real.log_nonneg (by linarith)
  have hbound_sq :
      ((K : ℝ) * M⁻¹ * |Erdos995.partialSum n f α N|) ^ 2 ≤
        (2 * (N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ^ 2 := by
    have h1 : ((K : ℝ) * M⁻¹ * |Erdos995.partialSum n f α N|) ^ 2 =
        (K : ℝ) ^ 2 * (M⁻¹ * Erdos995.partialSum n f α N) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    have h2 : (2 * (N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ^ 2 =
        (N : ℝ) ^ 2 * (4 * Real.log (Real.log (N : ℝ))) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hll_nonneg]
      ring
    rw [h1, h2]
    exact le_trans hsq (mul_le_mul_of_nonneg_left hll_le (sq_nonneg _))
  have hlin :
      (K : ℝ) * M⁻¹ * |Erdos995.partialSum n f α N| ≤
        2 * (N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))) := by
    have hrhs : 0 ≤ 2 * (N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))) := by positivity
    nlinarith [sq_nonneg ((K : ℝ) * M⁻¹ * |Erdos995.partialSum n f α N| -
      2 * (N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))))]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h2M_le : 2 * M ≤ c * (K : ℝ) := by linarith [(div_le_iff₀ hc).mp hK_ge]
  have hnorm_rhs : ‖(N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)))‖ =
      (N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))) :=
    Real.norm_of_nonneg (by positivity)
  rw [Real.norm_eq_abs, hnorm_rhs]
  have hstep : (K : ℝ) * |Erdos995.partialSum n f α N| ≤
      2 * M * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)))) := by
    have := mul_le_mul_of_nonneg_left hlin hM_pos.le
    have hl : M * ((K : ℝ) * M⁻¹ * |Erdos995.partialSum n f α N|) =
        (K : ℝ) * |Erdos995.partialSum n f α N| := by
      field_simp [hM_pos.ne']
    linarith
  have hstep2 : (K : ℝ) * |Erdos995.partialSum n f α N| ≤
      (K : ℝ) * (c * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))))) := by
    calc (K : ℝ) * |Erdos995.partialSum n f α N|
        ≤ 2 * M * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)))) := hstep
      _ ≤ (c * (K : ℝ)) * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_right h2M_le (by positivity)
      _ = (K : ℝ) * (c * ((N : ℝ) * Real.sqrt (Real.log (Real.log (N : ℝ))))) := by ring
  exact le_of_mul_le_mul_left hstep2 hK_pos
