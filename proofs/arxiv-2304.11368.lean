import OMAStatements.S_arxiv_2304_11368
import Mathlib

open OMA.S_arxiv_2304_11368

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11368.main := by
  intro k σ β hσ hβ
  have hσ_pos : 0 < σ := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine ⟨max 1 ((4 * σ / β) ^ σ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro m ε hm hε _hε_le i ρ x hi hρ0 hρσ hx
  set q₀ : ℝ := 1 - (1 - ε) * (i : ℝ) / (m : ℝ)
  set q₁ : ℝ := 1 - (1 - ε) * ((i + 1 : ℕ) : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hε_lt1 : ε < 1 := by
    have h4 : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * m)
    have hinv : ((2 * m : ℕ) : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
    linarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
  have hq₁_ge : (m : ℝ)⁻¹ ≤ q₁ := by
    have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
      have hnat : ((i + 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : i + 1 + 1 ≤ m)
      linarith
    have hmul : (1 - ε) * ((i + 1 : ℕ) : ℝ) ≤ 1 * ((m : ℝ) - 1) :=
      mul_le_mul (by linarith) hi1 (by positivity) (by positivity)
    have hdiv : (1 - ε) * ((i + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have hinv_eq : 1 - ((m : ℝ) - 1) / (m : ℝ) = (m : ℝ)⁻¹ := by
      field_simp
      ring
    dsimp [q₁]
    linarith
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (inv_pos.mpr hm_pos) hq₁_ge
  have hq_diff : q₀ - q₁ = (1 - ε) / (m : ℝ) := by
    dsimp [q₀, q₁]
    push_cast
    ring
  have hq₁_lt_q₀ : q₁ < q₀ := by linarith [div_pos h1ε_pos hm_pos]
  have hq₀_pos : 0 < q₀ := lt_trans hq₁_pos hq₁_lt_q₀
  have hq₀_le1 : q₀ ≤ 1 := by
    dsimp [q₀]
    have : 0 ≤ (1 - ε) * (i : ℝ) / (m : ℝ) := by positivity
    linarith
  have hq_diff_le : q₀ - q₁ ≤ (m : ℝ)⁻¹ := by
    rw [hq_diff, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hq₀_le_2q₁ : q₀ ≤ 2 * q₁ := by linarith
  have hnode_eq :
      fineNode σ ε β m (i + 1) - fineNode σ ε β m i =
        (σ * ε / β) * Real.log (q₀ / q₁) := by
    dsimp [fineNode]
    change -(σ * ε / β) * Real.log q₁ - (-(σ * ε / β) * Real.log q₀) =
      (σ * ε / β) * Real.log (q₀ / q₁)
    rw [Real.log_div hq₀_pos.ne' hq₁_pos.ne']
    ring
  have hstep_nonneg : 0 ≤ fineNode σ ε β m (i + 1) - fineNode σ ε β m i := by
    rw [hnode_eq]
    have h1 : 1 ≤ q₀ / q₁ := (one_le_div hq₁_pos).mpr hq₁_lt_q₀.le
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  have hstep_le :
      fineNode σ ε β m (i + 1) - fineNode σ ε β m i ≤
        (2 * σ / β) * ε * ((2 * m : ℕ) : ℝ)⁻¹ / q₁ := by
    rw [hnode_eq]
    have hlog : Real.log (q₀ / q₁) ≤ q₀ / q₁ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq₀_pos hq₁_pos)
    have hfrac : q₀ / q₁ - 1 ≤ (m : ℝ)⁻¹ / q₁ := by
      have : q₀ / q₁ - 1 = (q₀ - q₁) / q₁ := by
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_right hq_diff_le hq₁_pos.le
    have hmul := mul_le_mul_of_nonneg_left (hlog.trans hfrac) (show 0 ≤ σ * ε / β by positivity)
    have heq : (σ * ε / β) * ((m : ℝ)⁻¹ / q₁) = (2 * σ / β) * ε * ((2 * m : ℕ) : ℝ)⁻¹ / q₁ := by
      push_cast
      field_simp
    linarith
  have hrpow_step :
      (fineNode σ ε β m (i + 1) - fineNode σ ε β m i) ^ ρ ≤
        (2 * σ / β) ^ ρ * ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ / q₁ ^ ρ := by
    have h1 := Real.rpow_le_rpow hstep_nonneg hstep_le hρ0
    rw [Real.div_rpow (by positivity) hq₁_pos.le,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h1
    exact h1
  have hexp_arg : -β * x / ε ≤ σ * Real.log q₀ := by
    have h1 : -(σ * ε / β) * Real.log q₀ ≤ x := hx.1
    have h2 : 0 ≤ (β / ε) * (x - -(σ * ε / β) * Real.log q₀) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h1)
    have h3 : (β / ε) * (x - -(σ * ε / β) * Real.log q₀) = σ * Real.log q₀ - (-β * x / ε) := by
      field_simp
      ring
    linarith
  have hexp_le : Real.exp (-β * x / ε) ≤ q₀ ^ σ := by
    calc Real.exp (-β * x / ε)
        ≤ Real.exp (σ * Real.log q₀) := Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (Real.log q₀ * σ) := by ring_nf
      _ = q₀ ^ σ := (Real.rpow_def_of_pos hq₀_pos σ).symm
  have hq_ratio : q₀ ^ σ / q₁ ^ ρ ≤ (2 : ℝ) ^ ρ := by
    have hq₁_rpow_pos : 0 < q₁ ^ ρ := Real.rpow_pos_of_pos hq₁_pos ρ
    have h1 : q₀ ^ σ ≤ q₀ ^ ρ := Real.rpow_le_rpow_of_exponent_ge hq₀_pos hq₀_le1 hρσ
    have h2 : q₀ ^ ρ ≤ (2 * q₁) ^ ρ := Real.rpow_le_rpow hq₀_pos.le hq₀_le_2q₁ hρ0
    rw [Real.mul_rpow (by norm_num) hq₁_pos.le] at h2
    exact (div_le_iff₀ hq₁_rpow_pos).mpr (h1.trans h2)
  have hc_bound : (4 * σ / β) ^ ρ ≤ max 1 ((4 * σ / β) ^ σ) := by
    rcases le_or_gt (4 * σ / β) 1 with hle | hlt
    · exact (Real.rpow_le_one (by positivity) hle hρ0).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hlt.le hρσ).trans (le_max_right _ _)
  have h_nonneg_epsm : 0 ≤ ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ := by positivity
  calc (fineNode σ ε β m (i + 1) - fineNode σ ε β m i) ^ ρ * Real.exp (-β * x / ε)
      ≤ ((2 * σ / β) ^ ρ * ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ / q₁ ^ ρ) * q₀ ^ σ := by
        exact mul_le_mul hrpow_step hexp_le (Real.exp_pos _).le (by positivity)
    _ = ((2 * σ / β) ^ ρ * (q₀ ^ σ / q₁ ^ ρ)) * (ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ) := by
        ring
    _ ≤ ((2 * σ / β) ^ ρ * (2 : ℝ) ^ ρ) * (ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ) := by
        refine mul_le_mul_of_nonneg_right ?_ h_nonneg_epsm
        exact mul_le_mul_of_nonneg_left hq_ratio (by positivity)
    _ = (4 * σ / β) ^ ρ * (ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ) := by
        rw [← Real.mul_rpow (by positivity) (by norm_num)]
        have : (2 * σ / β) * 2 = 4 * σ / β := by ring
        rw [this]
    _ ≤ max 1 ((4 * σ / β) ^ σ) * (ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ) :=
        mul_le_mul_of_nonneg_right hc_bound h_nonneg_epsm
    _ = max 1 ((4 * σ / β) ^ σ) * ε ^ ρ * (((2 * m : ℕ) : ℝ)⁻¹) ^ ρ := by ring
