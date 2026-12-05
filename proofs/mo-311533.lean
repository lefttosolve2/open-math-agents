import OMAStatements.S_mo_311533
import Mathlib

namespace OMA.Robbins

open Real Filter Topology Stirling

-- Strict form of Robbins step bound from above.
lemma step_lt (m : ℕ) :
    log (stirlingSeq (m + 1)) - log (stirlingSeq (m + 1 + 1)) <
      1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 1 + 1)) := by
  have hs : HasSum _ (log (stirlingSeq (m + 1)) - log (stirlingSeq (m + 1 + 1))) :=
    log_stirlingSeq_sdiff_hasSum m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set r : ℝ := (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hr
  have hrv : r = 1 / (2 * (m : ℝ) + 3) ^ 2 := by
    rw [hr, one_div_pow]; push_cast; congr 1; ring
  have hr0 : 0 < r := by rw [hrv]; positivity
  have hr1 : r < 1 := by
    rw [hrv, div_lt_one (by positivity)]; nlinarith
  have hg : HasSum (fun k : ℕ => r / 3 * r ^ k) (r / 3 * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (r / 3)
  have hle : ∀ k : ℕ, (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1) ≤ r / 3 * r ^ k := by
    intro k
    have h3 : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hp : 0 ≤ r ^ (k + 1) := by positivity
    calc (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1)
        ≤ 1 / 3 * r ^ (k + 1) := mul_le_mul_of_nonneg_right h3 hp
      _ = r / 3 * r ^ k := by ring
  have hlt : (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * r ^ (1 + 1) < r / 3 * r ^ 1 := by
    have : 0 < r ^ 2 := by positivity
    norm_num
    nlinarith
  have key := hasSum_lt (i := 1) (fun k => hle k) hlt hs hg
  have h1r : 1 - r = 4 * ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) / (2 * (m : ℝ) + 3) ^ 2 := by
    rw [hrv]; field_simp; ring
  have hfin : r / 3 * (1 - r)⁻¹ = 1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 1 + 1)) := by
    rw [h1r, hrv]; field_simp; ring
  rw [← hfin]
  exact key

-- Strict lower step bound.
lemma step_gt (m : ℕ) :
    1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 1 + 1) + 1) <
      log (stirlingSeq (m + 1)) - log (stirlingSeq (m + 1 + 1)) := by
  have hs : HasSum _ (log (stirlingSeq (m + 1)) - log (stirlingSeq (m + 1 + 1))) :=
    log_stirlingSeq_sdiff_hasSum m
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  refine lt_of_lt_of_le ?_ h0
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : (1 : ℝ) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) * ((1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2) ^ (0 + 1)
      = 1 / (3 * (2 * (m : ℝ) + 3) ^ 2) := by
    push_cast; field_simp; ring
  have e2 : 1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 1 + 1) + 1)
      = 12 / ((12 * (m : ℝ) + 13) * (12 * (m : ℝ) + 25)) := by
    field_simp; ring
  rw [e2]
  refine lt_of_lt_of_eq ?_ e1.symm
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma log_bounds (m : ℕ) :
    log (√π) + 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) < log (stirlingSeq (m + 1)) ∧
      log (stirlingSeq (m + 1)) < log (√π) + 1 / (12 * ((m + 1 : ℕ) : ℝ)) := by
  push_cast
  have hlim : Tendsto (fun k : ℕ => log (stirlingSeq (k + 1))) atTop (𝓝 (log (√π))) :=
    (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log (by positivity)
  have hz : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · have hv : StrictAnti (fun k : ℕ => log (stirlingSeq (k + 1)) - 1 / (12 * ((k : ℝ) + 1) + 1)) := by
      apply strictAnti_nat_of_succ_lt
      intro k
      have := step_gt k
      push_cast
      linarith
    have hvl : Tendsto (fun k : ℕ => log (stirlingSeq (k + 1)) - 1 / (12 * ((k : ℝ) + 1) + 1))
        atTop (𝓝 (log (√π))) := by
      have h1 : Tendsto (fun k : ℕ => 1 / (12 * ((k : ℝ) + 1) + 1)) atTop (𝓝 0) := by
        refine squeeze_zero (fun k => by positivity) (fun k => ?_) hz
        apply one_div_le_one_div_of_le (by positivity)
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      simpa using hlim.sub h1
    have h1 := hv (Nat.lt_succ_self m)
    have h2 := hv.antitone.le_of_tendsto hvl (m + 1)
    beta_reduce at h1 h2
    linarith
  · have hu : StrictMono (fun k : ℕ => log (stirlingSeq (k + 1)) - 1 / (12 * ((k : ℝ) + 1))) := by
      apply strictMono_nat_of_lt_succ
      intro k
      have := step_lt k
      push_cast
      linarith
    have hul : Tendsto (fun k : ℕ => log (stirlingSeq (k + 1)) - 1 / (12 * ((k : ℝ) + 1)))
        atTop (𝓝 (log (√π))) := by
      have h1 : Tendsto (fun k : ℕ => 1 / (12 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
        refine squeeze_zero (fun k => by positivity) (fun k => ?_) hz
        apply one_div_le_one_div_of_le (by positivity)
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      simpa using hlim.sub h1
    have h1 := hu (Nat.lt_succ_self m)
    have h2 := hu.monotone.ge_of_tendsto hul (m + 1)
    beta_reduce at h1 h2
    linarith

lemma shape (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ) + c) =
      √π * exp c * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he : exp (n : ℝ) ≠ 0 := (exp_pos _).ne'
  rw [Real.rpow_add hn0, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.exp_add, Real.exp_neg,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow,
    ← Real.exp_nat_mul, mul_one]
  field_simp

end OMA.Robbins

open Real

theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2⟩ := OMA.Robbins.log_bounds m
  have hs : 0 < Stirling.stirlingSeq (m + 1) := Stirling.stirlingSeq'_pos m
  have hD : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by positivity
  have hfac : ((m + 1).factorial : ℝ) = Stirling.stirlingSeq (m + 1) *
      (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1)) := by
    rw [Stirling.stirlingSeq]
    exact (div_mul_cancel₀ _ hD.ne').symm
  have hpi : 0 < √π := by positivity
  rw [OMA.Robbins.shape _ hn, OMA.Robbins.shape _ hn, hfac]
  constructor
  · apply mul_lt_mul_of_pos_right _ hD
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_add, Real.exp_log hpi, Real.exp_log hs] at this
  · apply mul_lt_mul_of_pos_right _ hD
    have := Real.exp_lt_exp.mpr h2
    rwa [Real.exp_add, Real.exp_log hpi, Real.exp_log hs] at this
