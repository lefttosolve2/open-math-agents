import OMAReductions.R_Erdos996_erdos_996_R1
import Mathlib

-- Proof of Erdos996.erdos_996.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos996.erdos_996.R1.H1`

Shows `Tendsto (fun k : ℕ => log (log (log k))) atTop atTop`, whence `1 ≤ log (log (log k))`
eventually. For any `C > 0` and integer `m = ⌈C⌉₊ + 1 ≥ 1`, `C ≤ m` gives
`1 / (log log log k)^m =O[atTop] 1 / (log log log k)^C`, establishing the exact equivalence.
-/

namespace OMA.P_Erdos996_erdos_996_R1_H1

open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real Erdos996

private lemma rpow_inv_isBigO_of_le {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    (fun k : ℕ => 1 / (log (log (log (k : ℝ)))) ^ C₂) =O[atTop]
    (fun k : ℕ => 1 / (log (log (log (k : ℝ)))) ^ C₁) := by
  have htend : Tendsto (fun k : ℕ => log (log (log (k : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [tendsto_atTop.mp htend 1] with k hk
  have hk_pos : 0 < log (log (log (k : ℝ))) := by linarith
  have hpow : (log (log (log (k : ℝ)))) ^ C₁ ≤ (log (log (log (k : ℝ)))) ^ C₂ :=
    Real.rpow_le_rpow_of_exponent_le hk hC
  have hdiv : 1 / (log (log (log (k : ℝ)))) ^ C₂ ≤ 1 / (log (log (log (k : ℝ)))) ^ C₁ :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hk_pos C₁) hpow
  have h1 : 0 ≤ 1 / (log (log (log (k : ℝ)))) ^ C₂ := by positivity
  have h2 : 0 ≤ 1 / (log (log (log (k : ℝ)))) ^ C₁ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2, one_mul]
  exact hdiv

theorem proof : OMA.R_Erdos996_erdos_996_R1.H1 := by
  constructor
  · rintro ⟨C, _, h⟩
    refine ⟨⌈C⌉₊ + 1, by omega, fun f n hn hO => ?_⟩
    have hle : C ≤ ((⌈C⌉₊ + 1 : ℕ) : ℝ) := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      push_cast
      linarith
    exact h f n hn (hO.trans (rpow_inv_isBigO_of_le hle))
  · rintro ⟨m, hm, h⟩
    exact ⟨(m : ℝ), by exact_mod_cast (by omega : 0 < m), h⟩

end OMA.P_Erdos996_erdos_996_R1_H1

theorem OMA.solution : OMA.R_Erdos996_erdos_996_R1.H1 :=
  OMA.P_Erdos996_erdos_996_R1_H1.proof
