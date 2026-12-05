import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R4

-- Proof of Erdos165.erdos_165.variants.conjecture.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos165.erdos_165.variants.conjecture.R4.H1`

Proves the exact equivalence between `f(k) ~[atTop] k² / (2 log k)` and the two-sided
asymptotic bounds `(1/2 - ε) k² / log k ≤ f(k) ≤ (1/2 + ε) k² / log k`.
-/

namespace OMA.P_Erdos165_erdos_165_variants_conjecture_R4_H1

open Filter Real
open scoped Asymptotics

lemma forward (f : ℕ → ℕ)
    (hlo : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (1 / 2 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (f k : ℝ))
    (hhi : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (f k : ℝ) ≤ (1 / 2 + ε) * (k : ℝ) ^ 2 / Real.log k) :
    (fun k : ℕ => (f k : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2 / (2 * Real.log k)) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hlo (c / 2) (by linarith), hhi (c / 2) (by linarith),
    eventually_ge_atTop 2] with k hklo hkhi hk2
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hden_nonneg : 0 ≤ (k : ℝ) ^ 2 / (2 * Real.log (k : ℝ)) := by positivity
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hden_nonneg, abs_le]
  have h1 : (1 / 2 - c / 2) * (k : ℝ) ^ 2 / Real.log (k : ℝ) =
      (k : ℝ) ^ 2 / (2 * Real.log (k : ℝ)) - c * ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ))) := by ring
  have h2 : (1 / 2 + c / 2) * (k : ℝ) ^ 2 / Real.log (k : ℝ) =
      (k : ℝ) ^ 2 / (2 * Real.log (k : ℝ)) + c * ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ))) := by ring
  constructor
  · linarith [h1, hklo]
  · linarith [h2, hkhi]

lemma backward (f : ℕ → ℕ)
    (heq : (fun k : ℕ => (f k : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2 / (2 * Real.log k))) :
    (∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (1 / 2 - ε) * (k : ℝ) ^ 2 / Real.log k ≤ (f k : ℝ)) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (f k : ℝ) ≤ (1 / 2 + ε) * (k : ℝ) ^ 2 / Real.log k) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at heq
  constructor
  · intro ε hε
    filter_upwards [heq (show 0 < 2 * ε by linarith), eventually_ge_atTop 2] with k hk hk2
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le] at hk
    have h1 : (1 / 2 - ε) * (k : ℝ) ^ 2 / Real.log (k : ℝ) =
        (k : ℝ) ^ 2 / (2 * Real.log (k : ℝ)) - (2 * ε) * ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ))) := by ring
    linarith [h1, hk.1]
  · intro ε hε
    filter_upwards [heq (show 0 < 2 * ε by linarith), eventually_ge_atTop 2] with k hk hk2
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le] at hk
    have h2 : (1 / 2 + ε) * (k : ℝ) ^ 2 / Real.log (k : ℝ) =
        (k : ℝ) ^ 2 / (2 * Real.log (k : ℝ)) + (2 * ε) * ((k : ℝ) ^ 2 / (2 * Real.log (k : ℝ))) := by ring
    linarith [h2, hk.2]

end OMA.P_Erdos165_erdos_165_variants_conjecture_R4_H1

theorem OMA.solution : OMA.R_Erdos165_erdos_165_variants_conjecture_R4.H1 :=
  fun f => ⟨fun h => OMA.P_Erdos165_erdos_165_variants_conjecture_R4_H1.forward f h.1 h.2,
    OMA.P_Erdos165_erdos_165_variants_conjecture_R4_H1.backward f⟩
