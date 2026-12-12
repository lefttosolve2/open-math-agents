import OMAStatements.S_mo_266008
import Mathlib

/-!
# Proof of MO 266008: Finite-product bound for the prime optimization problem

For every prime `p ∈ S`, `1 ≤ p` and `0 ≤ f p < 1` give `0 < 1 - f p ≤ 1 - f p / p`, hence
`0 ≤ (1 - f p / p)⁻¹ ≤ (1 - f p)⁻¹`. Multiplying over `S` yields the bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hprod
  refine le_trans ?_ hprod
  refine Finset.prod_le_prod ?_ ?_
  · intro p hp
    obtain ⟨hp_prime, h0, h1⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_le
    have hdiv : f p / p ≤ f p := div_le_self h0 hp1
    have hpos : 0 < 1 - f p / p := by linarith
    exact inv_nonneg.mpr hpos.le
  · intro p hp
    obtain ⟨hp_prime, h0, h1⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.one_le
    have hdiv : f p / p ≤ f p := div_le_self h0 hp1
    have hpos : 0 < 1 - f p := by linarith
    exact inv_anti₀ hpos (by linarith)
