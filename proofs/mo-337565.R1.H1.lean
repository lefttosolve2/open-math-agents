import OMAReductions.R_mo_337565_R1
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open OMA.S_mo_337565

theorem OMA.solution : OMA.R_mo_337565_R1.H1 := by
  change 0 < ∏' p : Nat.Primes, eulerFactor p
  have prime_lb (p : Nat.Primes) : (2 : ℝ) ≤ p.val := by
    exact_mod_cast p.property.two_le
  have factor_pos (p : Nat.Primes) : 0 < eulerFactor p := by
    have hp := prime_lb p
    have hpp : 0 < (p.val : ℝ) := by linarith
    have hdiv : (1 : ℝ) / p.val < 1 := (div_lt_iff₀ hpp).2 (by linarith)
    unfold eulerFactor
    positivity
  have series (k : ℕ) (hk : 1 < k) :
      Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ k)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr hk).comp_injective Subtype.val_injective
  have adjustment :
      Summable (fun p : Nat.Primes => -3 * ((p.val : ℝ) ^ 2)⁻¹ + 2 * ((p.val : ℝ) ^ 3)⁻¹) :=
    ((series 2 (by decide)).mul_left (-3)).add ((series 3 (by decide)).mul_left 2)
  have log_summable : Summable (fun p : Nat.Primes => Real.log (eulerFactor p)) := by
    apply (Real.summable_log_one_add_of_summable adjustment).congr
    intro p
    congr 1
    have hp : (p.val : ℝ) ≠ 0 := by linarith [prime_lb p]
    unfold eulerFactor
    field_simp [hp]
    <;> ring
  rw [← Real.rexp_tsum_eq_tprod factor_pos log_summable]
  exact Real.exp_pos _
