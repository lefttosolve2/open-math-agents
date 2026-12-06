import OMAStatements.S_mo_327638
import Mathlib.Tactic

/-!
# Disproof of mo-327638

Refutes `OMA.S_mo_327638.main` with `f = Real.exp` and `a = x₀ = 0`:
for every non-integer `t ≥ 0`, `∫ s in 0..0, ... = 0`, so `caputo 0 Real.exp t 0 = 0`
almost everywhere. Thus the fractional Taylor integral is integrable with value `0`
for every `x > 0`, while the integer Taylor series of `exp` converges everywhere,
giving `Real.exp x ≤ C` for all `x > 0`, contradicting `1 + x ≤ Real.exp x`.
-/

namespace OMA.Proof.mo_327638

open OMA.S_mo_327638 MeasureTheory Set

end OMA.Proof.mo_327638

open OMA.S_mo_327638 MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327638.main) := by
  intro hmain
  obtain ⟨C, hC⟩ := hmain Real.exp 0 0 le_rfl Real.contDiff_exp
  let x : ℝ := max 1 (C + 1)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_left 1 (C + 1))
  have hiter : ∀ n : ℕ, iteratedDeriv n Real.exp 0 = 1 := by
    intro n
    simp [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hsum : Summable (fun n : ℕ => iteratedDeriv n Real.exp 0 * (x - 0) ^ n / (n.factorial : ℝ)) := by
    simp_rw [hiter, one_mul, sub_zero]
    exact Real.summable_pow_div_factorial x
  have hae_zero : (fun t : ℝ => caputo 0 Real.exp t 0 / Real.Gamma (1 + t) * (x - 0) ^ t)
      =ᵐ[volume.restrict (Ici 0)] 0 := by
    have hcnt : (Set.range (Nat.cast : ℕ → ℝ))ᶜ ∈ ae (volume.restrict (Ici 0)) := by
      rw [mem_ae_iff, compl_compl]
      exact measure_mono_null (Set.Subset.refl _) (Set.Countable.measure_zero (Set.countable_range _) _)
    filter_upwards [hcnt] with t ht
    have hne : t ≠ (⌈t⌉₊ : ℝ) := fun h => ht ⟨⌈t⌉₊, h.symm⟩
    simp [caputo, hne, intervalIntegral.integral_same]
  have hint : IntegrableOn
      (fun t : ℝ => caputo 0 Real.exp t 0 / Real.Gamma (1 + t) * (x - 0) ^ t) (Ici 0) :=
    (integrable_zero _ _ _).congr hae_zero.symm
  have hbd := hC x hx_pos hsum hint
  have hint_zero : (∫ t in Ici (0 : ℝ),
      caputo 0 Real.exp t 0 / Real.Gamma (1 + t) * (x - 0) ^ t) = 0 := by
    rw [integral_congr_ae hae_zero]
    simp
  rw [hint_zero, sub_zero, abs_of_pos (Real.exp_pos x)] at hbd
  have hexp : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hx_ge : C + 1 ≤ x := le_max_right 1 (C + 1)
  linarith
