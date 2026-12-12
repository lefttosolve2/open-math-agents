import OMAReductions.R_mo_404462_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology

theorem OMA.solution : OMA.R_mo_404462_R1.H4 := by
  intro Z T Λ N hZ hT hΛ hfe hr
  let L (s : ℂ) := (Λ s * (Complex.Gammaℝ (s + 1))⁻¹ ^ 6)
  have hL : Differentiable ℂ L := hΛ.mul
    ((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const _))).pow 6)
  have heq : EqOn Z (fun s => L s ^ 2 * T s) ({1}ᶜ : Set ℂ) := by
    apply hZ.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => ((hL.analyticAt z).pow 2).mul (hT z hz))
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1).isPreconnected
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
    have hnear : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hnear] with s hs
    exact hr s hs
  have hs := hfe (1 / 2)
  rw [sub_self, Complex.cpow_zero, one_mul, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at hs
  have hc : Λ (1 / 2) = 0 := by linear_combination hs / 2
  have hz := heq (show (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  change Z (1 / 2) = L (1 / 2) ^ 2 * T (1 / 2) at hz
  exact ⟨heq, by simpa only [L, hc, zero_mul, zero_pow (by decide : 2 ≠ 0)] using hz⟩
