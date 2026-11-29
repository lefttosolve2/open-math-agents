import OMAStatements.S_mo_369225
import Mathlib

/-!
Disproof of MathOverflow 369225 as stated: for no exponent `p` is the weak limit of
`f_n * sign (f_n - 1)` determined by the weak limit of `f_n`.

Let `F` be the constant function `1` in `L^p([0,1])`. Take `f_n = (1 + 1/(n+1)) • F` and
`f'_n = (1 - 1/(n+2)) • F`. Both converge to `F` in norm, hence weakly. But
`f_n * sign (f_n - 1) = f_n → F` while `f'_n * sign (f'_n - 1) = -f'_n → -F`. So `Φ F = F` and
`Φ F = -F`, which gives `F = 0`, contradicting `‖F‖ = 1`.
-/

open MeasureTheory Filter Topology
open OMA.S_mo_369225

namespace OMA.P369225

lemma tendsto_up : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h

lemma tendsto_down : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    ring_nf
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

end OMA.P369225

open OMA.P369225 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369225.main) := by
  rintro ⟨p, hp, Φ, hΦ⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  have hμ1 : μ Set.univ = 1 := by simp [μ]
  have : NeZero μ := ⟨fun h => by simp [h] at hμ1⟩
  have hp0 : p ≠ 0 := by
    intro h0
    have := hp.out
    rw [h0] at this
    exact absurd this (by norm_num)
  set F : Lp ℝ p μ := Lp.const p μ (1 : ℝ) with hFdef
  have hFnorm : ‖F‖ = 1 := by
    rw [hFdef, Lp.norm_const p μ (1 : ℝ) hp0, measureReal_def, hμ1]
    simp
  have hFae : (F : ℝ → ℝ) =ᵐ[μ] fun _ => (1 : ℝ) := Lp.coeFn_const p μ (1 : ℝ)
  -- the two sequences of scalars
  set c : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1) with hc
  set c' : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with hc'
  have hc1 : ∀ n, 1 < c n := fun n => by
    simp only [hc]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hc2 : ∀ n, c n ≤ 2 := fun n => by
    simp only [hc]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hc'1 : ∀ n, c' n < 1 := fun n => by
    simp only [hc']; have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hc'0 : ∀ n, 0 ≤ c' n := fun n => by
    simp only [hc']
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  -- bounds
  have hbound : ∀ (a : ℕ → ℝ), (∀ n, |a n| ≤ 2) →
      ∃ C : ℝ, ∀ n, ‖a n • F‖ ≤ C ∧ ∀ᵐ x ∂μ, |(a n • F : Lp ℝ p μ) x| ≤ C := by
    intro a ha
    refine ⟨2, fun n => ⟨?_, ?_⟩⟩
    · rw [norm_smul, hFnorm, mul_one, Real.norm_eq_abs]; exact ha n
    · filter_upwards [Lp.coeFn_smul (a n) F, hFae] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
      exact ha n
  -- weak convergence of scalar multiples
  have hweak : ∀ (a : ℕ → ℝ) (l : ℝ), Tendsto a atTop (𝓝 l) →
      WeakTendsto (fun n => a n • F) (l • F) := by
    intro a l ha φ
    simp only [map_smul, smul_eq_mul]
    exact ha.mul_const _
  -- first sequence: g = f
  have e1 : F = Φ F := by
    have h := hΦ (fun n => c n • F) (fun n => c n • F) F F
      (hbound c (fun n => by rw [abs_of_pos (by linarith [hc1 n])]; exact hc2 n))
      (fun n => by
        filter_upwards [Lp.coeFn_smul (c n) F, hFae] with x h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one,
          Real.sign_of_pos (by linarith [hc1 n]), mul_one])
      (by simpa using hweak c 1 tendsto_up)
      (by simpa using hweak c 1 tendsto_up)
    exact h
  -- second sequence: g = -f'
  have e2 : -F = Φ F := by
    have h := hΦ (fun n => c' n • F) (fun n => (-c' n) • F) F (-F)
      (hbound c' (fun n => by
        rw [abs_of_nonneg (hc'0 n)]; linarith [hc'1 n]))
      (fun n => by
        filter_upwards [Lp.coeFn_smul (-c' n) F, Lp.coeFn_smul (c' n) F, hFae] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          Real.sign_of_neg (by linarith [hc'1 n])]
        ring)
      (by simpa using hweak c' 1 tendsto_down)
      (by simpa using hweak (fun n => -c' n) (-1) tendsto_down.neg)
    exact h
  have hF0 : F = 0 := by
    have h2F : (2 : ℝ) • F = 0 := by
      rw [two_smul]
      nth_rewrite 2 [e1]
      rw [← e2, add_neg_cancel]
    exact (smul_eq_zero.mp h2F).resolve_left two_ne_zero
  rw [hF0, norm_zero] at hFnorm
  exact zero_ne_one hFnorm
