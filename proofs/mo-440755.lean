import OMAStatements.S_mo_440755

open OMA.S_mo_440755
open Topology

theorem OMA.solution : type_of% @OMA.S_mo_440755.main := by
  intro r Δ a₂ hΔ h₂
  let c : (ℤ × ℤ) → ℝ := fun p => (-1 : ℝ) ^ p.1 * (r p : ℝ)
  let F : ℝ → ℝ := ∑ p ∈ r.support, fun t => c p * t ^ p.2
  let G : ℝ → ℝ :=
    ∑ p ∈ r.support, fun t => c p * (p.2 : ℝ) * t ^ (p.2 - 1)
  have hF : ∀ {x : ℝ}, x ≠ 0 → HasDerivAt F (G x) x := by
    intro x hx
    dsimp only [F, G]
    rw [Finset.sum_apply]
    apply HasDerivAt.sum
    intro p hp
    simpa only [mul_assoc] using
      (hasDerivAt_zpow p.2 x (Or.inl hx)).const_mul (c p)
  have hG : HasDerivAt G
      (∑ p ∈ r.support, c p * (p.2 : ℝ) * ((p.2 : ℝ) - 1)) 1 := by
    dsimp only [G]
    apply HasDerivAt.sum
    intro p hp
    simpa [Int.cast_sub, mul_assoc] using
      (hasDerivAt_zpow (p.2 - 1) (1 : ℝ)
        (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).const_mul
          (c p * (p.2 : ℝ))
  have hne : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), x ≠ 0 :=
    eventually_ne_nhds (by norm_num)
  have hderiv : deriv Δ =ᶠ[𝓝 (1 : ℝ)] deriv F := by
    filter_upwards [hne] with x hx
    have heq : Δ =ᶠ[𝓝 x] F := by
      filter_upwards [eventually_ne_nhds hx] with t ht
      simpa [F, c] using hΔ t ht
    exact heq.deriv_eq
  have hFG : deriv F =ᶠ[𝓝 (1 : ℝ)] G := by
    filter_upwards [hne] with x hx
    exact (hF hx).deriv
  have hderiv₂ : deriv (deriv Δ) 1 =
      ∑ p ∈ r.support, c p * (p.2 : ℝ) * ((p.2 : ℝ) - 1) := by
    calc
      deriv (deriv Δ) 1 = deriv (deriv F) 1 := hderiv.deriv_eq
      _ = deriv G 1 := hFG.deriv_eq
      _ = _ := hG.deriv
  simpa [c] using h₂.trans hderiv₂
