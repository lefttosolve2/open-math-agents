import OMAStatements.S_arxiv_2503_12231
import Mathlib

/-!
The function G y = (c^2 - α₁) φ'(y) - α₂/3 φ'(y)^3 has derivative equal to the left side of the
hypothesis, hence zero, so G is constant. Since φ' is again a Schwartz function it tends to zero
at +∞, so G tends to zero there and the constant is zero.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_12231.main := by
  intro φ c α₁ α₂ h x
  let ψ := SchwartzMap.derivCLM ℝ ℂ φ
  have hdψ : deriv φ = ⇑ψ := funext fun _ => rfl
  rw [hdψ] at h ⊢
  let G : ℝ → ℂ := fun y => ((c : ℂ) ^ 2 - α₁) * ψ y - α₂ / 3 * ψ y ^ 3
  have hz : ∀ y, HasDerivAt G 0 y := by
    intro y
    have hd : HasDerivAt G (((c : ℂ) ^ 2 - α₁) * deriv ψ y -
        α₂ / 3 * (((3 : ℕ) : ℂ) * ψ y ^ 2 * deriv ψ y)) y :=
      ((ψ.hasDerivAt y).const_mul _).sub (((ψ.hasDerivAt y).fun_pow 3).const_mul (α₂ / 3))
    exact hd.congr_deriv (by linear_combination h y)
  have hc : ∀ a b, G a = G b :=
    is_const_of_deriv_eq_zero (fun y => (hz y).differentiableAt) (fun y => (hz y).deriv)
  have hT : Tendsto ψ atTop (𝓝 0) := (ψ.tendsto_cocompact).mono_left atTop_le_cocompact
  have hTG : Tendsto G atTop (𝓝 (((c : ℂ) ^ 2 - α₁) * 0 - α₂ / 3 * 0 ^ 3)) :=
    (hT.const_mul _).sub ((hT.pow 3).const_mul (α₂ / 3))
  have hconst : Tendsto G atTop (𝓝 (G x)) := tendsto_const_nhds.congr (fun y => hc x y)
  have e : G x = 0 := by
    rw [tendsto_nhds_unique hconst hTG]
    ring
  exact e
