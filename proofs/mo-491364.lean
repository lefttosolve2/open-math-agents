import OMAStatements.S_mo_491364
import Mathlib

/-!
Disproof of MathOverflow 491364 as stated: the cocycle identity alone does not force `S` to
be a multiple of the Schwarzian.

For any function `q`, the operator `S f z = q (f z) * (f' z) ^ 2 - q z` satisfies
`S (f ∘ λ) z = (λ' z) ^ 2 * S f (λ z) + S λ z`, by the chain rule. With `q ≡ 1` we get
`S f z = (f' z) ^ 2 - 1`. For `f z = 2 z` this gives `S f 0 = 3`, but the Schwarzian of a
linear map vanishes, so no constant `c` works.
-/

open OMA.S_mo_491364

namespace OMA.P491364

/-- The coboundary-type cocycle `S f z = (f' z) ^ 2 - 1`. -/
noncomputable def S0 (f : ℂ → ℂ) : ℂ → ℂ := fun z => (deriv f z) ^ 2 - 1

lemma S0_cocycle : ∀ (U V : Set ℂ) (f lam : ℂ → ℂ), IsOpen U → IsOpen V →
    AnalyticOnNhd ℂ lam U → AnalyticOnNhd ℂ f V → Set.MapsTo lam U V →
    (∀ z ∈ U, deriv lam z ≠ 0) → (∀ w ∈ V, deriv f w ≠ 0) →
    ∀ z ∈ U, S0 (f ∘ lam) z = (deriv lam z) ^ 2 * S0 f (lam z) + S0 lam z := by
  intro U V f lam _ _ hlam hf hmaps _ _ z hz
  have hfd : DifferentiableAt ℂ f (lam z) := (hf (lam z) (hmaps hz)).differentiableAt
  have hld : DifferentiableAt ℂ lam z := (hlam z hz).differentiableAt
  simp only [S0]
  rw [deriv_comp z hfd hld]
  ring

lemma schwarzian_two_mul (z : ℂ) : schwarzian (fun w => 2 * w) z = 0 := by
  have h1 : deriv (fun w : ℂ => 2 * w) = fun _ => 2 := by
    funext w
    simpa using (hasDerivAt_id w).const_mul (2 : ℂ) |>.deriv
  have h2 : deriv (deriv (fun w : ℂ => 2 * w)) = fun _ => 0 := by
    rw [h1]
    funext w
    exact deriv_const w 2
  simp only [schwarzian, h1, h2, zero_div, deriv_const', ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero]

lemma S0_two_mul (z : ℂ) : S0 (fun w => 2 * w) z = 3 := by
  have h1 : deriv (fun w : ℂ => 2 * w) z = 2 := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ) |>.deriv
  simp only [S0, h1]
  norm_num

theorem disproof : ¬ (type_of% @OMA.S_mo_491364.main) := by
  intro h
  obtain ⟨c, hc⟩ := h S0 S0_cocycle
  have hf : AnalyticOnNhd ℂ (fun w : ℂ => 2 * w) Set.univ :=
    fun x _ => analyticAt_const.mul analyticAt_id
  have hd : ∀ z ∈ (Set.univ : Set ℂ), deriv (fun w : ℂ => 2 * w) z ≠ 0 := by
    intro z _
    rw [show deriv (fun w : ℂ => 2 * w) z = 2 by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ) |>.deriv]
    norm_num
  have := hc Set.univ (fun w => 2 * w) isOpen_univ hf hd 0 (Set.mem_univ 0)
  rw [S0_two_mul, schwarzian_two_mul, mul_zero] at this
  norm_num at this

end OMA.P491364

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491364.main) := OMA.P491364.disproof
