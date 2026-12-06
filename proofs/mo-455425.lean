import OMAStatements.S_mo_455425
import Mathlib

/-!
# Proof of mo-455425

Proves bijectivity of `x ↦ x + 1` via `Equiv.addRight` and of
`g x = x ^ 101 + x ^ 3 + 17` via strict monotonicity (for injectivity) and
the intermediate value theorem with `±∞` limits (for surjectivity).
-/

open OMA.S_mo_455425

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · exact (Equiv.addRight (1 : ℝ)).bijective
  · let g : ℝ → ℝ := fun x => x ^ 101 + x ^ 3 + 17
    have hmono : StrictMono g :=
      ((Odd.strictMono_pow (by decide : Odd 101)).add
        (Odd.strictMono_pow (by decide : Odd 3))).add_const 17
    refine ⟨hmono.injective, ?_⟩
    have hcont : Continuous g := by fun_prop
    have htop : Filter.Tendsto g Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun x : ℝ => x + 17) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have h1 : x ≤ x ^ 101 := le_self_pow₀ hx (by decide)
        have h2 : 0 ≤ x ^ 3 := pow_nonneg (by linarith) 3
        dsimp [g]
        linarith
      · exact Filter.tendsto_atTop_add_const_right _ 17 Filter.tendsto_id
    have hbot : Filter.Tendsto g Filter.atBot Filter.atBot := by
      have hle : ∀ᶠ x : ℝ in Filter.atBot, g x ≤ x + 17 := by
        filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with x hx
        have h1 : 1 ≤ (-x) := by linarith
        have h101 : -x ≤ (-x) ^ 101 := le_self_pow₀ h1 (by decide)
        have hx101 : x ^ 101 = -((-x) ^ 101) := by
          rw [Odd.neg_pow (by decide : Odd 101), neg_neg]
        have hx3 : x ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (by linarith)
        dsimp [g]
        linarith
      exact Filter.tendsto_atBot_mono' Filter.atBot hle
        (Filter.tendsto_atBot_add_const_right _ 17 Filter.tendsto_id)
    exact hcont.surjective htop hbot
