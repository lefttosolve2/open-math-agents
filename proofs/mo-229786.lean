import OMAStatements.S_mo_229786
import Mathlib

open OMA.S_mo_229786
open MeasureTheory
open scoped NNReal ENNReal MeasureTheory

/-!
True. The positive part `f ⊔ 0` of a martingale is a nonnegative submartingale, so Doob's maximal
inequality (Mathlib's `maximal_ineq`) bounds `ε` times the measure of the event that its running
maximum up to `n` exceeds `ε`. The event in the claim, that the maximum of `f` over the window
`[n - 10, n]` exceeds `ε`, is contained in that event, since the window lies in `[0, n]` and
`f ≤ f ⊔ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_229786.main := by
  intro Ω m0 μ _ 𝓕 f hf n ε
  have hsub : Submartingale (f ⊔ (0 : ℕ → Ω → ℝ)) 𝓕 μ :=
    hf.submartingale.sup (martingale_zero _ _ _).submartingale
  have hnn : (0 : ℕ → Ω → ℝ) ≤ f ⊔ 0 := le_sup_right
  refine le_trans ?_ (maximal_ineq hsub hnn n)
  gcongr with ω
  unfold windowMax
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.sub_le n 10))
    (fun k => f k ω)
  rw [hkeq]
  refine le_trans (le_sup_left : f k ω ≤ f k ω ⊔ 0) ?_
  exact Finset.le_sup' (fun k => (f ⊔ (0 : ℕ → Ω → ℝ)) k ω)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2))
