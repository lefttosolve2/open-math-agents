import OMAStatements.S_mo_229786
import Mathlib

/-!
# MO 229786: maximal tail bound for a window maximum of a martingale

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/229786

The window maximum over the indices n-10..n is dominated by the running maximum
of the positive part over 0..n, so the event is contained in the corresponding
event for the positive part; Doob's maximal inequality (Mathlib's
`MeasureTheory.maximal_ineq`) applied to the nonnegative submartingale given by
the positive part then gives the bound.
-/

namespace OMA.P229786

open MeasureTheory

/-- A window supremum over `Icc (n - 10) n` is at most the running supremum of the
positive part over `range (n + 1)`. -/
theorem window_le_running {Ω : Type*} (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (h : (Finset.Icc (n - 10) n).Nonempty) :
    (Finset.Icc (n - 10) n).sup' h (fun k => f k ω) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => (f ⊔ (0 : ℕ → Ω → ℝ)) k ω) := by
  refine Finset.sup'_le _ _ ?_
  intro k hk
  have hk' : k ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  have h1 : f k ω ≤ (f ⊔ (0 : ℕ → Ω → ℝ)) k ω := le_max_left _ _
  exact h1.trans
    (Finset.le_sup' (fun k => (f ⊔ (0 : ℕ → Ω → ℝ)) k ω) hk')

end OMA.P229786

theorem OMA.solution : type_of% @OMA.S_mo_229786.main := by
  intro Ω m0 μ _ 𝓕 f hf n ε
  have hsub : MeasureTheory.Submartingale (f ⊔ (0 : ℕ → Ω → ℝ)) 𝓕 μ :=
    hf.submartingale.pos
  refine le_trans ?_ (MeasureTheory.maximal_ineq hsub le_sup_right n)
  refine mul_le_mul_right ?_ _
  refine MeasureTheory.measure_mono ?_
  intro ω hω
  exact le_trans hω (OMA.P229786.window_le_running f n ω _)
