import OMAStatements.S_mo_495855
import Mathlib

open Set OMA.S_mo_495855

private theorem all_zero (q q' : ℝ → ℝ) (C : ℝ)
    (hq0 : q 0 = 0) (hD : ∀ t, HasDerivAt q (q' t) t)
    (hB : ∀ t, ‖q' t‖ ≤ C * ‖q t‖) : ∀ t, q t = 0 := by
  have forward (r r' : ℝ → ℝ) (h0 : r 0 = 0) (hd : ∀ x, HasDerivAt r (r' x) x)
      (hb : ∀ x, ‖r' x‖ ≤ C * ‖r x‖) (x : ℝ) (hx : 0 ≤ x) : r x = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) h0 (fun t _ => hb t) x ⟨hx, le_rfl⟩
  intro t
  by_cases ht : 0 ≤ t
  · exact forward q q' hq0 hD hB t ht
  · have hneg := forward (fun s => q (-s)) (fun s => -q' (-s)) (by simpa using hq0)
      (fun s => by
        simpa only [mul_neg_one, Function.comp_def] using (hD (-s)).comp s (hasDerivAt_neg s))
      (fun s => by simpa only [norm_neg] using hB (-s)) (-t) (by linarith)
    simpa only [neg_neg] using hneg

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG h0
  have hd (x : ℝ → V n) (hx : Solves F x₀ x) (t : ℝ) :
      HasDerivAt (fun s => G (x s)) (fderiv ℝ G (x t) (F (x t))) t :=
    (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx.2 t)
  constructor
  · rintro ⟨x, hx⟩ ⟨C, _, hC⟩
    refine ⟨x, hx, all_zero (fun s => G (x s)) _ C ?_ (hd x hx) (fun t => hC (x t))⟩
    simpa only [hx.1] using h0
  · rintro hne ⟨x, hx, hz⟩
    have hconst : (fun s => G (x s)) = fun _ => (0 : ℝ) := funext hz
    have ht := hd x hx 0
    rw [hconst, hx.1] at ht
    exact hne (ht.unique (hasDerivAt_const 0 (0 : ℝ)))
