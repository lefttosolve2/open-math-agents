import OMAStatements.S_mo_495855
import Mathlib

/-!
By the chain rule, `h t = G (x t)` has derivative `fderiv G (x t) (F (x t))`.
Part 1: this derivative is bounded by `C * ‖h t‖` and `h 0 = 0`, so Gronwall's inequality gives
`h = 0` on `[0, ∞)`; applied to `t ↦ h (-t)` it gives `h = 0` on `(-∞, 0]` too.
Part 2: if `h` vanishes identically, its derivative at `0`, which is `fderiv G x₀ (F x₀)`, is `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hx₀
  have hd : ∀ x : ℝ → OMA.S_mo_495855.V n, (∀ t, HasDerivAt x (F (x t)) t) →
      ∀ t, HasDerivAt (fun s => G (x s)) (fderiv ℝ G (x t) (F (x t))) t :=
    fun x hx t => (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx t)
  refine ⟨fun ⟨x, hx0, hx⟩ ⟨C, _, hC⟩ => ⟨x, ⟨hx0, hx⟩, ?_⟩, ?_⟩
  · have h0 : G (x 0) = 0 := by rw [hx0]; exact hx₀
    have pos : ∀ t, 0 ≤ t → G (x t) = 0 := by
      intro t ht
      exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun s => G (x s))
        (fun s _ => (hd x hx s).continuousAt.continuousWithinAt)
        (fun s _ => (hd x hx s).hasDerivWithinAt) h0 (fun s _ => hC (x s)) t ⟨ht, le_rfl⟩
    have hn : ∀ s, HasDerivAt (fun u => G (x (-u)))
        (fderiv ℝ G (x (-s)) (F (x (-s))) * (-1)) s :=
      fun s => (hd x hx (-s)).comp s (hasDerivAt_neg s)
    have bd : ∀ s : ℝ, ‖fderiv ℝ G (x (-s)) (F (x (-s))) * (-1)‖ ≤ C * ‖G (x (-s))‖ := by
      intro s
      rw [mul_neg_one, norm_neg]
      exact hC _
    have h0' : G (x (-0)) = 0 := by rw [neg_zero]; exact h0
    have neg : ∀ t, 0 ≤ t → G (x (-t)) = 0 := by
      intro t ht
      exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun s => G (x (-s)))
        (fun s _ => (hn s).continuousAt.continuousWithinAt)
        (fun s _ => (hn s).hasDerivWithinAt) h0' (fun s _ => bd s) t ⟨ht, le_rfl⟩
    intro t
    rcases le_total 0 t with ht | ht
    · exact pos t ht
    · have := neg (-t) (by linarith)
      rwa [neg_neg] at this
  · rintro hne ⟨x, ⟨hx0, hx⟩, hz⟩
    have h1 := hd x hx 0
    have h2 : (fun s => G (x s)) = fun _ => (0 : ℝ) := funext hz
    rw [h2, hx0] at h1
    exact hne (h1.unique (hasDerivAt_const 0 0))
