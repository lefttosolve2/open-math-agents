import OMAStatements.S_mo_11925
import Mathlib

/-!
Add a free oscillation `cos (ω (s - t))` of the lowest mode `(0,0)`, with `ω ^ 2 = 2 T / ρ`.
The modal equations, the sine series and the fixed edges are preserved, while at time `t`
the displacement at `(x, y)` grows by `sin x * sin y > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_11925.main := by
  intro T ρ a b x y t W u hT hρ _ _ hx hy _ hR
  obtain ⟨q, v, hder, hsum, hb1, hb2⟩ := hR
  have hphi : ∀ x' y' : ℝ, OMA.S_mo_11925.phi (0, 0) x' y' = Real.sin x' * Real.sin y' := by
    intro x' y'
    simp [OMA.S_mo_11925.phi]
  have heig : OMA.S_mo_11925.eigen (0, 0) = 2 := by
    norm_num [OMA.S_mo_11925.eigen]
  obtain ⟨ω, hω2⟩ : ∃ ω : ℝ, ω ^ 2 = T / ρ * 2 := ⟨Real.sqrt _, Real.sq_sqrt (by positivity)⟩
  have hl : ∀ s, HasDerivAt (fun s => ω * (s - t)) ω s := fun s =>
    (((hasDerivAt_id s).sub_const t).const_mul ω).congr_deriv (by ring)
  have hc : ∀ s, HasDerivAt (fun s => Real.cos (ω * (s - t)))
      (-(ω * Real.sin (ω * (s - t)))) s := fun s => (hl s).cos.congr_deriv (by ring)
  have hc' : ∀ s, HasDerivAt (fun s => -(ω * Real.sin (ω * (s - t))))
      (-(ω ^ 2) * Real.cos (ω * (s - t))) s := fun s =>
    (((hl s).sin.const_mul ω).neg).congr_deriv (by ring)
  refine ⟨fun x' y' s => u x' y' s + Real.cos (ω * (s - t)) * (Real.sin x' * Real.sin y'),
    ⟨fun i s => q i s + (if i = (0, 0) then Real.cos (ω * (s - t)) else 0),
     fun i s => v i s + (if i = (0, 0) then -(ω * Real.sin (ω * (s - t))) else 0),
     ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i s
    beta_reduce
    by_cases h : i = (0, 0)
    · subst h
      simp only [↓reduceIte]
      obtain ⟨h1, h2⟩ := hder (0, 0) s
      refine ⟨h1.add (hc s), ?_⟩
      have e : ∀ r, v (0, 0) r + -(ω * Real.sin (ω * (r - t))) -
          4 / (Real.pi ^ 2 * ρ) * OMA.S_mo_11925.phi (0, 0) a b * W r =
          (v (0, 0) r - 4 / (Real.pi ^ 2 * ρ) * OMA.S_mo_11925.phi (0, 0) a b * W r) +
          -(ω * Real.sin (ω * (r - t))) := fun r => by ring
      refine ((h2.add (hc' s)).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall e)
      rw [heig]
      linear_combination -Real.cos (ω * (s - t)) * hω2
    · simp only [h, ↓reduceIte, add_zero]
      exact hder i s
  · intro x' hx' y' hy' s
    beta_reduce
    refine ((hsum x' hx' y' hy' s).add
      (hasSum_ite_eq ((0, 0) : OMA.S_mo_11925.Index)
        (Real.cos (ω * (s - t)) * (Real.sin x' * Real.sin y')))).congr_fun fun i => ?_
    by_cases h : i = (0, 0)
    · subst h
      simp only [↓reduceIte, hphi]
      ring
    · rw [if_neg h, if_neg h]
      ring
  · intro y' s
    simp [hb1 y' s]
  · intro x' s
    simp [hb2 x' s]
  · beta_reduce
    rw [sub_self, mul_zero, Real.cos_zero, one_mul]
    exact (lt_add_of_pos_right _ (mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
      (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2))).ne'
