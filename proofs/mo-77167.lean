import OMAStatements.S_mo_77167

-- Problem: Self-intersections of trigonometric polynomials
-- Upstream: formal-conjectures statements/mo-77167.lean:0 (declaration OMA.S_mo_77167.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof. Take `a₀ = a₁ = b₁ = 0`, `a₂ = 1`, `b₂ = i`, so `p(t) = cos 2t + i sin 2t`. The
coefficients `1` and `i` are not real multiples of one complex number (that would make `i` real).
But `p(t + π) = p(t)`, so every pair `(t, t + π)` with `t ∈ [0, π)` is a self-intersection, and
there are infinitely many of them.
-/

open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77167.main) := by
  intro H
  have hyp : ¬ ∃ (z : ℂ) (r s : ℝ), (1 : ℂ) = (r : ℂ) * z ∧ Complex.I = (s : ℂ) * z := by
    rintro ⟨z, r, s, h1, h2⟩
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    have e3 := congrArg Complex.im h2
    simp at e1 e2 e3
    have hr : r ≠ 0 := by rintro rfl; simp at e1
    have hz : z.im = 0 := by
      rcases e2 with h | h
      · exact absurd h hr
      · exact h
    rw [hz, mul_zero] at e3
    exact one_ne_zero e3
  have hfin := H 0 0 0 1 Complex.I hyp
  -- the injective family `t ↦ (t, t + π)`
  let g : ℝ → ℝ × ℝ := fun t => (t, t + Real.pi)
  have hg : InjOn g (Ico 0 Real.pi) := fun a _ b _ h => (Prod.ext_iff.1 h).1
  have hsub : g '' Ico 0 Real.pi ⊆ {u : ℝ × ℝ | u.1 ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      u.2 ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      OMA.S_mo_77167.trigPoly 0 0 0 1 Complex.I u.1 =
        OMA.S_mo_77167.trigPoly 0 0 0 1 Complex.I u.2 ∧ u.1 ≠ u.2} := by
    rintro _ ⟨t, ⟨ht0, htπ⟩, rfl⟩
    have hπ := Real.pi_pos
    refine ⟨⟨ht0, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · simp only [OMA.S_mo_77167.trigPoly, g]
      rw [show 2 * (t + Real.pi) = 2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.sin_add_two_pi]
      simp
    · simp only [g]; linarith
  have hinf : (Ico (0 : ℝ) Real.pi).Infinite := Ico_infinite Real.pi_pos
  exact (hinf.image hg) (hfin.subset hsub)
