import OMAStatements.S_mo_165566

open OMA.S_mo_165566

theorem OMA.solution : type_of% @OMA.S_mo_165566.main := by
  constructor
  · have hcurve (z : ℂ) : (z ^ 3) ^ 2 = (z ^ 2) ^ 3 := by
      ring
    let f : ℂ → Cusp := fun z => ⟨(z ^ 2, z ^ 3), hcurve z⟩
    let g : Cusp → ℂ := fun p => p.val.2 / p.val.1
    have hg_sq (p : Cusp) : g p ^ 2 = p.val.1 := by
      change (p.val.2 / p.val.1) ^ 2 = p.val.1
      by_cases hx : p.val.1 = 0
      · simp [hx]
      · have hp : p.val.2 ^ 2 = p.val.1 ^ 3 := p.property
        rw [div_pow, hp]
        apply (div_eq_iff (pow_ne_zero 2 hx)).2
        ring
    have hg_cube (p : Cusp) : g p ^ 3 = p.val.2 := by
      calc
        g p ^ 3 = g p ^ 2 * g p := by ring
        _ = p.val.1 * g p := by rw [hg_sq]
        _ = p.val.2 := by
          change p.val.1 * (p.val.2 / p.val.1) = p.val.2
          by_cases hx : p.val.1 = 0
          · have hp : p.val.2 ^ 2 = p.val.1 ^ 3 := p.property
            have hy : p.val.2 ^ 2 = 0 := by simpa [hx] using hp
            have hy_zero : p.val.2 = 0 := by
              by_contra h
              exact (pow_ne_zero 2 h) hy
            simp [hx, hy_zero]
          · rw [← mul_div_assoc, mul_div_cancel_left₀ _ hx]
    have hf : Continuous f := by
      have h : Continuous (fun z : ℂ => (z ^ 2, z ^ 3)) := by
        fun_prop
      exact h.subtype_mk (p := fun q : ℂ × ℂ => q.2 ^ 2 = q.1 ^ 3) hcurve
    have hg : Continuous g := by
      have hval : Continuous (fun p : Cusp => p.val) := continuous_subtype_val
      have hfst : Continuous (fun p : Cusp => p.val.1) := hval.fst
      have hsnd : Continuous (fun p : Cusp => p.val.2) := hval.snd
      apply continuous_iff_continuousAt.mpr
      intro p
      by_cases hx : p.val.1 = 0
      · have hpzero : g p = 0 := by simp [g, hx]
        have hp : ContinuousAt (fun q : Cusp => q.val.1) p := hfst.continuousAt
        apply Metric.continuousAt_iff.mpr
        intro ε hε
        obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hp (ε ^ 2) (pow_pos hε 2)
        refine ⟨δ, hδ, ?_⟩
        intro q hq
        have hsmall : ‖g q‖ ^ 2 < ε ^ 2 := by
          rw [← norm_pow, hg_sq]
          simpa only [hx, dist_zero_right] using hbound hq
        rw [hpzero, dist_zero_right]
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : (2 : ℕ) ≠ 0)).mp hsmall
      · exact hsnd.continuousAt.div₀ hfst.continuousAt hx
    let e : ℂ ≃ₜ Cusp :=
      { toEquiv :=
          { toFun := f
            invFun := g
            left_inv := by
              intro z
              change z ^ 3 / z ^ 2 = z
              by_cases hz : z = 0
              · simp [hz]
              · apply (div_eq_iff (pow_ne_zero 2 hz)).2
                ring
            right_inv := by
              intro p
              apply Subtype.ext
              change (g p ^ 2, g p ^ 3) = p.val
              exact Prod.ext (hg_sq p) (hg_cube p) }
        continuous_toFun := hf
        continuous_invFun := hg }
    exact ⟨e.symm.trans Complex.equivRealProdCLM.toHomeomorph⟩
  · refine ⟨⟨(0, 0), by simp⟩, ?_⟩
    change deriv (fun x : ℂ => (0 : ℂ) ^ 2 - x ^ 3) 0 = 0 ∧
      deriv (fun y : ℂ => y ^ 2 - (0 : ℂ) ^ 3) 0 = 0
    constructor
    · rw [deriv_const_sub, deriv_pow_field] <;> norm_num
    · rw [deriv_sub_const, deriv_pow_field] <;> norm_num
