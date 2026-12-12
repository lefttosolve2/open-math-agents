import OMAStatements.S_mo_347131
open OMA.S_mo_347131 Set Real MeasureTheory Filter

private lemma dE (a s : ℝ) : HasDerivWithinAt (fun x => exp (a*x))
    (exp (a*s)*a) (Ici 0) s := by
  simpa using (((hasDerivAt_id' s).const_mul a).exp.hasDerivWithinAt (s := Ici 0))

private lemma conserved {v y : ℝ → ℝ} (hm : Mode v y) (a : ℝ)
    (ha : a = 2 ∨ a = -2) (s : ℝ) (hs : 0 ≤ s) :
    exp (-a*s) * (y s - 8 * exp (-8*s) + a * (v s + exp (-8*s))) =
      -8 + a * (v 0 + 1) := by
  let g := fun x => exp (-a*x) * (y x - 8 * exp (-8*x) + a * (v x + exp (-8*x)))
  have hder : ∀ x ∈ Icc 0 s, HasDerivWithinAt g ((fun _ : ℝ => (0:ℝ)) x) (Icc 0 s) x := by
    intro x hx
    obtain ⟨hv,hy⟩ := hm.2 x hx.1
    have h := (dE (-a) x).mul ((hy.sub ((dE (-8) x).const_mul 8)).add
      ((hv.add (dE (-8) x)).const_mul a))
    apply HasDerivWithinAt.mono _ (show Icc 0 s ⊆ Ici 0 from Icc_subset_Ici_self)
    rcases ha with rfl | rfl <;> convert h using 1 <;> first | rfl | (simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0) hder
    (by intros; simp) s (right_mem_Icc.mpr hs)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  simpa [g,hm.1] using hn

private lemma formula {v y : ℝ → ℝ} (hm : Mode v y) (s : ℝ) (hs : 0 ≤ s) :
    2 * (exp (2*s) * y s) =
      (-8 + 2 * (v 0 + 1)) * (exp (4*s) - 1) - 16 + 16 * exp (-6*s) := by
  have hp := congrArg (fun z => exp (4*s) * z) (conserved hm 2 (Or.inl rfl) s hs)
  have hn := conserved hm (-2) (Or.inr rfl) s hs
  rw [← mul_assoc, ← Real.exp_add, show 4*s + -2*s = 2*s by ring] at hp
  rw [neg_neg] at hn
  rw [show -6*s = 2*s + -8*s by ring, Real.exp_add]
  linarith

private lemma tail {v y : ℝ → ℝ} (hm : Mode v y) :
    ∀ᶠ s in atTop, 1 ≤ (exp (2*s) * y s)^6 := by
  let A := -8 + 2 * (v 0 + 1)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (8/A)] with s hs hs'
  have hf := formula hm s (by linarith)
  change 2 * (exp (2*s) * y s) = A * (exp (4*s) - 1) - 16 + 16 * exp (-6*s) at hf
  have h4 := Real.add_one_le_exp (4*s)
  have h : 1 ≤ |exp (2*s) * y s| := by
    rcases le_or_gt A 0 with ha|ha
    · have hsmall : exp (-6*s) ≤ 1/2 := by
        rw [neg_mul, Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (6*s)])
      have hneg := mul_nonpos_of_nonpos_of_nonneg ha (show 0 ≤ exp (4*s)-1 by linarith)
      apply le_trans _ (neg_le_abs _)
      linarith
    · have hbig : 8 ≤ s*A := (div_le_iff₀ ha).mp hs'
      exact le_trans (by linarith [mul_le_mul_of_nonneg_left h4 ha.le,Real.exp_pos (-6*s)])
        (le_abs_self _)
  simpa only [Even.pow_abs (by decide : Even 6)] using one_le_pow₀ h (n := 6)

theorem OMA.solution : type_of% @OMA.S_mo_347131.main := by
  constructor
  · refine ⟨fun s => 4 * exp (-2*s) - exp (-8*s),
      fun s => -8 * exp (-2*s) + 8 * exp (-8*s), ⟨by simp, ?_⟩, ?_⟩
    · intro s _
      constructor
      · convert ((dE (-2) s).const_mul 4).sub (dE (-8) s) using 1 <;> first | rfl | ring
      · convert ((dE (-2) s).const_mul (-8)).add ((dE (-8) s).const_mul 8) using 1 <;> first | rfl | ring
    · intro s hs
      change 0 ≤ s at hs
      have h8 : exp (-8*s) ≤ exp (-2*s) := Real.exp_le_exp.mpr (by linarith)
      have hp := Real.exp_pos (-8*s)
      rw [abs_of_nonneg (by linarith : 0 ≤ 4 * exp (-2*s) - exp (-8*s)),
        abs_of_nonpos (by linarith : -8 * exp (-2*s) + 8 * exp (-8*s) ≤ 0)]
      linarith
  · rintro ⟨v,y,hm,hi⟩
    obtain ⟨b,hb⟩ := eventually_atTop.mp (tail hm)
    have ht := hi.mono_set (Ici_subset_Ici.mpr (le_max_left 0 b))
    have ho : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ici (max 0 b)) := by
      apply Integrable.mono' ht aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [norm_one]
      exact hb s ((le_max_right 0 b).trans hs)
    simp [integrableOn_const_iff] at ho


