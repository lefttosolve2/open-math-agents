import OMAStatements.S_mo_279575

lemma OMA.mo279575_diff {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x := by
  apply Real.differentiableAt_Gamma
  intro m h
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma OMA.mo279575_iff {x : ℝ} (hx : 0 < x) :
    OMA.S_mo_279575.digamma x = 0 ↔ deriv Real.Gamma x = 0 := by
  unfold OMA.S_mo_279575.digamma
  rw [logDeriv_apply, div_eq_zero_iff]
  have := (Real.Gamma_pos_of_pos hx).ne'
  tauto

lemma OMA.mo279575_uniq (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (h0a : deriv Real.Gamma a = 0) (h0b : deriv Real.Gamma b = 0) : False := by
  have hb : 0 < b := ha.trans hab
  set f : ℝ → ℝ := fun x => Real.log (Real.Gamma x) with hf
  have hd : ∀ x : ℝ, 0 < x → deriv Real.Gamma x = 0 → HasDerivAt f 0 x := by
    intro x hx h0
    have := (OMA.mo279575_diff hx).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'
    simpa [h0] using this
  have hconv : ConvexOn ℝ (Set.Ioi 0) f := Real.convexOn_log_Gamma
  set m := (a + b) / 2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hm0 : 0 < m := ha.trans ham
  have h1 : 0 ≤ slope f a m :=
    hconv.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hm0) ham (hd a ha h0a)
  have h2 : slope f m b ≤ 0 :=
    hconv.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hm0) (Set.mem_Ioi.mpr hb) hmb (hd b hb h0b)
  rw [slope_def_field] at h1 h2
  have h1' : f a ≤ f m := by
    have hpos : 0 < m - a := by linarith
    have := (div_nonneg_iff.mp h1)
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · linarith
    · linarith
  have h2' : f b ≤ f m := by
    have hpos : 0 < b - m := by linarith
    by_contra hcon
    have : 0 < (f b - f m) / (b - m) := div_pos (by linarith) hpos
    linarith
  have hmid : ∀ x y : ℝ, 0 < x → 0 < y → f ((x + y) / 2) ≤ (f x + f y) / 2 := by
    intro x y hx hy
    have := hconv.2 (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : (1 / 2 : ℝ) * x + 1 / 2 * y = (x + y) / 2 := by ring
    rw [e] at this
    linarith
  have h3 := hmid a b ha hb
  have hshift : ∀ x : ℝ, 0 < x → f (x + 1) = Real.log x + f x := by
    intro x hx
    simp only [hf]
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  have h4 := hmid (a + 1) (b + 1) (by linarith) (by linarith)
  have e2 : (a + 1 + (b + 1)) / 2 = m + 1 := by rw [hm]; ring
  rw [e2, hshift m hm0, hshift a ha, hshift b hb] at h4
  have hlog : Real.log (a * b) < Real.log (m * m) := by
    apply Real.log_lt_log (mul_pos ha hb)
    rw [hm]
    nlinarith
  rw [Real.log_mul ha.ne' hb.ne', Real.log_mul hm0.ne' hm0.ne'] at hlog
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_279575.main := by
  have hcont : ∀ s : Set ℝ, s ⊆ Set.Ioi 0 → ContinuousOn Real.Gamma s := by
    intro s hs x hx
    exact (OMA.mo279575_diff (hs hx)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (by norm_num : (1 : ℝ) < 2)
    (hcont _ (fun x hx => Set.mem_Ioi.mpr (by linarith [hx.1])))
    (by rw [Real.Gamma_one, Real.Gamma_two])
  have hcpos : 0 < c := by linarith [hc.1]
  have huniq : ∀ y : ℝ, 0 < y → deriv Real.Gamma y = 0 → y = c := by
    intro y hy hy0
    rcases lt_trichotomy y c with h | h | h
    · exact (OMA.mo279575_uniq y c hy h hy0 hc0).elim
    · exact h
    · exact (OMA.mo279575_uniq c y hcpos h hc0 hy0).elim
  refine ⟨c, hcpos, (OMA.mo279575_iff hcpos).mpr hc0, ?_, ?_⟩
  · intro y hy hy0
    exact huniq y hy ((OMA.mo279575_iff hy).mp hy0)
  · apply strictMonoOn_of_deriv_pos (convex_Ioi c)
      (hcont _ (fun x hx => Set.mem_Ioi.mpr (hcpos.trans hx)))
    intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hcpos.trans hx
    have hmono : MonotoneOn (deriv Real.Gamma) (Set.Ioi 0) :=
      Real.convexOn_Gamma.monotoneOn_deriv (fun y hy => OMA.mo279575_diff hy)
    have hle : deriv Real.Gamma c ≤ deriv Real.Gamma x :=
      hmono (Set.mem_Ioi.mpr hcpos) (Set.mem_Ioi.mpr hx0) hx.le
    rw [hc0] at hle
    refine lt_of_le_of_ne hle ?_
    intro h
    exact (Set.mem_Ioi.mp hx).ne' (huniq x hx0 h.symm)
