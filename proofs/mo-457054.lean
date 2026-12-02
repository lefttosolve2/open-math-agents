import OMAStatements.S_mo_457054
import Mathlib

theorem OMA.S457054_bound (X : ℝ → ℝ → ℝ)
    (hd : ∀ x t, 0 ≤ t → HasDerivWithinAt (X x) (-(X x t) ^ 3) (Set.Ici 0) t)
    (t : ℝ) (ht : 0 < t) (x : ℝ) : (X x t) ^ 2 * (2 * t) ≤ 1 := by
  set u := X x with hu
  have hcont : ContinuousOn u (Set.Ici 0) := fun s hs => (hd x s hs).continuousWithinAt
  have hder : ∀ s, 0 < s → HasDerivAt u (-(u s) ^ 3) s := fun s hs =>
    (hd x s hs.le).hasDerivAt (Ici_mem_nhds hs)
  have hgd : ∀ s, 0 < s → HasDerivAt (fun r => u r ^ 2) (-2 * (u s) ^ 4) s := by
    intro s hs
    have h : HasDerivAt (fun r => u r ^ 2) ((↑(2:ℕ):ℝ) * u s ^ (2 - 1) * -u s ^ 3) s :=
      (hder s hs).pow 2
    have e : (↑(2:ℕ):ℝ) * u s ^ (2 - 1) * -u s ^ 3 = -2 * u s ^ 4 := by
      norm_num
      ring
    rw [e] at h
    exact h
  rcases (sq_nonneg (u t)).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  -- g s ≥ g t for s in [0,t]
  have hmono : ∀ s, 0 ≤ s → s ≤ t → u t ^ 2 ≤ u s ^ 2 := by
    intro s hs hst
    rcases hst.eq_or_lt with h | h
    · rw [h]
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun r => u r ^ 2) (fun r => -2 * (u r) ^ 4) h
      ((hcont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hs))).pow 2)
      (fun r hr => hgd r (lt_of_le_of_lt hs hr.1))
    have hts : 0 < t - s := by linarith
    have : u t ^ 2 - u s ^ 2 = -2 * u c ^ 4 * (t - s) := by
      rw [hc']; field_simp
    nlinarith [pow_nonneg (sq_nonneg (u c)) 2]
  have gpos : ∀ s, 0 ≤ s → s ≤ t → 0 < u s ^ 2 := fun s hs hst =>
    lt_of_lt_of_le hpos (hmono s hs hst)
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun r => (u r ^ 2)⁻¹ - 2 * r)
    (fun _ => (0:ℝ)) ht
    (by
      intro r hr
      refine ContinuousWithinAt.sub ?_ (by fun_prop)
      exact ((hcont r hr.1).pow 2 |>.inv₀ (gpos r hr.1 hr.2).ne').mono Set.Icc_subset_Ici_self)
    (by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hne : u r ≠ 0 := by
        intro h; have := gpos r hr0.le hr.2.le; rw [h] at this; simp at this
      have h1 : HasDerivAt (fun r => (u r ^ 2)⁻¹) (-(-2 * u r ^ 4) / (u r ^ 2) ^ 2) r :=
        (hgd r hr0).inv (pow_ne_zero 2 hne)
      have h2 : HasDerivAt (fun r => (u r ^ 2)⁻¹ - 2 * r)
          (-(-2 * u r ^ 4) / (u r ^ 2) ^ 2 - 2 * 1) r :=
        h1.sub ((hasDerivAt_id r).const_mul 2)
      convert h2 using 1
      rw [show (u r ^ 2) ^ 2 = u r ^ 4 by ring, neg_div, mul_div_assoc,
        div_self (pow_ne_zero 4 hne)]
      ring)
  have h0pos := gpos 0 le_rfl ht.le
  have key : (u t ^ 2)⁻¹ = (u 0 ^ 2)⁻¹ + 2 * t := by
    have : ((u t ^ 2)⁻¹ - 2 * t) - ((u 0 ^ 2)⁻¹ - 2 * 0) = 0 := by
      have hne : t - 0 ≠ 0 := by linarith
      have := hc'.symm
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · exact h
      · exact absurd h hne
    linarith
  have h1 : 2 * t ≤ (u t ^ 2)⁻¹ := by rw [key]; linarith [inv_pos.mpr h0pos]
  have := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [mul_inv_cancel₀ hpos.ne'] at this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_457054.main := by
  intro X _ hd t ht
  refine ⟨fun y => (1 + y ^ 2)⁻¹, Continuous.inv₀ (by fun_prop) (fun y => by positivity), ?_, ?_⟩
  · apply Filter.Tendsto.inv_tendsto_atTop
    refine Filter.tendsto_atTop_mono (fun y => ?_) tendsto_norm_cocompact_atTop
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg y, sq_abs y]
  · intro h
    have hδ : (0:ℝ) < (1 + (2 * t)⁻¹)⁻¹ := by positivity
    obtain ⟨x, hx⟩ := (h.eventually (gt_mem_nhds hδ)).exists
    have hb := OMA.S457054_bound X hd t ht x
    have h2t : 0 < 2 * t := by linarith
    rw [inv_lt_inv₀ (by positivity) (by positivity)] at hx
    have h3 : (2 * t)⁻¹ * (2 * t) < X x t ^ 2 * (2 * t) :=
      mul_lt_mul_of_pos_right (by linarith) h2t
    rw [inv_mul_cancel₀ h2t.ne'] at h3
    linarith
