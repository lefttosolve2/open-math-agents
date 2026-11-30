import OMAStatements.S_mo_495185

open OMA.S_mo_495185

private theorem denominator_pos {a : ℝ × ℝ} (ha : a ∈ X) :
    0 < max (1 - a.1) a.2 := by
  rcases ha with ha | ha
  · exact (sub_pos.mpr ha.2.1).trans_le (le_max_left _ _)
  · rcases Set.mem_singleton_iff.mp ha with rfl
    exact zero_lt_one.trans_le (le_max_right _ _)

private theorem g_pos {a : ℝ × ℝ} (ha : a ∈ X) : 0 < g a :=
  inv_pos.mpr (denominator_pos ha)

private theorem r_mem {t : ℝ} (ht : 1 ≤ t) : r t ∈ X := by
  have hpos : 0 < t := zero_lt_one.trans_le ht
  have hi : 0 < t⁻¹ := inv_pos.mpr hpos
  refine Or.inl ⟨?_, sub_lt_self _ hi, ?_⟩
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)
  · change Real.sin (Real.pi * t) = Real.sin (Real.pi / (1 - (1 - t⁻¹)))
    rw [sub_sub_cancel, div_inv_eq_mul]

private theorem continuousOn_g : ContinuousOn g X := by
  exact (((continuous_const.sub continuous_fst).max continuous_snd).continuousOn).inv₀
    fun _ ha => (denominator_pos ha).ne'

private theorem g_r_of_sin_nonpos {t : ℝ} (ht : 0 < t)
    (hs : Real.sin (Real.pi * t) ≤ 0) : g (r t) = t := by
  change (max (1 - (1 - t⁻¹)) (Real.sin (Real.pi * t)))⁻¹ = t
  rw [sub_sub_cancel, max_eq_left (hs.trans (inv_nonneg.mpr ht.le)), inv_inv]

theorem OMA.solution : type_of% @OMA.S_mo_495185.main := by
  let T : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => 1 + g z.1 + g z.2
  have hT (z : (ℝ × ℝ) × (ℝ × ℝ)) (hz : z ∈ X ×ˢ X) : 1 ≤ T z := by
    dsimp [T]
    linarith [g_pos hz.1, g_pos hz.2]
  refine ⟨fun z hz => ⟨r_mem (hT z hz), r_mem (by linarith [hT z hz])⟩, ?_, ?_⟩
  · have hcon : ContinuousOn T (X ×ˢ X) :=
      (continuousOn_const.add (continuousOn_g.comp continuous_fst.continuousOn
        fun _ hz => hz.1)).add (continuousOn_g.comp continuous_snd.continuousOn fun _ hz => hz.2)
    have hr {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
        (hc : ContinuousOn f (X ×ˢ X)) (hn : ∀ z ∈ X ×ˢ X, f z ≠ 0) :
        ContinuousOn (fun z => r (f z)) (X ×ˢ X) :=
      (continuousOn_const.sub (hc.inv₀ hn)).prodMk
        (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hc))
    exact (hr hcon fun z hz => by linarith [hT z hz]).prodMk
      (hr (hcon.add continuousOn_const) fun z hz => by linarith [hT z hz])
  · intro z hz he
    have hpos : 0 < T z := by linarith [hT z hz]
    have h₁ : r (T z) = z.1 := congrArg Prod.fst he
    have h₂ : r (T z + 1) = z.2 := congrArg Prod.snd he
    have hsum : T z = 1 + g z.1 + g z.2 := rfl
    rcases le_or_gt (Real.sin (Real.pi * T z)) 0 with hs | hs
    · have hg : g z.1 = T z := h₁ ▸ g_r_of_sin_nonpos hpos hs
      linarith [g_pos hz.2]
    · have hs' : Real.sin (Real.pi * (T z + 1)) ≤ 0 := by
        rw [mul_add, mul_one, Real.sin_add_pi]
        linarith
      have hg : g z.2 = T z + 1 :=
        h₂ ▸ g_r_of_sin_nonpos (by linarith) hs'
      linarith [g_pos hz.1]
