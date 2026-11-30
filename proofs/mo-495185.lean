import OMAStatements.S_mo_495185

-- F z = (r t, r (t + 1)) with t = 1 + g z.1 + g z.2, and g ≥ 1 on X, so t ≥ 3 and both components lie on the
-- curve part of X. Continuity: max (1 - a.1) a.2 > 0 on X. No fixed point: if z = F z then z.1 = r t,
-- z.2 = r (t + 1); when sin (π t) ≥ 0 we get g z.2 = t + 1, when sin (π t) < 0 we get g z.1 = t, and in both
-- cases 1 + g z.1 + g z.2 > t, contradicting the definition of t.

namespace OMA.Hunt495185

open OMA.S_mo_495185

lemma maxpos {a : ℝ × ℝ} (ha : a ∈ X) : 0 < max (1 - a.1) a.2 ∧ max (1 - a.1) a.2 ≤ 1 := by
  have ha' : (0 ≤ a.1 ∧ a.1 < 1 ∧ a.2 = Real.sin (Real.pi / (1 - a.1))) ∨ a = (1, 1) := ha
  rcases ha' with ⟨h0, h1, h2⟩ | h
  · exact ⟨lt_max_of_lt_left (by linarith),
      max_le (by linarith) (by rw [h2]; exact Real.sin_le_one _)⟩
  · rw [h]
    exact ⟨lt_max_of_lt_right one_pos, max_le (by norm_num) le_rfl⟩

lemma g_ge_one {a : ℝ × ℝ} (ha : a ∈ X) : 1 ≤ g a := by
  obtain ⟨hp, hl⟩ := maxpos ha
  exact (one_le_inv₀ hp).mpr hl

lemma r_mem (t : ℝ) (ht : 1 ≤ t) : r t ∈ X := by
  have ht0 : 0 < t := by linarith
  have hi : 0 < t⁻¹ := inv_pos.mpr ht0
  have hi1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hmem : 0 ≤ (r t).1 ∧ (r t).1 < 1 ∧ (r t).2 = Real.sin (Real.pi / (1 - (r t).1)) := by
    show 0 ≤ 1 - t⁻¹ ∧ 1 - t⁻¹ < 1 ∧
      Real.sin (Real.pi * t) = Real.sin (Real.pi / (1 - (1 - t⁻¹)))
    refine ⟨by linarith, by linarith, ?_⟩
    rw [sub_sub_cancel, div_inv_eq_mul]
  exact Or.inl hmem

lemma mapsTo : Set.MapsTo F (X ×ˢ X) (X ×ˢ X) := by
  intro z hz
  obtain ⟨h1, h2⟩ := Set.mem_prod.mp hz
  have hg1 := g_ge_one h1
  have hg2 := g_ge_one h2
  show r (1 + g z.1 + g z.2) ∈ X ∧ r (1 + g z.1 + g z.2 + 1) ∈ X
  exact ⟨r_mem _ (by linarith), r_mem _ (by linarith)⟩

lemma contOn : ContinuousOn F (X ×ˢ X) := by
  have hm1 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => max (1 - z.1.1) z.1.2) (X ×ˢ X) :=
    ((continuous_const.sub (continuous_fst.comp continuous_fst)).max
      (continuous_snd.comp continuous_fst)).continuousOn
  have hm2 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => max (1 - z.2.1) z.2.2) (X ×ˢ X) :=
    ((continuous_const.sub (continuous_fst.comp continuous_snd)).max
      (continuous_snd.comp continuous_snd)).continuousOn
  have hg1 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => g z.1) (X ×ˢ X) :=
    hm1.inv₀ (fun z hz => (maxpos (Set.mem_prod.mp hz).1).1.ne')
  have hg2 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => g z.2) (X ×ˢ X) :=
    hm2.inv₀ (fun z hz => (maxpos (Set.mem_prod.mp hz).2).1.ne')
  have ht : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => 1 + g z.1 + g z.2) (X ×ˢ X) :=
    (continuousOn_const.add hg1).add hg2
  have ht1 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => 1 + g z.1 + g z.2 + 1) (X ×ˢ X) :=
    ht.add continuousOn_const
  have hr : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, ContinuousOn u (X ×ˢ X) →
      (∀ z ∈ X ×ˢ X, u z ≠ 0) → ContinuousOn (fun z => r (u z)) (X ×ˢ X) := by
    intro u hu h0
    have a : ContinuousOn (fun z => 1 - (u z)⁻¹) (X ×ˢ X) :=
      continuousOn_const.sub (hu.inv₀ h0)
    have b : ContinuousOn (fun z => Real.sin (Real.pi * u z)) (X ×ˢ X) :=
      Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hu)
    exact a.prodMk b
  have p1 : ∀ z ∈ X ×ˢ X, 1 + g z.1 + g z.2 ≠ 0 := by
    intro z hz
    have hg1 := g_ge_one (Set.mem_prod.mp hz).1
    have hg2 := g_ge_one (Set.mem_prod.mp hz).2
    linarith
  have p2 : ∀ z ∈ X ×ˢ X, 1 + g z.1 + g z.2 + 1 ≠ 0 := by
    intro z hz
    have hg1 := g_ge_one (Set.mem_prod.mp hz).1
    have hg2 := g_ge_one (Set.mem_prod.mp hz).2
    linarith
  exact (hr _ ht p1).prodMk (hr _ ht1 p2)

lemma key (t : ℝ) (ht : 3 ≤ t) : 1 + g (r t) + g (r (t + 1)) ≠ t := by
  have ht0 : 0 < t := by linarith
  have hi1 : 0 < t⁻¹ := inv_pos.mpr ht0
  have hi2 : 0 < (t + 1)⁻¹ := inv_pos.mpr (by linarith)
  have e1 : g (r t) = (max t⁻¹ (Real.sin (Real.pi * t)))⁻¹ := by
    show (max (1 - (1 - t⁻¹)) (Real.sin (Real.pi * t)))⁻¹ = _
    rw [sub_sub_cancel]
  have e2 : g (r (t + 1)) = (max (t + 1)⁻¹ (-Real.sin (Real.pi * t)))⁻¹ := by
    show (max (1 - (1 - (t + 1)⁻¹)) (Real.sin (Real.pi * (t + 1))))⁻¹ = _
    rw [sub_sub_cancel, mul_add, mul_one, Real.sin_add_pi]
  rw [e1, e2]
  intro h
  rcases lt_or_ge (Real.sin (Real.pi * t)) 0 with hs | hs
  · have m1 : max t⁻¹ (Real.sin (Real.pi * t)) = t⁻¹ := max_eq_left (by linarith)
    rw [m1, inv_inv] at h
    have p2 : 0 < (max (t + 1)⁻¹ (-Real.sin (Real.pi * t)))⁻¹ :=
      inv_pos.mpr (lt_max_of_lt_left hi2)
    linarith
  · have m2 : max (t + 1)⁻¹ (-Real.sin (Real.pi * t)) = (t + 1)⁻¹ := max_eq_left (by linarith)
    rw [m2, inv_inv] at h
    have p1 : 0 < (max t⁻¹ (Real.sin (Real.pi * t)))⁻¹ :=
      inv_pos.mpr (lt_max_of_lt_left hi1)
    linarith

lemma no_fix (z : (ℝ × ℝ) × (ℝ × ℝ)) (hz : z ∈ X ×ˢ X) : F z ≠ z := by
  intro h
  obtain ⟨h1, h2⟩ := Set.mem_prod.mp hz
  have hg1 := g_ge_one h1
  have hg2 := g_ge_one h2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + g z.1 + g z.2 := ⟨_, rfl⟩
  have e1 : r (1 + g z.1 + g z.2) = z.1 := congrArg Prod.fst h
  have e2 : r (1 + g z.1 + g z.2 + 1) = z.2 := congrArg Prod.snd h
  rw [← ht] at e1 e2
  have ht3 : 3 ≤ t := by rw [ht]; linarith
  have ht' := ht
  rw [← e1, ← e2] at ht'
  exact key t ht3 ht'.symm

end OMA.Hunt495185

theorem OMA.solution : type_of% @OMA.S_mo_495185.main :=
  ⟨OMA.Hunt495185.mapsTo, OMA.Hunt495185.contOn, OMA.Hunt495185.no_fix⟩
