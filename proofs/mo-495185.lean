import OMAStatements.S_mo_495185

/-!
The map `F` of the statement sends `(a, b)` to `(r t, r (t + 1))` with `t = 1 + g a + g b`.
On `X` the quantity `max (1 - a.1) a.2` is positive, so `g` is continuous and nonnegative there,
`t ≥ 1`, and `r t` lies on the curve. At a fixed point `a = r t` and `b = r (t + 1)`, so
`g a = 1 / max (1/t) (sin (π t))` and `g b = 1 / max (1/(t+1)) (- sin (π t))`. If
`sin (π t) ≤ 1/t` then `g a = t`; otherwise `sin (π t) > 0` and `g b = t + 1`. Both contradict
`t = 1 + g a + g b`.
-/

namespace OMA.Fix

open OMA.S_mo_495185

theorem max_pos {a : ℝ × ℝ} (ha : a ∈ X) : 0 < max (1 - a.1) a.2 := by
  rcases ha with ⟨h0, h1, h2⟩ | ha
  · exact lt_max_of_lt_left (by linarith)
  · have ha' : a = (1, 1) := ha
    subst ha'
    exact lt_max_of_lt_right (by norm_num)

theorem g_nonneg {a : ℝ × ℝ} (ha : a ∈ X) : 0 ≤ g a := (inv_pos.mpr (max_pos ha)).le

theorem r_mem {t : ℝ} (ht : 1 ≤ t) : r t ∈ X := by
  have htpos : 0 < t := by linarith
  have hinvpos : 0 < t⁻¹ := inv_pos.mpr htpos
  have hinv : t⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, div_le_one htpos]
    exact ht
  have h3 : Real.sin (Real.pi * t) = Real.sin (Real.pi / (1 - (1 - t⁻¹))) := by
    rw [sub_sub_cancel, div_inv_eq_mul]
  exact Or.inl ⟨by show 0 ≤ 1 - t⁻¹; linarith, by show 1 - t⁻¹ < 1; linarith, h3⟩

theorem main1 : Set.MapsTo F (X ×ˢ X) (X ×ˢ X) := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  have h1 := g_nonneg ha
  have h2 := g_nonneg hb
  exact ⟨r_mem (t := 1 + g a + g b) (by linarith), r_mem (t := 1 + g a + g b + 1) (by linarith)⟩

theorem g_cont : ContinuousOn g X := by
  unfold g
  apply ContinuousOn.inv₀
  · exact ((continuous_const.sub continuous_fst).max continuous_snd).continuousOn
  · intro a ha
    exact (max_pos ha).ne'

theorem r_cont : ContinuousOn r ({0}ᶜ : Set ℝ) := by
  unfold r
  apply ContinuousOn.prodMk
  · exact continuousOn_const.sub continuousOn_inv₀
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn

theorem T_cont :
    ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => 1 + g z.1 + g z.2) (X ×ˢ X) := by
  have h1 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => g z.1) (X ×ˢ X) :=
    g_cont.comp continuous_fst.continuousOn (fun z hz => hz.1)
  have h2 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => g z.2) (X ×ˢ X) :=
    g_cont.comp continuous_snd.continuousOn (fun z hz => hz.2)
  exact (continuousOn_const.add h1).add h2

theorem main2 : ContinuousOn F (X ×ˢ X) := by
  have hpos : ∀ z ∈ X ×ˢ X, 1 ≤ 1 + g z.1 + g z.2 := fun z hz => by
    have h1 := g_nonneg hz.1
    have h2 := g_nonneg hz.2
    linarith
  have h1 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => r (1 + g z.1 + g z.2)) (X ×ˢ X) :=
    r_cont.comp T_cont (fun z hz => Set.mem_compl_singleton_iff.mpr
      (ne_of_gt (by have := hpos z hz; linarith)))
  have h2 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => r (1 + g z.1 + g z.2 + 1)) (X ×ˢ X) :=
    r_cont.comp (T_cont.add continuousOn_const) (fun z hz => Set.mem_compl_singleton_iff.mpr
      (ne_of_gt (by have := hpos z hz; linarith)))
  exact h1.prodMk h2

theorem main3 : ∀ z ∈ X ×ˢ X, F z ≠ z := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩ hfix
  have hga := g_nonneg ha
  have hgb := g_nonneg hb
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + g a + g b := ⟨_, rfl⟩
  have h1 : r t = a := by
    rw [ht]
    exact congrArg Prod.fst hfix
  have h2 : r (t + 1) = b := by
    rw [ht]
    exact congrArg Prod.snd hfix
  have htpos : 0 < t := by linarith
  have ga : g a = (max t⁻¹ (Real.sin (Real.pi * t)))⁻¹ := by
    rw [← h1]
    show (max (1 - (1 - t⁻¹)) (Real.sin (Real.pi * t)))⁻¹ = _
    rw [sub_sub_cancel]
  have gb : g b = (max (t + 1)⁻¹ (Real.sin (Real.pi * (t + 1))))⁻¹ := by
    rw [← h2]
    show (max (1 - (1 - (t + 1)⁻¹)) (Real.sin (Real.pi * (t + 1))))⁻¹ = _
    rw [sub_sub_cancel]
  have hsin : Real.sin (Real.pi * (t + 1)) = -Real.sin (Real.pi * t) := by
    rw [mul_add, mul_one, Real.sin_add_pi]
  by_cases hs : Real.sin (Real.pi * t) ≤ t⁻¹
  · rw [max_eq_left hs, inv_inv] at ga
    linarith
  · push_neg at hs
    have hpos : 0 < Real.sin (Real.pi * t) := lt_trans (inv_pos.mpr htpos) hs
    have hmax : max (t + 1)⁻¹ (Real.sin (Real.pi * (t + 1))) = (t + 1)⁻¹ := by
      rw [hsin]
      have h3 : (0 : ℝ) < (t + 1)⁻¹ := inv_pos.mpr (by linarith)
      exact max_eq_left (by linarith)
    rw [hmax, inv_inv] at gb
    linarith

end OMA.Fix

theorem OMA.solution : type_of% @OMA.S_mo_495185.main :=
  ⟨OMA.Fix.main1, OMA.Fix.main2, OMA.Fix.main3⟩
