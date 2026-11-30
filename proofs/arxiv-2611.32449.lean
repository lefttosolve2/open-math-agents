import OMAStatements.S_arxiv_2611_32449
import Mathlib

/-!
arxiv-2611.32449: Riccati comparison step of the shock-formation criterion (arXiv 2611.32449,
proof of Theorem 1.2).

Write `c = 1/γ`. First, `g > c` on `[0, T)`: at a first time `s` with `g s ≤ c` we would have
`g > c` on `[0, s)`, hence `g' ≥ 0` there, so `g` is monotone on `[0, s]` and `g s ≥ g 0 > c`.
Second, `ψ t = log (g t - c) - log (g t) - (2/e) c t` has nonnegative derivative, so it is
monotone on `[0, T)`; since `log (g t - c) < log (g t)`, this gives
`(2/e) c t < log (g 0 / (g 0 - c))` for every `t ∈ [0, T)`, which bounds `T`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32449.main := by
  intro γ T g g' hγ hT hcont hderiv h0 hineq
  have hc : 0 < 1 / γ := by positivity
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  -- Step 1: g stays above 1/γ.
  have hpos : ∀ t ∈ Set.Ico 0 T, 1 / γ < g t := by
    intro t1 ht1
    by_contra hcon
    have hcon : g t1 ≤ 1 / γ := not_lt.mp hcon
    have hsub : Set.Icc 0 t1 ⊆ Set.Ico 0 T := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht1.2⟩
    have hclosed : IsClosed (Set.Icc 0 t1 ∩ g ⁻¹' Set.Iic (1 / γ)) :=
      (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hne : (Set.Icc 0 t1 ∩ g ⁻¹' Set.Iic (1 / γ)).Nonempty :=
      ⟨t1, ⟨ht1.1, le_refl _⟩, hcon⟩
    have hbdd : BddBelow (Set.Icc 0 t1 ∩ g ⁻¹' Set.Iic (1 / γ)) :=
      ⟨0, fun x hx => hx.1.1⟩
    have hs := hclosed.csInf_mem hne hbdd
    set s := sInf (Set.Icc 0 t1 ∩ g ⁻¹' Set.Iic (1 / γ)) with hsdef
    have hs1 : s ∈ Set.Icc 0 t1 := hs.1
    have hs2 : g s ≤ 1 / γ := hs.2
    have hbefore : ∀ x, 0 ≤ x → x < s → 1 / γ < g x := by
      intro x hx0 hxs
      by_contra hx
      have hx : g x ≤ 1 / γ := not_lt.mp hx
      have hxmem : x ∈ Set.Icc 0 t1 ∩ g ⁻¹' Set.Iic (1 / γ) :=
        ⟨⟨hx0, le_trans hxs.le hs1.2⟩, hx⟩
      exact absurd (csInf_le hbdd hxmem) (not_le.mpr hxs)
    have hsub2 : Set.Icc 0 s ⊆ Set.Ico 0 T :=
      fun x hx => ⟨hx.1, lt_of_le_of_lt (le_trans hx.2 hs1.2) ht1.2⟩
    have hmono : MonotoneOn g (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s) (hcont.mono hsub2)
      · rw [interior_Icc]
        intro x hx
        exact (hderiv x ⟨hx.1, lt_of_lt_of_le hx.2 (hsub2 ⟨hs1.1, le_refl _⟩).2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        have hxT : x ∈ Set.Ioo 0 T := ⟨hx.1, lt_of_lt_of_le hx.2 (hsub2 ⟨hs1.1, le_refl _⟩).2.le⟩
        rw [(hderiv x hxT).deriv]
        have hgx := hbefore x hx.1.le hx.2
        have h1 := hineq x hxT hgx.le
        have h2 : 0 ≤ 2 / Real.exp 1 * g x * (g x - 1 / γ) := by
          have : 0 < g x := lt_trans hc hgx
          have : 0 ≤ g x - 1 / γ := by linarith
          positivity
        linarith
    have := hmono ⟨le_refl _, hs1.1⟩ ⟨hs1.1, le_refl _⟩ hs1.1
    linarith
  -- Step 2: the log comparison.
  have hmono : MonotoneOn
      (fun t => Real.log (g t - 1 / γ) - Real.log (g t) - 2 / Real.exp 1 * (1 / γ) * t)
      (Set.Ico 0 T) := by
    have hD : ∀ x ∈ Set.Ioo 0 T, HasDerivAt
        (fun t => Real.log (g t - 1 / γ) - Real.log (g t) - 2 / Real.exp 1 * (1 / γ) * t)
        (g' x / (g x - 1 / γ) - g' x / g x - 2 / Real.exp 1 * (1 / γ)) x := by
      intro x hx
      have hgx := hpos x ⟨hx.1.le, hx.2⟩
      have hd := hderiv x hx
      have h1 : HasDerivAt (fun t => Real.log (g t - 1 / γ)) (g' x / (g x - 1 / γ)) x :=
        (hd.sub_const (1 / γ)).log (by linarith)
      have h2 : HasDerivAt (fun t => Real.log (g t)) (g' x / g x) x :=
        hd.log (by linarith)
      have h3 : HasDerivAt (fun t : ℝ => 2 / Real.exp 1 * (1 / γ) * t)
          (2 / Real.exp 1 * (1 / γ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 / Real.exp 1 * (1 / γ))
      exact (h1.sub h2).sub h3
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 T)
    · apply ContinuousOn.sub
      · apply ContinuousOn.sub
        · have hc1 : ContinuousOn (fun t => g t - 1 / γ) (Set.Ico 0 T) :=
            hcont.sub continuousOn_const
          exact hc1.log (fun t ht => by have := hpos t ht; linarith)
        · exact hcont.log (fun t ht => by have := hpos t ht; linarith)
      · exact (continuous_const.mul continuous_id).continuousOn
    · rw [interior_Ico]
      intro x hx
      exact (hD x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(hD x hx).deriv]
      have hgx := hpos x ⟨hx.1.le, hx.2⟩
      have hg0 : 0 < g x := lt_trans hc hgx
      have hgc : 0 < g x - 1 / γ := by linarith
      have h1 := hineq x hx hgx.le
      have key : g' x / (g x - 1 / γ) - g' x / g x - 2 / Real.exp 1 * (1 / γ)
          = (1 / γ) * (g' x - 2 / Real.exp 1 * g x * (g x - 1 / γ)) / (g x * (g x - 1 / γ)) := by
        have gen : ∀ (c a d k : ℝ), a ≠ 0 → a - c ≠ 0 →
            d / (a - c) - d / a - k * c = c * (d - k * a * (a - c)) / (a * (a - c)) := by
          intro c a d k ha hac
          field_simp
          ring
        exact gen (1 / γ) (g x) (g' x) (2 / Real.exp 1) hg0.ne' hgc.ne'
      rw [key]
      have : 0 ≤ g' x - 2 / Real.exp 1 * g x * (g x - 1 / γ) := by linarith
      positivity
  have hbound : ∀ t ∈ Set.Ico 0 T,
      t < Real.exp 1 * γ / 2 * Real.log (γ * g 0 / (γ * g 0 - 1)) := by
    intro t ht
    have hm := hmono ⟨le_refl _, hT⟩ ht ht.1
    simp only at hm
    have hgt := hpos t ht
    have hg0 : 0 < g 0 := lt_trans hc h0
    have hlt : Real.log (g t - 1 / γ) < Real.log (g t) :=
      Real.log_lt_log (by linarith) (by linarith)
    have harg : γ * g 0 / (γ * g 0 - 1) = g 0 / (g 0 - 1 / γ) := by
      have h1 : g 0 - 1 / γ ≠ 0 := by linarith
      have h2 : γ * g 0 - 1 ≠ 0 := by
        have : γ * g 0 - 1 = γ * (g 0 - 1 / γ) := by field_simp
        rw [this]
        exact mul_ne_zero hγ.ne' h1
      field_simp
    rw [harg, Real.log_div hg0.ne' (by linarith)]
    have hk : 2 / Real.exp 1 * (1 / γ) * t < Real.log (g 0) - Real.log (g 0 - 1 / γ) := by
      linarith
    have ht' : t = Real.exp 1 * γ / 2 * (2 / Real.exp 1 * (1 / γ) * t) := by
      field_simp
    have hpos' : 0 < Real.exp 1 * γ / 2 := by positivity
    calc t = Real.exp 1 * γ / 2 * (2 / Real.exp 1 * (1 / γ) * t) := ht'
      _ < Real.exp 1 * γ / 2 * (Real.log (g 0) - Real.log (g 0 - 1 / γ)) :=
        mul_lt_mul_of_pos_left hk hpos'
  -- Step 3: conclude.
  by_contra hcon
  have hcon := not_le.mp hcon
  have hmem : max (Real.exp 1 * γ / 2 * Real.log (γ * g 0 / (γ * g 0 - 1))) 0 ∈ Set.Ico 0 T :=
    ⟨le_max_right _ _, max_lt hcon hT⟩
  exact absurd (hbound _ hmem) (not_lt.mpr (le_max_left _ _))
