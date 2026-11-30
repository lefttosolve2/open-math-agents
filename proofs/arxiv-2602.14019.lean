import OMAStatements.S_arxiv_2602_14019
import Mathlib

-- Problem: arXiv 2602.14019, Lemma lem-Gronwall-1 (Gronwall-type inequality)
-- Credit: @yhay81
-- Proof: fix t0, K = A + C (1 + t0)^D, F(t) = int_0^t f(s) (1 + s)^(mu - 1/2) ds,
-- E(s) = exp(-B (1 + s)^(mu + 1/2) / (mu + 1/2)). Then g = E (F + K/B) has
-- g' = E (1+s)^(mu-1/2) (f - B F - K) <= 0 on (0, t0), so g(t0) <= g(0) <= K/B, which gives
-- f(t0) <= K + B F(t0) <= K / E(t0).

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμ1 hA hB hC hD hfc hf0 hf t0 ht0
  set h : ℝ → ℝ := fun s => f s / (1 + s) ^ (1 / 2 - μ) with hh
  have hcont : ContinuousOn h (Ici 0) := by
    apply hfc.div
    · apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx; left; have : (0 : ℝ) ≤ x := hx; linarith
    · intro x hx; have : (0 : ℝ) ≤ x := hx; positivity
  have hw : ∀ s, 0 ≤ s → h s = f s * (1 + s) ^ (μ - 1 / 2) := by
    intro s hs
    simp only [hh]
    rw [show μ - 1 / 2 = -(1 / 2 - μ) by ring, Real.rpow_neg (by linarith), div_eq_mul_inv]
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hF
  set K := A + C * (1 + t0) ^ D with hK
  have hK0 : 0 ≤ K := by positivity
  set P : ℝ → ℝ := fun s => (1 + s) ^ (μ + 1 / 2) / (μ + 1 / 2) with hP
  set E : ℝ → ℝ := fun s => Real.exp (-(B * P s)) with hE
  set g : ℝ → ℝ := fun s => E s * (F s + K / B) with hg
  have hsub : Icc 0 t0 ⊆ Ici 0 := fun x hx => hx.1
  have hint : ∀ x, 0 ≤ x → IntervalIntegrable h MeasureTheory.volume 0 x := by
    intro x hx
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    rw [uIcc_of_le hx]; exact fun y hy => hy.1
  have hFc : ContinuousOn F (Icc 0 t0) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hint t0 ht0)
      (a := 0) (by rw [uIcc_of_le ht0]; exact ⟨le_rfl, ht0⟩)
    rwa [uIcc_of_le ht0] at this
  have hPd : ∀ s, 0 < s → HasDerivAt P ((1 + s) ^ (μ - 1 / 2)) s := by
    intro s hs
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    have := (h1.rpow_const (p := μ + 1 / 2) (Or.inl (by linarith))).div_const (μ + 1 / 2)
    refine this.congr_deriv ?_
    rw [show μ + 1 / 2 - 1 = μ - 1 / 2 by ring]
    field_simp
  have hFd : ∀ s, 0 < s → HasDerivAt F (h s) s := by
    intro s hs
    apply intervalIntegral.integral_hasDerivAt_right (hint s hs.le)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcont.mono fun x hx => le_of_lt hx) s hs
    · exact hcont.continuousAt (Ici_mem_nhds hs)
  have hgd : ∀ s, 0 < s → HasDerivAt g
      (E s * (h s - B * (1 + s) ^ (μ - 1 / 2) * (F s + K / B))) s := by
    intro s hs
    have hEd : HasDerivAt E (Real.exp (-(B * P s)) * (-(B * (1 + s) ^ (μ - 1 / 2)))) s :=
      (((hPd s hs).const_mul B).neg).exp
    have := hEd.mul ((hFd s hs).add_const (K / B))
    refine this.congr_deriv ?_
    simp only [hE]; ring
  have hanti : AntitoneOn g (Icc 0 t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t0)
    · apply ContinuousOn.mul
      · apply ContinuousOn.rexp
        apply ContinuousOn.neg; apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.div_const
        apply ContinuousOn.rpow_const (by fun_prop)
        intro x hx; left; linarith [hx.1]
      · exact hFc.add continuousOn_const
    · intro x hx
      rw [interior_Icc] at hx
      exact (hgd x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hgd x hx.1).deriv]
      have hx0 : 0 < x := hx.1
      have hfx := hf x hx0.le
      have hDx : (1 + x) ^ D ≤ (1 + t0) ^ D :=
        Real.rpow_le_rpow (by linarith) (by linarith [hx.2]) hD
      have hwx : 0 < (1 + x) ^ (μ - 1 / 2) := by positivity
      have key : h x - B * (1 + x) ^ (μ - 1 / 2) * (F x + K / B) ≤ 0 := by
        rw [hw x hx0.le]
        have : f x ≤ K + B * F x := by
          have := hf x hx0.le
          simp only [hF, hh] at this ⊢
          rw [hK]; nlinarith [mul_le_mul_of_nonneg_left hDx hC]
        have e : B * (1 + x) ^ (μ - 1 / 2) * (F x + K / B) =
            (1 + x) ^ (μ - 1 / 2) * (K + B * F x) := by field_simp; ring
        rw [e]
        nlinarith
      have hEx : 0 < E x := Real.exp_pos _
      nlinarith
  have hgg := hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hF0 : F 0 = 0 := by simp [hF]
  have hP0 : 0 < P 0 := by simp only [hP]; norm_num; positivity
  have hE0 : E 0 ≤ 1 := by
    simp only [hE]; rw [Real.exp_le_one_iff]; nlinarith
  have hE0p : 0 ≤ E 0 := (Real.exp_pos _).le
  have hEt : E t0 * Real.exp (B * P t0) = 1 := by
    simp only [hE]; rw [← Real.exp_add]; simp
  have hX : 0 < Real.exp (B * P t0) := Real.exp_pos _
  have hg' : E t0 * (F t0 + K / B) ≤ K / B := by
    have : g 0 ≤ K / B := by
      simp only [hg, hF0, zero_add]
      have : 0 ≤ K / B := by positivity
      nlinarith
    exact hgg.trans this
  have hmain : B * F t0 + K ≤ K * Real.exp (B * P t0) := by
    have h2 := mul_le_mul_of_nonneg_left hg' (by positivity : (0 : ℝ) ≤ B * Real.exp (B * P t0))
    have e1 : B * Real.exp (B * P t0) * (E t0 * (F t0 + K / B)) = B * F t0 + K := by
      have : B * Real.exp (B * P t0) * (E t0 * (F t0 + K / B)) =
          (E t0 * Real.exp (B * P t0)) * (B * F t0 + K) := by field_simp
      rw [this, hEt, one_mul]
    have e2 : B * Real.exp (B * P t0) * (K / B) = K * Real.exp (B * P t0) := by field_simp
    linarith
  have hft := hf t0 ht0
  have hBP : B * P t0 = B / (μ + 1 / 2) * (1 + t0) ^ (μ + 1 / 2) := by simp only [hP]; ring
  have : f t0 ≤ K + B * F t0 := by simp only [hF, hh, hK] at hft ⊢; linarith
  calc f t0 ≤ K * Real.exp (B * P t0) := by linarith
    _ = _ := by rw [hBP, hK]; ring
