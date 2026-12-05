import OMAStatements.S_mo_373572

open OMA.S_mo_373572 MeasureTheory

private def a (t : ℝ) : ℝ := 2 * (2 * t - 1) ^ 2
private noncomputable def family (t x : ℝ) : ℝ := (Real.cos x - a t) ^ 3

private lemma first (t x : ℝ) :
    deriv (family t) x = -3 * Real.sin x * (Real.cos x - a t) ^ 2 := by
  have h := (((Real.hasDerivAt_cos x).sub_const (a t)).fun_pow 3).deriv
  unfold family
  rw [h]
  norm_num
  ring

private lemma second (t x : ℝ) :
    deriv (deriv (family t)) x =
      -3 * Real.cos x * (Real.cos x - a t) ^ 2 +
        6 * (Real.sin x) ^ 2 * (Real.cos x - a t) := by
  rw [show deriv (family t) = _ from funext (first t)]
  have h := (((Real.hasDerivAt_sin x).const_mul (-3 : ℝ)).mul
    (((Real.hasDerivAt_cos x).sub_const (a t)).fun_pow 2)).deriv
  simp only [Pi.mul_def] at h
  rw [h]
  norm_num
  ring

private lemma endpoint {t : ℝ} (ht : a t = 2) : IsMorse (family t) := by
  intro x hx
  have hbase : Real.cos x - a t ≠ 0 := by nlinarith [Real.cos_le_one x]
  rw [first, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), mul_eq_zero] at hx
  have hsin : Real.sin x = 0 := by simpa [hbase] using hx
  have hcos : Real.cos x ≠ 0 := by
    intro hc
    have := Real.sin_sq_add_cos_sq x
    simp [hsin, hc] at this
  rw [second, hsin]
  simp [hcos, hbase]

theorem OMA.solution : type_of% @OMA.S_mo_373572.main := by
  refine ⟨family, ?_, ?_, endpoint (by norm_num [a]), endpoint (by norm_num [a]), ?_, ?_⟩
  · intro p _
    have hc : AnalyticAt ℝ (fun q : ℝ × ℝ => Real.cos q.2) p :=
      Real.analyticAt_cos.comp analyticAt_snd
    have ha : AnalyticAt ℝ (fun q : ℝ × ℝ => a q.1) p := by
      have hfst : AnalyticAt ℝ (fun q : ℝ × ℝ => q.1) p := analyticAt_fst
      have htwo : AnalyticAt ℝ (fun _ : ℝ × ℝ => (2 : ℝ)) p := analyticAt_const
      have hone : AnalyticAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) p := analyticAt_const
      exact htwo.mul (((htwo.mul hfst).sub hone).pow 2)
    exact (hc.sub ha).pow 3
  · intro t x
    simp [family, Real.cos_add_two_pi]
  · intro t _ hc
    have hlt : Real.cos Real.pi - a t < Real.cos 0 - a t := by simp
    have hv := (Odd.strictMono_pow (by decide : Odd 3)) hlt
    exact hv.ne (hc Real.pi 0)
  · have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆
        {t ∈ Set.Icc (0 : ℝ) 1 | ¬ IsMorse (family t)} := by
      intro t ht
      have h₂ : |2 * t - 1| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hb : a t ≤ 1 := by
        unfold a
        nlinarith [sq_abs (2 * t - 1),
          mul_self_le_mul_self (abs_nonneg _) h₂]
      have hlow : -1 ≤ a t := by unfold a; nlinarith [sq_nonneg (2 * t - 1)]
      have hx : Real.cos (Real.arccos (a t)) = a t := Real.cos_arccos hlow hb
      refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => ?_⟩
      refine h (Real.arccos (a t)) ?_ ?_
      · simp [first, hx]
      · simp [second, hx]
    have hvolume : 0 < volume (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact (hvolume.trans_le (measure_mono hsub)).ne'
