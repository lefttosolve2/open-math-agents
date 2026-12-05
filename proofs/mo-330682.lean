import OMAStatements.S_mo_330682
import Mathlib

open MeasureTheory Filter Topology

lemma OMA.aux_deriv_abs_pos (φ : ℝ → ℝ) (w : ℝ) (hc : ContinuousAt φ w) (hw : 0 < φ w) :
    deriv (fun v => |φ v|) w = deriv φ w := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hc.eventually (lt_mem_nhds hw)] with v hv
  exact abs_of_pos hv

lemma OMA.aux_deriv_abs_neg (φ : ℝ → ℝ) (w : ℝ) (hc : ContinuousAt φ w) (hw : φ w < 0) :
    deriv (fun v => |φ v|) w = - deriv φ w := by
  rw [← deriv.neg]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hc.eventually (gt_mem_nhds hw)] with v hv
  simp [abs_of_neg hv]

lemma OMA.aux_deriv_abs_zero (φ : ℝ → ℝ) (w : ℝ) (hw : φ w = 0) :
    deriv (fun v => |φ v|) w = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall (fun v => by simp [hw])

lemma OMA.aux_abs (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (z : ℝ) (hz : φ z = 0 → deriv φ z = 0) :
    DifferentiableAt ℝ (fun w => |φ w|) z ∧
      DifferentiableAt ℝ (deriv (fun w => |φ w|)) z := by
  have hc : Continuous φ := hφ.continuous
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv φ) := by
    have h2 : ContDiff ℝ (1 + 1) φ := by
      have : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
      rw [this]; exact hφ
    have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp h2).2.2
    exact h1.differentiable (by norm_num)
  rcases lt_trichotomy (φ z) 0 with hneg | hzero | hpos
  · have hev : ∀ᶠ w in 𝓝 z, φ w < 0 := hc.continuousAt.eventually (gt_mem_nhds hneg)
    constructor
    · have h1 : (fun w => |φ w|) =ᶠ[𝓝 z] (fun w => - φ w) :=
        hev.mono (fun w hw => abs_of_neg hw)
      exact (hd z).neg.congr_of_eventuallyEq h1
    · have h1 : deriv (fun w => |φ w|) =ᶠ[𝓝 z] (fun w => - deriv φ w) :=
        hev.mono (fun w hw => OMA.aux_deriv_abs_neg φ w hc.continuousAt hw)
      exact (hd' z).neg.congr_of_eventuallyEq h1
  · have h0 := hz hzero
    constructor
    · have h1 : HasDerivAt φ 0 z := h0 ▸ (hd z).hasDerivAt
      have h2 : HasDerivAt (fun w => |φ w|) 0 z := by
        rw [hasDerivAt_iff_isLittleO] at h1 ⊢
        simp only [hzero, abs_zero, sub_zero, smul_zero] at h1 ⊢
        exact h1.abs_left
      exact h2.differentiableAt
    · rcases lt_trichotomy (deriv (deriv φ) z) 0 with h2neg | h2zero | h2pos
      · have hmax : IsLocalMax φ z := isLocalMax_of_deriv_deriv_neg h2neg h0 hc.continuousAt
        have hev0 : ∀ᶠ w in 𝓝 z, φ w ≤ 0 := by
          have : ∀ᶠ w in 𝓝 z, φ w ≤ φ z := hmax
          simpa [hzero] using this
        have hev : ∀ᶠ w in 𝓝 z, ∀ᶠ v in 𝓝 w, φ v ≤ 0 := hev0.eventually_nhds
        have h1 : deriv (fun w => |φ w|) =ᶠ[𝓝 z] (fun w => - deriv φ w) := by
          filter_upwards [hev] with w hw
          rcases (hw.self_of_nhds).lt_or_eq with hlt | heq
          · exact OMA.aux_deriv_abs_neg φ w hc.continuousAt hlt
          · rw [OMA.aux_deriv_abs_zero φ w heq]
            have hm : IsLocalMax φ w := by
              have : ∀ᶠ v in 𝓝 w, φ v ≤ φ w := by rw [heq]; exact hw
              exact this
            rw [hm.deriv_eq_zero]; simp
        exact (hd' z).neg.congr_of_eventuallyEq h1
      · have h1 : HasDerivAt (deriv φ) 0 z := h2zero ▸ (hd' z).hasDerivAt
        have h2 : HasDerivAt (deriv (fun w => |φ w|)) 0 z := by
          rw [hasDerivAt_iff_isLittleO] at h1 ⊢
          simp only [h0, OMA.aux_deriv_abs_zero φ z hzero, sub_zero, smul_zero] at h1 ⊢
          refine Asymptotics.IsBigO.trans_isLittleO ?_ h1
          apply Asymptotics.IsBigO.of_bound 1
          apply Filter.Eventually.of_forall
          intro w
          simp only [Real.norm_eq_abs, one_mul]
          rcases lt_trichotomy (φ w) 0 with a | b | c
          · rw [OMA.aux_deriv_abs_neg φ w hc.continuousAt a, abs_neg]
          · rw [OMA.aux_deriv_abs_zero φ w b]; simp
          · rw [OMA.aux_deriv_abs_pos φ w hc.continuousAt c]
        exact h2.differentiableAt
      · have hmin : IsLocalMin φ z := isLocalMin_of_deriv_deriv_pos h2pos h0 hc.continuousAt
        have hev0 : ∀ᶠ w in 𝓝 z, 0 ≤ φ w := by
          have : ∀ᶠ w in 𝓝 z, φ z ≤ φ w := hmin
          simpa [hzero] using this
        have hev : ∀ᶠ w in 𝓝 z, ∀ᶠ v in 𝓝 w, 0 ≤ φ v := hev0.eventually_nhds
        have h1 : deriv (fun w => |φ w|) =ᶠ[𝓝 z] deriv φ := by
          filter_upwards [hev] with w hw
          rcases (hw.self_of_nhds).lt_or_eq with hlt | heq
          · exact OMA.aux_deriv_abs_pos φ w hc.continuousAt hlt
          · rw [OMA.aux_deriv_abs_zero φ w heq.symm]
            have hm : IsLocalMin φ w := by
              have : ∀ᶠ v in 𝓝 w, φ w ≤ φ v := by rw [← heq]; exact hw
              exact this
            rw [hm.deriv_eq_zero]
        exact (hd' z).congr_of_eventuallyEq h1
  · have hev : ∀ᶠ w in 𝓝 z, 0 < φ w := hc.continuousAt.eventually (lt_mem_nhds hpos)
    constructor
    · have h1 : (fun w => |φ w|) =ᶠ[𝓝 z] φ :=
        hev.mono (fun w hw => abs_of_pos hw)
      exact (hd z).congr_of_eventuallyEq h1
    · have h1 : deriv (fun w => |φ w|) =ᶠ[𝓝 z] deriv φ :=
        hev.mono (fun w hw => OMA.aux_deriv_abs_pos φ w hc.continuousAt hw)
      exact (hd' z).congr_of_eventuallyEq h1

lemma OMA.aux_countable (G : ℝ → ℝ) (hG : Differentiable ℝ G) (k : ℝ) :
    Set.Countable {z : ℝ | G z = k ∧ deriv G z ≠ 0} := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable
  rw [discreteTopology_subtype_iff]
  intro z hz
  have h1 : ∀ᶠ w in 𝓝[≠] z, G w ≠ k := (hG z).hasDerivAt.eventually_ne hz.2
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [h1] with w hw hw'
  exact hw hw'.1

theorem OMA.solution : type_of% @OMA.S_mo_330682.main := by
  intro n f hf hpos _ _ x a c hc h
  have hg : ContDiff ℝ 3 (fun t => Real.log (f t)) := hf.log (fun t => (hpos t).ne')
  set g : ℝ → ℝ := fun t => Real.log (f t) with hgdef
  set G : ℝ → ℝ := fun z => g (x + c * z) - g x with hGdef
  set S : (Fin n → ℝ) → ℝ := fun y => ∑ i, (g (y i) - g (a i)) with hSdef
  have hGc : ContDiff ℝ 3 G :=
    (hg.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).sub contDiff_const
  have hGd : Differentiable ℝ G := hGc.differentiable (by norm_num)
  have hG'c : Continuous (deriv G) := hGc.continuous_deriv (by norm_num)
  have hSc : Continuous S := by
    apply continuous_finsetSum
    intro i _
    exact (hg.continuous.comp (continuous_apply i)).sub continuous_const
  refine ⟨{p | G p.1 + S p.2 = 0 ∧ deriv G p.1 ≠ 0}, ?_, ?_, ?_⟩
  · apply MeasurableSet.inter
    · exact (isClosed_eq ((hGc.continuous.comp continuous_fst).add (hSc.comp continuous_snd))
        continuous_const).measurableSet
    · exact (isOpen_ne_fun (hG'c.comp continuous_fst) continuous_const).measurableSet
  · have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | G p.1 + S p.2 = 0 ∧ deriv G p.1 ≠ 0} := by
      apply MeasurableSet.inter
      · exact (isClosed_eq ((hGc.continuous.comp continuous_fst).add (hSc.comp continuous_snd))
          continuous_const).measurableSet
      · exact (isOpen_ne_fun (hG'c.comp continuous_fst) continuous_const).measurableSet
    rw [Measure.prod_apply_symm hm]
    have h0 : ∀ y : Fin n → ℝ, volume ((fun z : ℝ => (z, y)) ⁻¹'
        {p : ℝ × (Fin n → ℝ) | G p.1 + S p.2 = 0 ∧ deriv G p.1 ≠ 0}) = 0 := by
      intro y
      apply Set.Countable.measure_zero
      refine (OMA.aux_countable G hGd (- S y)).mono ?_
      intro z hz
      have hz1 : G z + S y = 0 := hz.1
      exact ⟨by linarith, hz.2⟩
    simp only [h0, lintegral_zero]
  · intro p hp
    have hφ : ContDiff ℝ 3 (fun w => Real.exp (G w + S p.2) - 1) :=
      ((hGc.add contDiff_const).exp).sub contDiff_const
    have key := OMA.aux_abs (fun w => Real.exp (G w + S p.2) - 1) (hφ.of_le (by norm_num)) p.1 (by
      intro h0
      have hG0 : G p.1 + S p.2 = 0 := by
        have : Real.exp (G p.1 + S p.2) = 1 := by linarith
        simpa using this
      have hd0 : deriv G p.1 = 0 := by
        by_contra hne
        exact hp ⟨hG0, hne⟩
      have hder : HasDerivAt (fun w => Real.exp (G w + S p.2) - 1)
          (Real.exp (G p.1 + S p.2) * deriv G p.1) p.1 :=
        (((hGd p.1).hasDerivAt.add_const (S p.2)).exp).sub_const 1
      rw [hder.deriv, hd0, mul_zero])
    exact key
