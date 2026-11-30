import OMAStatements.S_mo_59256

/-! The equation is quadratic in `w = x³ y'`: it is equivalent to `p w² - Q w - p f''/2 = 0`,
solved by the quadratic formula. For a prescribed `C³` profile `f`, a solution `y` through
`(x₀, y₀)` is `y(x) = Y(1/(2x₀²) - 1/(2x²))`, where `Y' = W(Y)`, `Y(0) = y₀` is a local integral
curve (Picard-Lindelöf) of the `C¹` root `W = W₊` or `W₋` that is nonzero at `y₀`. -/

open Set Filter Topology OMA.S_mo_59256

namespace OMA.P_mo_59256

lemma L1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ) :
    deriv (fun t => deriv f t ^ 2) z = 2 * deriv f z * deriv (deriv f) z := by
  have h1 : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) hf
  have h2 : Differentiable ℝ (deriv f) := h1.differentiable one_ne_zero
  have h3 : HasDerivAt (fun t => deriv f t ^ 2)
      ((2 : ℕ) * deriv f z ^ (2 - 1) * deriv (deriv f) z) z :=
    (h2 z).hasDerivAt.pow 2
  rw [h3.deriv]
  norm_num

lemma L2 (F p q w b : ℝ) (hw : w ≠ 0) :
    F - w * p - 1 / 4 * (p ^ 2 - w⁻¹ * (2 * p * q)) = b ^ 2 ↔
      p * w ^ 2 - (F - p ^ 2 / 4 - b ^ 2) * w - p * q / 2 = 0 := by
  have e : F - w * p - 1 / 4 * (p ^ 2 - w⁻¹ * (2 * p * q)) - b ^ 2
      = -(p * w ^ 2 - (F - p ^ 2 / 4 - b ^ 2) * w - p * q / 2) / w := by
    field_simp
    ring
  constructor
  · intro h
    have h0 : -(p * w ^ 2 - (F - p ^ 2 / 4 - b ^ 2) * w - p * q / 2) / w = 0 := by
      rw [← e, h]; ring
    rcases div_eq_zero_iff.mp h0 with h' | h'
    · linarith
    · exact absurd h' hw
  · intro h
    rw [h, neg_zero, zero_div] at e
    linarith

lemma L3 (p Q q w : ℝ) (hp : p ≠ 0) :
    p * w ^ 2 - Q * w - p * q / 2 = 0 ↔
      0 ≤ Q ^ 2 + 2 * p ^ 2 * q ∧
        (w = (Q + Real.sqrt (Q ^ 2 + 2 * p ^ 2 * q)) / (2 * p) ∨
          w = (Q - Real.sqrt (Q ^ 2 + 2 * p ^ 2 * q)) / (2 * p)) := by
  have e : (2 * p * w - Q) ^ 2 = (Q ^ 2 + 2 * p ^ 2 * q) + 4 * p * (p * w ^ 2 - Q * w - p * q / 2) := by
    ring
  have h2p : 2 * p ≠ 0 := mul_ne_zero two_ne_zero hp
  constructor
  · intro h
    rw [h, mul_zero, add_zero] at e
    refine ⟨e ▸ sq_nonneg _, ?_⟩
    have hs : Real.sqrt (Q ^ 2 + 2 * p ^ 2 * q) = |2 * p * w - Q| := by
      rw [← e, Real.sqrt_sq_eq_abs]
    rcases abs_choice (2 * p * w - Q) with h' | h'
    · left
      rw [hs, h', eq_div_iff h2p]
      ring
    · right
      rw [hs, h', eq_div_iff h2p]
      ring
  · rintro ⟨hD, h | h⟩
    · have h1 : 2 * p * w - Q = Real.sqrt (Q ^ 2 + 2 * p ^ 2 * q) := by
        rw [h]; field_simp; ring
      have h3 : 4 * p * (p * w ^ 2 - Q * w - p * q / 2) = 0 := by
        have := Real.sq_sqrt hD
        rw [← h1] at this
        linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (by linarith : p = 0) hp
      · exact h4
    · have h1 : 2 * p * w - Q = -Real.sqrt (Q ^ 2 + 2 * p ^ 2 * q) := by
        rw [h]; field_simp; ring
      have h3 : 4 * p * (p * w ^ 2 - Q * w - p * q / 2) = 0 := by
        have := Real.sq_sqrt hD
        rw [show Real.sqrt (Q ^ 2 + 2 * p ^ 2 * q) = -(2 * p * w - Q) by rw [h1]; ring] at this
        linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (by linarith : p = 0) hp
      · exact h4

lemma P1 (b : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (y : ℝ → ℝ) (x : ℝ) (hx : x ≠ 0)
    (hy : deriv y x ≠ 0) :
    (lhs f y x = b ^ 2 ↔
        (deriv f (y x) = 0 ∧ f (y x) = b ^ 2) ∨
        (deriv f (y x) ≠ 0 ∧ 0 ≤ disc b f (y x) ∧
          (x ^ 3 * deriv y x = rootP b f (y x) ∨ x ^ 3 * deriv y x = rootM b f (y x)))) := by
  have hw : x ^ 3 * deriv y x ≠ 0 := mul_ne_zero (pow_ne_zero 3 hx) hy
  unfold lhs
  rw [L1 hf, L2 _ _ _ _ _ hw]
  by_cases hp : deriv f (y x) = 0
  · rw [hp]
    constructor
    · intro h
      have h' : (f (y x) - b ^ 2) * (x ^ 3 * deriv y x) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h' with h'' | h''
      · left; exact ⟨rfl, by linarith⟩
      · exact absurd h'' hw
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · rw [h]; ring
      · exact absurd rfl h
  · have hq := L3 (deriv f (y x)) (qCoef b f (y x)) (deriv (deriv f) (y x))
      (x ^ 3 * deriv y x) hp
    unfold disc rootP rootM
    unfold qCoef at hq ⊢
    rw [hq]
    constructor
    · intro h; exact Or.inr ⟨hp, h⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h hp
      · exact h

lemma S1 (x0 : ℝ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => (2 * x0 ^ 2)⁻¹ - (2 * x ^ 2)⁻¹) ((x ^ 3)⁻¹) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul 2
  have h2 := (h1.inv (by positivity)).const_sub ((2 * x0 ^ 2)⁻¹)
  have key : -(-(2 * ((2 : ℕ) * x ^ (2 - 1))) / (2 * x ^ 2) ^ 2) = (x ^ 3)⁻¹ := by
    norm_num
    field_simp
  rw [key] at h2
  exact h2

lemma E1 (b : ℝ) (f R : ℝ → ℝ) (hf2 : ContDiff ℝ 2 f) (hR : R = rootP b f ∨ R = rootM b f)
    (x0 y0 : ℝ) (hx0 : x0 ≠ 0) (hRc : ContDiffAt ℝ 1 R y0) (hR0 : R y0 ≠ 0)
    (hp0 : deriv f y0 ≠ 0) (hD0 : 0 < disc b f y0) (hpc : Continuous (deriv f))
    (hDc : Continuous (disc b f)) :
    ∃ y : ℝ → ℝ, y x0 = y0 ∧ ∃ ε > 0, ∀ x ∈ Ioo (x0 - ε) (x0 + ε),
        DifferentiableAt ℝ y x ∧ deriv y x ≠ 0 ∧ lhs f y x = b ^ 2 := by
  obtain ⟨Y, hY0, ε, hε, hY⟩ :=
    hRc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun x : ℝ => (2 * x0 ^ 2)⁻¹ - (2 * x ^ 2)⁻¹ := ⟨_, rfl⟩
  have hs0 : s x0 = 0 := by rw [hs]; exact sub_self _
  have hsd : ∀ x, x ≠ 0 → HasDerivAt s ((x ^ 3)⁻¹) x := by
    intro x hx; rw [hs]; exact S1 x0 x hx
  have hsc : ContinuousAt s x0 := (hsd x0 hx0).continuousAt
  have hYc : ContinuousAt Y 0 := (hY 0 (by constructor <;> linarith)).continuousAt
  have hyc : ContinuousAt (fun x => Y (s x)) x0 := hYc.comp_of_eq hsc hs0
  have hy0 : Y (s x0) = y0 := by rw [hs0, hY0]
  have e1 : ∀ᶠ x in 𝓝 x0, s x ∈ Ioo (0 - ε) (0 + ε) :=
    hsc.preimage_mem_nhds (by rw [hs0]; exact Ioo_mem_nhds (by linarith) (by linarith))
  have e2 : ∀ᶠ x in 𝓝 x0, x ≠ 0 := eventually_ne_nhds hx0
  have e3 : ∀ᶠ x in 𝓝 x0, R (Y (s x)) ≠ 0 :=
    (hRc.continuousAt.comp_of_eq hyc hy0).eventually_ne (by simpa [hy0] using hR0)
  have e4 : ∀ᶠ x in 𝓝 x0, deriv f (Y (s x)) ≠ 0 :=
    (hpc.continuousAt.comp_of_eq hyc hy0).eventually_ne (by simpa [hy0] using hp0)
  have e5 : ∀ᶠ x in 𝓝 x0, 0 < disc b f (Y (s x)) :=
    (hDc.continuousAt.comp_of_eq hyc hy0).tendsto.eventually_const_lt (by simpa [hy0] using hD0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨fun x => Y (s x), hy0, δ, hδ, ?_⟩
  intro x hx
  have hdist : dist x x0 < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hball hdist
  have hd : HasDerivAt (fun x => Y (s x)) (R (Y (s x)) * (x ^ 3)⁻¹) x :=
    (hY (s x) h1).comp x (hsd x h2)
  have hderiv : deriv (fun x => Y (s x)) x = R (Y (s x)) * (x ^ 3)⁻¹ := hd.deriv
  have hw : x ^ 3 * deriv (fun x => Y (s x)) x = R (Y (s x)) := by
    rw [hderiv]; field_simp
  have hyne : deriv (fun x => Y (s x)) x ≠ 0 := by
    rw [hderiv]; exact mul_ne_zero h3 (inv_ne_zero (pow_ne_zero 3 h2))
  refine ⟨hd.differentiableAt, hyne, ?_⟩
  refine (P1 b f hf2 (fun x => Y (s x)) x h2 hyne).mpr (Or.inr ⟨h4, h5.le, ?_⟩)
  rcases hR with rfl | rfl
  · left; exact hw
  · right; exact hw

end OMA.P_mo_59256

open OMA.P_mo_59256 in
theorem OMA.solution : type_of% @OMA.S_mo_59256.main := by
  intro b
  refine ⟨fun f hf y x hx hy => P1 b f hf y x hx hy, ?_⟩
  intro f hf x0 y0 hx0 hp0 hD0
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hd2 : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (n := 2) hf
  have hd1 : ContDiff ℝ 1 (deriv f) := hd2.of_le (by norm_num)
  have hdd : ContDiff ℝ 1 (deriv (deriv f)) := ContDiff.deriv' (n := 1) hd2
  have hQ : ContDiff ℝ 1 (qCoef b f) := by
    unfold qCoef
    exact (hf1.sub ((hd1.pow 2).div_const 4)).sub contDiff_const
  have hD : ContDiff ℝ 1 (disc b f) := by
    unfold disc
    exact (hQ.pow 2).add ((contDiff_const.mul (hd1.pow 2)).mul hdd)
  have hsq : ContDiffAt ℝ 1 (fun t => Real.sqrt (disc b f t)) y0 :=
    hD.contDiffAt.sqrt hD0.ne'
  have hden : ContDiffAt ℝ 1 (fun t => 2 * deriv f t) y0 :=
    (contDiff_const.mul hd1).contDiffAt
  have hden0 : 2 * deriv f y0 ≠ 0 := mul_ne_zero two_ne_zero hp0
  have hRP : ContDiffAt ℝ 1 (rootP b f) y0 := by
    unfold rootP
    exact (hQ.contDiffAt.add hsq).div hden hden0
  have hRM : ContDiffAt ℝ 1 (rootM b f) y0 := by
    unfold rootM
    exact (hQ.contDiffAt.sub hsq).div hden hden0
  have hpc : Continuous (deriv f) := hd1.continuous
  have hDc : Continuous (disc b f) := hD.continuous
  by_cases h : rootP b f y0 = 0
  · have hdiff : rootP b f y0 - rootM b f y0 = Real.sqrt (disc b f y0) / deriv f y0 := by
      unfold rootP rootM
      field_simp
      ring
    have hsqp : 0 < Real.sqrt (disc b f y0) := Real.sqrt_pos.mpr hD0
    have hM : rootM b f y0 ≠ 0 := by
      intro hM
      rw [h, hM, sub_zero] at hdiff
      exact (div_ne_zero hsqp.ne' hp0) hdiff.symm
    exact E1 b f (rootM b f) hf2 (Or.inr rfl) x0 y0 hx0 hRM hM hp0 hD0 hpc hDc
  · exact E1 b f (rootP b f) hf2 (Or.inl rfl) x0 y0 hx0 hRP h hp0 hD0 hpc hDc
