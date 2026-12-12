import OMAStatements.S_mo_256551
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.RealDeriv

open OMA.S_mo_256551 Set Complex MeasureTheory Filter
open scoped Topology

private lemma splitExtension {g h : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hneg : ∀ z < 0, g z = 0) (hpos : ∀ z ≥ 0, g z = h z)
    (hc : ContinuousOn h (Ici 0)) :
    (∫ z in -R..R, g z) = ∫ z in 0..R, h z := by
  have hm := neg_nonpos.mpr hR.le
  have h₁ : EqOn g (fun _ => 0) (uIoo (-R) 0) := by
    rw [uIoo_of_le hm]
    exact fun z hz => hneg z hz.2
  have h₂ : EqOn g h (uIoo 0 R) := by
    rw [uIoo_of_le hR.le]
    exact fun z hz => hpos z hz.1.le
  have hi₁ : IntervalIntegrable g volume (-R) 0 :=
    intervalIntegrable_const.congr_uIoo h₁.symm
  have hi₂ : IntervalIntegrable g volume 0 R :=
    ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le).congr_uIoo h₂.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_congr_uIoo h₁, intervalIntegral.integral_congr_uIoo h₂,
    intervalIntegral.integral_zero, zero_add]

private lemma normalIdentity {a b c q φ ψ χ g : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hb : ContinuousOn b (Ici 0)) (hq : ContinuousOn q (Ici 0)) (hc : ContinuousOn c (Ici 0))
    (ha : ∀ z ≥ 0, HasDerivWithinAt a (q z + I * b z) (Ici 0) z)
    (hd : ∀ z > 0, HasDerivAt q (-c z) z)
    (hφ : ∀ z, HasDerivAt φ (ψ z) z) (hψ : ∀ z, HasDerivAt ψ (χ z) z) (hχ : Continuous χ)
    (hneg : ∀ z < 0, g z = 0)
    (hpos : ∀ z ≥ 0, g z = c z * φ z + a z * χ z + I * b z * ψ z) :
    (∫ z in -R..R, g z) =
      q 0 * φ 0 - a 0 * ψ 0 - (q R * φ R - a R * ψ R) := by
  have hca : ContinuousOn a (Ici 0) := fun z hz => (ha z hz).continuousWithinAt
  have hcφ : Continuous φ := continuous_iff_continuousAt.mpr fun z => (hφ z).continuousAt
  have hcψ : Continuous ψ := continuous_iff_continuousAt.mpr fun z => (hψ z).continuousAt
  let k := fun z => c z * φ z + a z * χ z + I * b z * ψ z
  let w := fun z => a z * ψ z - q z * φ z
  have hk : ContinuousOn k (Ici 0) :=
    ((hc.mul hcφ.continuousOn).add (hca.mul hχ.continuousOn)).add
      ((continuousOn_const.mul hb).mul hcψ.continuousOn)
  have hw : ContinuousOn w (Ici 0) :=
    (hca.mul hcψ.continuousOn).sub (hq.mul hcφ.continuousOn)
  have dw : ∀ z ∈ Ioo 0 R, HasDerivAt w (k z) z := by
    intro z hz
    have da := (ha z hz.1.le).hasDerivAt (Ici_mem_nhds hz.1)
    have hh := (da.mul (hψ z)).sub ((hd z hz.1).mul (hφ z))
    have he : k z = (q z + I * b z) * ψ z + a z * χ z -
        (-c z * φ z + q z * ψ z) := by
      unfold k
      ring
    rw [he]
    exact hh
  rw [splitExtension hR hneg hpos hk, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hR.le (hw.mono Icc_subset_Ici_self) dw
    ((hk.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR.le)]
  dsimp [w]
  ring

private lemma dmode (ξ z : ℝ) : HasDerivAt (mode ξ) (-I * ξ * mode ξ z) z := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 z := by
    simpa using (hasDerivAt_id' z).ofReal_comp
  simpa only [mode, mul_one, mul_comm (Complex.exp _)] using! (h.const_mul (-I * ξ)).cexp

private lemma ddmode (ξ z : ℝ) :
    HasDerivAt (fun t => -I * ξ * mode ξ t) (-(ξ : ℂ)^2 * mode ξ z) z := by
  have he : -(ξ : ℂ)^2 * mode ξ z = -I * ξ * (-I * ξ * mode ξ z) := by
    rw [← mul_assoc, ← sq, mul_pow, neg_sq, Complex.I_sq]
    ring
  rw [he]
  exact (dmode ξ z).const_mul _

private noncomputable def extZero (u : Field) (z : ℝ) : ℝ → Slice :=
  if 0 ≤ z then u z else 0

private lemma accNeg (u : Field) {z : ℝ} (hz : z < 0) (t : ℝ) (p : Point) (j : Fin 6) :
    acc (extZero u) z t p j = 0 := by
  simp [acc, extZero, not_le.mpr hz]

private lemma greenFormula (A B C : Op) (ha : A 0 = 0) (hb : B 0 = 0) (hc : C 0 = 0)
    (u F : Field) (hu : HalfSpace A B C u F) (t : ℝ) (p : Point) (j : Fin 6)
    (R : ℝ) (hR : 0 < R) (φ ψ χ : ℝ → ℂ)
    (hφ : ∀ z, HasDerivAt φ (ψ z) z) (hψ : ∀ z, HasDerivAt ψ (χ z) z) (hχ : Continuous χ) :
    pairing A B C (extZero u) t p j R φ ψ χ =
      F 0 t p j * φ 0 - A (u 0 t) p j * ψ 0 -
      (F R t p j * φ R - A (u R t) p j * ψ R) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hu t p j
  unfold pairing
  refine normalIdentity hR h₁ h₂ h₃ h₄ ?_ hφ hψ hχ ?_ ?_
  · intro z hz
    rw [neg_sub]
    exact h₅ z hz
  · intro z hz
    rw [accNeg u hz]
    simp [extZero, not_le.mpr hz, ha, hb, hc]
  · intro z hz
    simp only [acc, extZero, if_pos hz]

private lemma freqFormula (A B C : Op) (ha : A 0 = 0) (hb : B 0 = 0) (hc : C 0 = 0)
    (u F : Field) (f : ℝ → Slice) (hf : ∀ t, u 0 t = f t) (hu : HalfSpace A B C u F)
    (t : ℝ) (p : Point) (j : Fin 6) (R : ℝ) (hR : 0 < R) (ξ : ℝ) :
    transform A B C (extZero u) t p j ξ R =
      F 0 t p j + I * ξ * A (f t) p j -
      (F R t p j + I * ξ * A (u R t) p j) * mode ξ R := by
  have eq : transform A B C (extZero u) t p j ξ R =
      pairing A B C (extZero u) t p j R (mode ξ) (fun z => -I * ξ * mode ξ z)
        (fun z => -(ξ : ℂ)^2 * mode ξ z) := by
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    have he : I * (-I) = 1 := by rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
    rw [show ∀ b m : ℂ, I * b * (-I * (ξ : ℂ) * m) = (ξ : ℂ) * b * m from by
      intro b m
      calc
        _ = I * (-I) * (ξ : ℂ) * b * m := by ring
        _ = _ := by rw [he, one_mul]]
    ring
  have hm : Continuous (mode ξ) := continuous_iff_continuousAt.mpr
    fun z => (dmode ξ z).continuousAt
  rw [eq, greenFormula A B C ha hb hc u F hu t p j R hR _ _ _
    (dmode ξ) (ddmode ξ) (continuous_const.mul hm), hf t]
  have h0 : mode ξ 0 = 1 := by simp [mode]
  rw [h0]
  ring

private lemma limitFormula {g P Q : ℝ → ℂ} {S : ℂ} (ξ : ℝ)
    (h : ∀ R > 0, g R = S - (P R + I * ξ * Q R) * mode ξ R)
    (hp : Tendsto P atTop (𝓝 0)) (hq : Tendsto Q atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 S) := by
  have hh : Tendsto (fun R => P R + I * ξ * Q R) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hp.add (hq.const_mul (I * ξ))
  have he : Tendsto (fun R => (P R + I * ξ * Q R) * mode ξ R) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hw : ∀ R, ‖mode ξ R‖ = 1 := by
      intro R
      simp [mode, Complex.norm_exp]
    simp_rw [norm_mul, hw, mul_one]
    exact tendsto_zero_iff_norm_tendsto_zero.mp hh
  have hs := (tendsto_const_nhds (x := S)).sub he
  rw [sub_zero] at hs
  exact hs.congr' ((eventually_gt_atTop 0).mono fun R hR => (h R hR).symm)

theorem OMA.solution : type_of% @OMA.S_mo_256551.main := by
  intro A B C ha hb hc u F f hf hu ht hzero
  refine ⟨?_, extZero u, fun z hz => if_pos hz, fun z hz => if_neg (not_le.mpr hz),
    ?_, ?_, ?_, ?_⟩
  · rw [← show u 0 = f from funext hf]
    exact hzero 0 le_rfl
  · intro z p j
    by_cases hz : 0 ≤ z
    · simpa only [extZero, if_pos hz] using ht z hz p j
    · simp [extZero, hz]
  · intro z
    by_cases hz : 0 ≤ z
    · simpa only [extZero, if_pos hz] using hzero z hz
    · simp [extZero, hz, hasDerivAt_const]
  · intro t p j hF hA ξ
    exact limitFormula ξ (fun R hR => freqFormula A B C ha hb hc u F f hf hu t p j R hR ξ)
      hF hA
  · intro t p j R hR
    refine ⟨?_, freqFormula A B C ha hb hc u F f hf hu t p j R hR⟩
    intro φ ψ χ hφ hψ hχ hφR hψR
    rw [greenFormula A B C ha hb hc u F hu t p j R hR φ ψ χ hφ hψ hχ, hφR, hψR, hf t]
    ring
