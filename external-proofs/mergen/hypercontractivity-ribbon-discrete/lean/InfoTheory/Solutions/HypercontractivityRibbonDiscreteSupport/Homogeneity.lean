import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Moments

open scoped BigOperators

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

variable {m : ℕ} [Nonempty (Fin m)]

private theorem uniformNorm_scale {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    uniformNorm r (fun i => c * f i) = c * uniformNorm r f := by
  simp only [uniformNorm]
  have hpoint (i : Fin m) : ProbDist.uniform.pmf i * (c * f i) ^ r =
      c ^ r * (ProbDist.uniform.pmf i * (f i) ^ r) := by
    rw [Real.mul_rpow hc (hf i)]
    ring
  simp_rw [hpoint, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (ProbDist.uniform.nonneg i) (Real.rpow_nonneg (hf i) _)),
    ← Real.rpow_mul hc, mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Normalization by the mean preserves every class closed under positive scaling. -/
theorem restricted_contraction_of_centered (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (F : (Fin m → ℝ) → Prop)
    (hrescale : ∀ f c, F f → 0 < c → F (fun i => f i / c))
    (hcenter : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → F f → atomMean f = 1 →
      uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → F f →
      uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f := by
  intro f hf hF
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := lt_of_lt_of_le hp₀ hpq
  let c := atomMean f
  have hcn : 0 ≤ c :=
    div_nonneg (Finset.sum_nonneg fun i _ => hf i) (alphabetSize_pos hm).le
  have hscale (g : Fin m → ℝ) (i : Fin m) :
      qscApply hm h0 h1 (fun j => c * g j) i = c * qscApply hm h0 h1 g i := by
    unfold qscApply
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rcases hcn.eq_or_lt with hzero | hpos
  · have hsum : ∑ i, f i = 0 := by
      have h : (∑ i, f i) / (m : ℝ) = 0 := hzero.symm
      exact (div_eq_zero_iff.mp h).resolve_right (alphabetSize_pos hm).ne'
    have hf0 : f = fun i => c * f i := by
      funext i
      have hi : f i ≤ ∑ j, f j :=
        Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
      rw [hsum] at hi
      simp [← hzero, le_antisymm hi (hf i)]
    conv_lhs =>
      rw [hf0, show qscApply hm h0 h1 (fun i => c * f i) =
        (fun i => c * qscApply hm h0 h1 f i) from funext (hscale f)]
    conv_rhs => rw [hf0]
    rw [uniformNorm_scale hq₀ hcn _ (qscApply_nonneg hm h0 h1 f hf),
      uniformNorm_scale hp₀ hcn _ hf, ← hzero]
    simp
  · let g (i : Fin m) := f i / c
    have hg (i : Fin m) : 0 ≤ g i := div_nonneg (hf i) hcn
    have hmean : atomMean g = 1 := by
      change (∑ i, f i / c) / (m : ℝ) = 1
      rw [← Finset.sum_div, div_right_comm]
      change c / c = 1
      exact div_self hpos.ne'
    have hfscale : f = fun i => c * g i := by
      funext i
      dsimp [g]
      rw [mul_div_cancel₀ _ hpos.ne']
    have himage : qscApply hm h0 h1 f = fun i => c * qscApply hm h0 h1 g i := by
      rw [hfscale]
      exact funext (hscale g)
    rw [himage, hfscale, uniformNorm_scale hq₀ hcn _ (qscApply_nonneg hm h0 h1 g hg),
      uniformNorm_scale hp₀ hcn _ hg]
    exact mul_le_mul_of_nonneg_left (hcenter g hg (hrescale f c hF hpos) hmean) hcn

/-- A contraction checked on mean-one nonnegative inputs extends by homogeneity. -/
theorem contraction_of_centered (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hcenter : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → atomMean f = 1 →
      uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) →
      uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f := by
  intro f hf
  exact restricted_contraction_of_centered hm h0 h1 hp hpq (fun _ => True)
    (by simp) (fun g hg _ => hcenter g hg) f hf trivial

end InfoTheory.HypercontractivityRibbonDiscreteSupport
