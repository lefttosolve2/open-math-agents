import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

-- Credit: @zainhash
/-!
# A short-interval sign-change criterion for distinct zeta zeros

The leading Riemann–von Mangoldt term gives the dyadic zero intensity. A
lower bound on the fraction of short windows whose endpoints have opposite
signs then gives a lower bound on the distinct count. Each such window
contains a critical-line zero, and one zero can account for a set of starting
points of length at most the window length.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1

open Filter Set MeasureTheory ZetaZeros
open scoped Topology BigOperators

/-- The leading cumulative Riemann–von Mangoldt term. -/
def H1 : Prop :=
  Tendsto (fun T : ℝ => (N riemannZeta 0 T : ℝ) / (T * (Real.log T / (2 * Real.pi))))
    atTop (𝓝 1)

/-- For some fixed shift below one mean spacing, the probability of opposite
endpoint signs is at least the normalized shift times an arbitrarily small
relative loss. -/
def H2 : Prop :=
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop,
    let h := a / (Real.log T / (2 * Real.pi))
    let Z := fun t : ℝ => (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re
    (1 - ε) * a * T ≤ volume.real {t ∈ Icc T (2 * T - h) | Z t * Z (t + h) < 0}

lemma critical_re (t : ℝ) : (1 / 2 + (t : ℂ) * Complex.I).re = 1 / 2 := by
  simp

lemma critical_continuous :
    Continuous (fun t : ℝ => (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re) := by
  have hline : Continuous (fun t : ℝ => 1 / 2 + (t : ℂ) * Complex.I) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  have hne₀ : (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [critical_re] at this
    norm_num at this
  have hne₁ : (1 / 2 + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [critical_re] at this
    norm_num at this
  have hin : ContinuousAt (fun u : ℝ => 1 / 2 + (u : ℂ) * Complex.I) t := hline.continuousAt
  have hcompleted : ContinuousAt completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I) :=
    (differentiableAt_completedZeta hne₀ hne₁).continuousAt
  have hcomp := ContinuousAt.comp_of_eq hcompleted hin rfl
  exact ContinuousAt.comp_of_eq Complex.continuous_re.continuousAt hcomp rfl

open Complex ComplexConjugate in
lemma critical_zero {t : ℝ}
    (h : (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re = 0) :
    riemannZeta (1 / 2 + (t : ℂ) * Complex.I) = 0 := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  have hs : s.re = 1 / 2 := critical_re t
  have hs₀ : s ≠ 0 := by
    intro he
    rw [he, zero_re] at hs
    norm_num at hs
  have hg (w : ℂ) : Gammaℝ (conj w) = conj (Gammaℝ w) := by
    have harg : ((Real.pi : ℂ)).arg ≠ Real.pi := by
      rw [arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_ne_zero.symm
    have hpow : (Real.pi : ℂ) ^ (-conj w / 2) = conj ((Real.pi : ℂ) ^ (-w / 2)) := by
      simpa only [map_div₀, map_neg, map_ofNat, conj_ofReal] using
        cpow_conj (Real.pi : ℂ) (-w / 2) harg
    have hgamma : Gamma (conj w / 2) = conj (Gamma (w / 2)) := by
      simpa only [map_div₀, map_ofNat] using Gamma_conj (w / 2)
    rw [Gammaℝ_def, Gammaℝ_def, map_mul, hpow, hgamma]
  have hmul {w : ℂ} (hw : w ≠ 0) (hwr : 0 < w.re) :
      completedRiemannZeta w = riemannZeta w * Gammaℝ w :=
    (div_eq_iff (Gammaℝ_ne_zero_of_re_pos hwr)).mp (riemannZeta_def_of_ne_zero hw).symm
  have hconj : conj s = 1 - s := by
    apply Complex.ext
    · simp only [conj_re, sub_re, one_re, hs]
      norm_num
    · simp
  have hstar : conj (completedRiemannZeta s) = completedRiemannZeta s := by
    have hsr : 0 < s.re := by rw [hs]; norm_num
    have hsc₀ : conj s ≠ 0 := by simpa using hs₀
    have hscr : 0 < (conj s).re := by simpa using hsr
    calc
      conj (completedRiemannZeta s) = completedRiemannZeta (conj s) := by
        rw [hmul hs₀ hsr, hmul hsc₀ hscr, map_mul, ← hg, ← riemannZeta_conj]
      _ = completedRiemannZeta s := hconj ▸ completedRiemannZeta_one_sub s
  change (completedRiemannZeta s).re = 0 at h
  have hz : completedRiemannZeta s = 0 := by
    rw [← conj_eq_iff_re.mp hstar, h, ofReal_zero]
  change riemannZeta s = 0
  rw [riemannZeta_def_of_ne_zero hs₀, hz, zero_div]

lemma zero_between {f : ℝ → ℝ} (hf : Continuous f) {t h : ℝ} (hh : 0 < h)
    (hs : f t * f (t + h) < 0) : ∃ x ∈ Ioo t (t + h), f x = 0 := by
  have horder : t ≤ t + h := by linarith
  have hzero : (0 : ℝ) ∈ uIcc (f t) (f (t + h)) := by
    rcases mul_neg_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [uIcc_comm, uIcc_of_le (hb.le.trans ha.le)]
      exact ⟨hb.le, ha.le⟩
    · rw [uIcc_of_le (ha.le.trans hb.le)]
      exact ⟨ha.le, hb.le⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_uIcc hf.continuousOn hzero
  rw [uIcc_of_le horder] at hx
  have ht : t ≠ x := by
    intro he
    rw [he, hfx, zero_mul] at hs
    exact (lt_irrefl _ hs)
  have hth : x ≠ t + h := by
    intro he
    rw [← he, hfx, mul_zero] at hs
    exact (lt_irrefl _ hs)
  exact ⟨x, ⟨hx.1.lt_of_ne ht, hx.2.lt_of_ne hth⟩, hfx⟩

lemma sign_change_measure_le {T h : ℝ} (hT : 0 < T) (hh : 0 < h) :
    let Z := fun t : ℝ => (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re
    volume.real {t ∈ Icc T (2 * T - h) | Z t * Z (t + h) < 0} ≤
      h * Nd riemannZeta T (2 * T) := by
  classical
  let S := (OMA.R_riemannZeta_simple_prop_one_hundred_R1.finite_window hT).toFinset
  have hS : (S : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) := Set.Finite.coe_toFinset _
  let I := fun z : ℂ => Icc (z.im - h) z.im
  let U := ⋃ z ∈ S, I z
  have hU : U ⊆ Icc (T - h) (2 * T) := by
    intro t ht
    obtain ⟨z, ht⟩ := mem_iUnion.mp ht
    obtain ⟨hz, ht⟩ := mem_iUnion.mp ht
    have hw : z ∈ nontrivialZeros riemannZeta T (2 * T) := hS ▸ (show z ∈ (S : Set ℂ) from hz)
    exact ⟨by dsimp [I] at ht; linarith [ht.1, hw.2.2.2.1], ht.2.trans hw.2.2.2.2⟩
  have cover :
      {t ∈ Icc T (2 * T - h) |
        (completedRiemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re *
          (completedRiemannZeta (1 / 2 + ((t + h : ℝ) : ℂ) * Complex.I)).re < 0} ⊆ U := by
    intro t ⟨ht, hsign⟩
    obtain ⟨x, hx, hz⟩ := zero_between critical_continuous hh hsign
    let z : ℂ := 1 / 2 + (x : ℂ) * Complex.I
    have hi : z.im = x := by simp [z]
    have hr : z.re = 1 / 2 := critical_re x
    have hmem : z ∈ nontrivialZeros riemannZeta T (2 * T) := by
      refine ⟨critical_zero hz, by rw [hr]; norm_num, by rw [hr]; norm_num, ?_, ?_⟩
      · rw [hi]; exact ht.1.trans_lt hx.1
      · rw [hi]; linarith [hx.2, ht.2]
    have hzS : z ∈ S := by change z ∈ (S : Set ℂ); rwa [hS]
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzS, by dsimp [I]; rw [hi]; exact ⟨by linarith [hx.2], hx.1.le⟩⟩⟩
  have hNd : Nd riemannZeta T (2 * T) = S.card := by simp [Nd, ← hS]
  dsimp only
  calc
    _ ≤ volume.real U :=
      measureReal_mono cover (measure_ne_top_of_subset hU measure_Icc_lt_top.ne)
    _ ≤ ∑ z ∈ S, volume.real (I z) := measureReal_biUnion_finset_le S I
    _ = h * Nd riemannZeta T (2 * T) := by
      rw [hNd]
      simp [I, Real.volume_real_Icc, max_eq_left hh.le, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b48f78438221c0ff052643f061aa2cc05349cdc1/reductions/riemannZeta.simple_prop_one_hundred.R1.H2.R2.lean (via LTS Wiki)
lemma dyadic_add {T : ℝ} (hT : 0 < T) :
    N riemannZeta 0 (2 * T) = N riemannZeta 0 T + N riemannZeta T (2 * T) := by
  classical
  have firstFinite : (nontrivialZeros riemannZeta 0 T).Finite := by
    apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + T)).finite_riemannZeta_zeros).subset
    intro z ⟨hz, hre, hre', him, him'⟩
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
      rw [abs_of_pos hre, abs_of_pos him]
      linarith)
  let A := firstFinite.toFinset
  let D := (OMA.R_riemannZeta_simple_prop_one_hundred_R1.finite_window hT).toFinset
  have hA : (A : Set ℂ) = nontrivialZeros riemannZeta 0 T := Set.Finite.coe_toFinset _
  have hD : (D : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) := Set.Finite.coe_toFinset _
  have hU : ((A ∪ D : Finset ℂ) : Set ℂ) = nontrivialZeros riemannZeta 0 (2 * T) := by
    rw [Finset.coe_union, hA, hD]
    ext z
    simp only [Set.mem_union, nontrivialZeros, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hz, h₀, h₁, h₂, h₃⟩ | ⟨hz, h₀, h₁, h₂, h₃⟩)
      · exact ⟨hz, h₀, h₁, h₂, by linarith⟩
      · exact ⟨hz, h₀, h₁, hT.trans h₂, h₃⟩
    · rintro ⟨hz, h₀, h₁, h₂, h₃⟩
      rcases le_or_gt z.im T with h | h
      · exact Or.inl ⟨hz, h₀, h₁, h₂, h⟩
      · exact Or.inr ⟨hz, h₀, h₁, h, h₃⟩
  have hdis : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro z za zd
    have h₁ : z ∈ nontrivialZeros riemannZeta 0 T := hA ▸ (show z ∈ (A : Set ℂ) from za)
    have h₂ : z ∈ nontrivialZeros riemannZeta T (2 * T) := hD ▸ (show z ∈ (D : Set ℂ) from zd)
    exact h₂.2.2.2.1.not_ge h₁.2.2.2.2
  unfold N Complex.zeroCountOn
  rw [← hU, ← hA, ← hD, finsum_mem_coe_finset, finsum_mem_coe_finset,
    finsum_mem_coe_finset, Finset.sum_union hdis]

lemma dyadic_rvm (rvm : H1) :
    Tendsto (fun T : ℝ => (N riemannZeta T (2 * T) : ℝ) / (T * (Real.log T / (2 * Real.pi))))
      atTop (𝓝 1) := by
  unfold H1 at rvm
  let M := fun T : ℝ => T * (Real.log T / (2 * Real.pi))
  have dbl : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hs : Tendsto (fun T : ℝ => 2 * (1 + Real.log 2 / Real.log T)) atTop (𝓝 2) := by
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (hone.add (Real.tendsto_log_atTop.const_div_atTop (Real.log 2))).const_mul (2 : ℝ)
    simpa only [add_zero, mul_one] using h
  have ht := ((rvm.comp dbl).mul hs).sub rvm
  rw [one_mul, show (2 : ℝ) - 1 = 1 by norm_num] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hT₀ : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT
  have hL₂ : 0 < Real.log (2 * T) := Real.log_pos (by linarith)
  have hsplit : (N riemannZeta 0 (2 * T) : ℝ) =
      (N riemannZeta 0 T : ℝ) + (N riemannZeta T (2 * T) : ℝ) := by
    exact_mod_cast dyadic_add hT₀
  change (N riemannZeta 0 (2 * T) : ℝ) / M (2 * T) *
        (2 * (1 + Real.log 2 / Real.log T)) - (N riemannZeta 0 T : ℝ) / M T =
      (N riemannZeta T (2 * T) : ℝ) / M T
  have hm : 2 * (1 + Real.log 2 / Real.log T) = M (2 * T) / M T := by
    dsimp [M]
    rw [Real.log_mul (by norm_num) hT₀.ne']
    field_simp [hT₀.ne', hL.ne', Real.pi_ne_zero]
    ring
  have hM₂ : M (2 * T) ≠ 0 := by dsimp [M]; positivity
  rw [hm, div_mul_div_cancel₀ hM₂, ← sub_div, hsplit, add_sub_cancel_left]

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1.H2 := by
  intro rvm signs k hk
  let ε : ℝ := 1 / (2 * (k : ℝ) + 1)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [ε]; positivity,
    (div_lt_one hden).2 (by linarith)⟩
  obtain ⟨a, ha, hsigns⟩ := signs ε hε
  have hupper := (dyadic_rvm rvm).eventually_lt_const (show (1 : ℝ) < 1 + ε by linarith [hε.1])
  have hev : ∀ᶠ T : ℝ in atTop, k * N riemannZeta T (2 * T) ≤ (k + 1) * Nd riemannZeta T (2 * T) := by
    filter_upwards [hsigns, hupper, eventually_gt_atTop (1 : ℝ)] with T hsign hn hT
    let L := Real.log T / (2 * Real.pi)
    have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
    have hT₀ : 0 < T := by linarith
    have hvol := sign_change_measure_le hT₀ (div_pos ha.1 hL)
    have hcount : (1 - ε) * a * T ≤ (a / L) * Nd riemannZeta T (2 * T) :=
      hsign.trans hvol
    rw [div_mul_eq_mul_div, le_div_iff₀ hL] at hcount
    have hlow : (1 - ε) * (T * L) ≤ (Nd riemannZeta T (2 * T) : ℝ) := by
      apply le_of_mul_le_mul_left _ ha.1
      convert hcount using 1
      ring
    have hhigh : (N riemannZeta T (2 * T) : ℝ) ≤ (1 + ε) * (T * L) :=
      (div_lt_iff₀ (mul_pos hT₀ hL)).mp hn |>.le
    have hbalance : (k : ℝ) * (1 + ε) = (k + 1) * (1 - ε) := by
      dsimp [ε]
      field_simp [hden.ne']
      ring
    have hresult : (k : ℝ) * N riemannZeta T (2 * T) ≤ (k + 1) * Nd riemannZeta T (2 * T) := by
      calc
        _ ≤ (k : ℝ) * ((1 + ε) * (T * L)) := mul_le_mul_of_nonneg_left hhigh (by positivity)
        _ = (k + 1) * ((1 - ε) * (T * L)) := by rw [← mul_assoc, hbalance, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
    exact_mod_cast hresult
  exact eventually_atTop.mp hev

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1
