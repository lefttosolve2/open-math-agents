import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of Exponential Grönwall Closure Lemma on [0, T) (H2)
Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Proves `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2`
with explicit uniform bound `E₁ = Z₀ * Real.exp M_K` by extending `Z` and `K` continuously to `(-∞, T)`
and applying mean-value monotonicity to the integrating-factor product.
-/

noncomputable section

open Set MeasureTheory intervalIntegral Real

namespace NSGronwallClosure

def extLeft (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then f 0 else f t

lemma continuousOn_extLeft {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : ContinuousOn f (Ico 0 T)) :
    ContinuousOn (extLeft f) (Iio T) := by
  intro x hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hev : extLeft f =ᶠ[nhds x] fun _ => f 0 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      unfold extLeft
      simp [mem_Iio.mp hy]
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h0_mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    rcases Metric.continuousWithinAt_iff.mp (hf 0 h0_mem) ε hε with ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, fun y hy hlt_d => ?_⟩
    by_cases hy0 : y < 0
    · have hy_eq : extLeft f y = f 0 := by unfold extLeft; simp [hy0]
      have h0_eq : extLeft f 0 = f 0 := by unfold extLeft; simp
      rw [hy_eq, h0_eq, dist_self]
      exact hε
    · have hy_ge : 0 ≤ y := le_of_not_gt hy0
      have hy_Ico : y ∈ Ico 0 T := ⟨hy_ge, hy⟩
      have hy_eq : extLeft f y = f y := by unfold extLeft; simp [not_lt.mpr hy_ge]
      have h0_eq : extLeft f 0 = f 0 := by unfold extLeft; simp
      rw [hy_eq, h0_eq]
      exact hdist hy_Ico hlt_d
  · have hsub : Ioo 0 T ∈ nhds x := Ioo_mem_nhds hgt hx
    have hev : extLeft f =ᶠ[nhds x] f := by
      filter_upwards [hsub] with y hy
      unfold extLeft
      simp [not_lt.mpr hy.1.le]
    have hcont_f : ContinuousAt f x :=
      (hf x ⟨hgt.le, hx⟩).continuousAt (Ico_mem_nhds hgt hx)
    exact (hcont_f.congr hev.symm).continuousWithinAt

lemma extLeft_eq_of_nonneg {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) : extLeft f t = f t := by
  unfold extLeft
  simp [not_lt.mpr ht]

lemma integral_extLeft_eq {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, extLeft f s) = ∫ s in (0 : ℝ)..t, f s := by
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  exact extLeft_eq_of_nonneg hs.1

lemma intervalIntegrable_on_Iio {f : ℝ → ℝ} {T u : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Iio T)) (hu : u ∈ Iio T) :
    IntervalIntegrable f volume 0 u := by
  refine (hf.mono ?_).intervalIntegrable
  intro s hs
  rw [mem_uIcc] at hs
  rcases hs with ⟨hs0, hsu⟩ | ⟨hsu, hs0⟩
  · exact lt_of_le_of_lt hsu hu
  · exact lt_of_le_of_lt hs0 hT

lemma hasDerivAt_integral_on_Iio {f : ℝ → ℝ} {T u : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Iio T)) (hu : u ∈ Iio T) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f u) u := by
  have hcontAt : ContinuousAt f u := hf.continuousAt (isOpen_Iio.mem_nhds hu)
  exact integral_hasDerivAt_right
    (intervalIntegrable_on_Iio hT hf hu)
    (hf.stronglyMeasurableAtFilter isOpen_Iio u hu)
    hcontAt

end NSGronwallClosure

open NSGronwallClosure

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro T hT Z K Z₀ M_K hZ_cont hK_cont _hZ_nn hK_nn hZ₀ _hMK hK_int hZ_ineq
  refine ⟨Z₀ * Real.exp M_K, by positivity, fun t ht => ?_⟩
  have hZ'_cont : ContinuousOn (extLeft Z) (Iio T) := continuousOn_extLeft hT hZ_cont
  have hK'_cont : ContinuousOn (extLeft K) (Iio T) := continuousOn_extLeft hT hK_cont
  have hKZ'_cont : ContinuousOn (fun s => extLeft K s * extLeft Z s) (Iio T) :=
    hK'_cont.mul hZ'_cont
  let I_K : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, extLeft K s
  let g : ℝ → ℝ := fun u => Z₀ + ∫ s in (0 : ℝ)..u, extLeft K s * extLeft Z s
  let h : ℝ → ℝ := fun u => g u * Real.exp (-I_K u)
  have h_hasDeriv : ∀ u ∈ Ico 0 T,
      HasDerivAt h ((K u * Z u - K u * g u) * Real.exp (-I_K u)) u := by
    intro u hu
    have hIK_d : HasDerivAt I_K (K u) u := by
      have hd := hasDerivAt_integral_on_Iio hT hK'_cont hu.2
      rwa [extLeft_eq_of_nonneg hu.1] at hd
    have hg_d : HasDerivAt g (K u * Z u) u := by
      have hd := (hasDerivAt_integral_on_Iio hT hKZ'_cont hu.2).const_add Z₀
      rw [extLeft_eq_of_nonneg hu.1, extLeft_eq_of_nonneg hu.1] at hd
      exact hd
    have hexp_d : HasDerivAt (fun x => Real.exp (-I_K x)) (Real.exp (-I_K u) * (-K u)) u :=
      (hIK_d.neg).exp
    have hmul := hg_d.mul hexp_d
    have hval : K u * Z u * Real.exp (-I_K u) + g u * (Real.exp (-I_K u) * -K u) =
        (K u * Z u - K u * g u) * Real.exp (-I_K u) := by ring
    rwa [hval] at hmul
  have h_cont : ContinuousOn h (Ico 0 T) := fun u hu =>
    (h_hasDeriv u hu).continuousAt.continuousWithinAt
  have h_deriv_nonpos : ∀ u ∈ interior (Ico 0 T), deriv h u ≤ 0 := by
    intro u hu
    have hu_Ico : u ∈ Ico 0 T := interior_subset hu
    rw [(h_hasDeriv u hu_Ico).deriv]
    have hZu_le_gu : Z u ≤ g u := by
      have hint_eq : (∫ s in (0 : ℝ)..u, extLeft K s * extLeft Z s) =
          ∫ s in (0 : ℝ)..u, K s * Z s := by
        refine integral_congr fun s hs => ?_
        rw [uIcc_of_le hu_Ico.1] at hs
        rw [extLeft_eq_of_nonneg hs.1, extLeft_eq_of_nonneg hs.1]
      dsimp [g]
      rw [hint_eq]
      exact hZ_ineq u hu_Ico
    have hKu_nn : 0 ≤ K u := hK_nn u hu_Ico
    have hdiff_nonpos : K u * Z u - K u * g u ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hdiff_nonpos (Real.exp_pos _).le
  have h_anti : AntitoneOn h (Ico 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Ico 0 T) h_cont
      (fun u hu => (h_hasDeriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      h_deriv_nonpos
  have h0_mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have h_le_h0 : h t ≤ h 0 := h_anti h0_mem ht ht.1
  have hh0 : h 0 = Z₀ := by
    simp [h, g, I_K]
  have hIK_t : I_K t = ∫ s in (0 : ℝ)..t, K s := integral_extLeft_eq ht.1
  have hg_t : g t = Z₀ + ∫ s in (0 : ℝ)..t, K s * Z s := by
    dsimp [g]
    congr 1
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    rw [extLeft_eq_of_nonneg hs.1, extLeft_eq_of_nonneg hs.1]
  have hgt_le : g t ≤ Z₀ * Real.exp M_K := by
    have h1 : g t * Real.exp (-I_K t) ≤ Z₀ := by linarith
    have h2 : g t ≤ Z₀ * Real.exp (I_K t) := by
      calc g t = (g t * Real.exp (-I_K t)) * Real.exp (I_K t) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ Z₀ * Real.exp (I_K t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : Real.exp (I_K t) ≤ Real.exp M_K := by
      rw [hIK_t]
      exact Real.exp_le_exp.mpr (hK_int t ht)
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 hZ₀)
  have hZt_le_gt : Z t ≤ g t := by
    rw [hg_t]
    exact hZ_ineq t ht
  exact le_trans hZt_le_gt hgt_le

end
