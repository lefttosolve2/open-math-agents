import OMAStatements.S_mo_302846
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  have htrans : ∀ (u : ℝ → ℝ) (z : ℝ),
      OMA.S_mo_302846.functional (fun x => u (x - z)) = OMA.S_mo_302846.functional u := by
    intro u z
    unfold OMA.S_mo_302846.functional
    rw [integral_sub_right_eq_self (fun x => |u x|) z]
  refine ⟨fun u v h => ?_, htrans, ?_⟩
  · unfold OMA.S_mo_302846.functional
    congr 2
    exact integral_congr_ae (h.mono (fun x hx => by simp only [hx]))
  rintro ⟨f, hf, hrep⟩
  -- f (0,0) = 0
  have h00 : f (0, 0) = 0 := by
    have h := hrep (fun _ => 0) contDiff_const HasCompactSupport.zero
    simp only [OMA.S_mo_302846.functional, abs_zero, integral_zero, deriv_const] at h
    rw [lintegral_const] at h
    simp at h
    exact h.symm.symm
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := fun x => b x
  let ψ : ℝ → ℝ := fun x => φ (x - 10)
  have hφs : ∀ x, 2 < x → φ x = 0 := by
    intro x hx
    have : x ∉ Function.support φ := by
      show x ∉ Function.support b
      rw [b.support_eq]
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
      show 2 ≤ |x|
      rw [abs_of_pos (by linarith)]; linarith
    simpa using this
  have hψs : ∀ x, x < 8 → ψ x = 0 := by
    intro x hx
    have : x - 10 ∉ Function.support φ := by
      show x - 10 ∉ Function.support b
      rw [b.support_eq]
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
      show 2 ≤ |x - 10|
      rw [abs_of_neg (by linarith)]; linarith
    simpa using this
  have hφc : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := b.contDiff
  have hψc : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := hφc.comp (contDiff_id.sub contDiff_const)
  have hφk : HasCompactSupport φ := b.hasCompactSupport
  have hψk : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (7 : ℝ)) (b := 13))
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · exact hψs x (by linarith)
    · exact hφs (x - 10) (by linarith)
  have hφn : ∀ x, 0 ≤ φ x := fun x => b.nonneg
  have hψn : ∀ x, 0 ≤ ψ x := fun x => b.nonneg
  have hφi : Integrable φ := hφc.continuous.integrable_of_hasCompactSupport hφk
  have hψi : Integrable ψ := hψc.continuous.integrable_of_hasCompactSupport hψk
  set I := ∫ x, φ x with hI
  have hIpos : 0 < I := b.integral_pos
  have hψI : ∫ x, ψ x = I := integral_sub_right_eq_self (fun x => φ x) 10
  have hFφ : OMA.S_mo_302846.functional φ = ENNReal.ofReal (I ^ 2) := by
    unfold OMA.S_mo_302846.functional
    congr 2
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => abs_of_nonneg (hφn x)))
  have hFψ : OMA.S_mo_302846.functional ψ = ENNReal.ofReal (I ^ 2) := by
    rw [show ψ = (fun x => φ (x - 10)) from rfl, htrans, hFφ]
  have hFu : OMA.S_mo_302846.functional (φ + ψ) = ENNReal.ofReal ((2 * I) ^ 2) := by
    unfold OMA.S_mo_302846.functional
    congr 2
    have hab : ∀ x, |(φ + ψ) x| = φ x + ψ x := fun x => by
      simp only [Pi.add_apply]; exact abs_of_nonneg (add_nonneg (hφn x) (hψn x))
    rw [integral_congr_ae (Filter.Eventually.of_forall hab), integral_add hφi hψi, hψI]
    ring
  -- pointwise splitting
  have hpt : ∀ x, f ((φ + ψ) x, deriv (φ + ψ) x) = f (φ x, deriv φ x) + f (ψ x, deriv ψ x) := by
    intro x
    rcases lt_or_ge x 5 with hx | hx
    · have hev : ψ =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds (show x < 8 by linarith)) (fun y hy => hψs y hy)
      have hev2 : (φ + ψ) =ᶠ[nhds x] φ := by
        filter_upwards [hev] with y hy
        simp [hy]
      rw [hev2.deriv_eq, hev.deriv_eq, hev.eq_of_nhds, hev2.eq_of_nhds]
      simp [h00]
    · have hev : φ =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds (show 2 < x by linarith)) (fun y hy => hφs y hy)
      have hev2 : (φ + ψ) =ᶠ[nhds x] ψ := by
        filter_upwards [hev] with y hy
        simp [hy]
      rw [hev2.deriv_eq, hev.deriv_eq, hev.eq_of_nhds, hev2.eq_of_nhds]
      simp [h00]
  have hmeasφ : Measurable (fun x => f (φ x, deriv φ x)) :=
    hf.comp (hφc.continuous.measurable.prodMk
      (hφc.continuous_deriv (by simp)).measurable)
  have hu := hrep (φ + ψ) (hφc.add hψc) (hφk.add hψk)
  rw [hFu, lintegral_congr (fun x => hpt x), lintegral_add_left hmeasφ,
    ← hrep φ hφc hφk, ← hrep ψ hψc hψk, hFφ, hFψ, ← ENNReal.ofReal_add (by positivity)
      (by positivity)] at hu
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hu
  nlinarith
