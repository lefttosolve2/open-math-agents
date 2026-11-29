import OMAStatements.S_mo_173283
import Mathlib

open MeasureTheory Set

namespace OMA.P_mo_173283

open OMA.S_mo_173283

private theorem restrictInt {g : ℝ → ℝ} {T a b : ℝ} (h : IntervalIntegrable g volume 0 T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable g volume a b :=
  h.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc ha hb)

private theorem main : ∀ (T : ℝ) (f φ : ℝ → ℝ), 0 ≤ T →
    AbsolutelyContinuousOnInterval f 0 T → IntervalIntegrable φ volume 0 T →
    f 0 = 0 → (∀ t ∈ Icc 0 T, 0 ≤ f t) →
    let zero := ∀ t ∈ Icc 0 T, f t = 0
    ((∀ᵐ t ∂volume.restrict (Icc 0 T), deriv f t ≤ φ t * runningMax f t) → zero) ∧
    ((∀ t ∈ Icc 0 T, f t ≤ ∫ s in 0..t, φ s * runningMax f s) → zero) := by
  intro T f φ hT hAC hφ hf0 hnonneg
  let M := runningMax f
  have hc : ContinuousOn f (Icc 0 T) := by simpa [uIcc_of_le hT] using hAC.continuousOn
  have hmax (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∃ u ∈ Icc 0 t, M t = f u ∧ ∀ s ∈ Icc 0 t, f s ≤ M t := by
    obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht.1⟩
      (hc.mono (Icc_subset_Icc le_rfl ht.2))
    have hg : IsGreatest (f '' Icc 0 t) (f u) :=
      ⟨mem_image_of_mem f hu, by rintro v ⟨s, hs, rfl⟩; exact hm hs⟩
    have he : M t = f u := hg.csSup_eq
    refine ⟨u, hu, he, ?_⟩
    rw [he]
    exact fun s hs ↦ hm hs
  have hMnon (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ M t := by
    obtain ⟨_, _, _, hle⟩ := hmax t ht
    simpa only [hf0] using hle 0 ⟨le_rfl, ht.1⟩
  have hMmono : MonotoneOn M (Icc 0 T) := by
    intro a ha b hb hab
    obtain ⟨u, hu, he, _⟩ := hmax a ha
    obtain ⟨_, _, _, hle⟩ := hmax b hb
    rw [he]
    exact hle u ⟨hu.1, hu.2.trans hab⟩
  let clamp := fun t : ℝ ↦ max 0 (min t T)
  have hclamp (t : ℝ) : clamp t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hmon : Monotone (M ∘ clamp) := fun a b hab ↦
    hMmono (hclamp a) (hclamp b) (max_le_max_left _ (min_le_min_right _ hab))
  have hfix (t : ℝ) (ht : t ∈ Icc 0 T) : clamp t = t :=
    by simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  have prodInt (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 T) :
      IntervalIntegrable (fun s ↦ g s * M s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hg ⊢
    have hi := hg.mul_bdd hmon.measurable.aestronglyMeasurable
      (c := M T) (Filter.Eventually.of_forall fun t ↦ by
        rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hMnon _ (hclamp t))]
        exact hMmono (hclamp t) ⟨hT, le_rfl⟩ (hclamp t).2)
    apply hi.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    change g t * M (clamp t) = g t * M t
    rw [hfix t ht]
  have hφM := prodInt φ hφ
  have hφabs : IntervalIntegrable (fun t ↦ |φ t|) volume 0 T := hφ.abs
  have hφabsM := prodInt (fun t ↦ |φ t|) hφabs
  have integral_case (hi : ∀ t ∈ Icc 0 T, f t ≤ ∫ s in 0..t, φ s * M s) :
      ∀ t ∈ Icc 0 T, f t = 0 := by
    have hi' (t : ℝ) (ht : t ∈ Icc 0 T) : f t ≤ ∫ s in 0..t, |φ s| * M s :=
      (hi t ht).trans (intervalIntegral.integral_mono_on ht.1
        (restrictInt hφM le_rfl ht.1 ht.2) (restrictInt hφabsM le_rfl ht.1 ht.2)
        (fun s hs ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (hMnon s ⟨hs.1, hs.2.trans ht.2⟩)))
    let G (t : ℝ) := ∫ s in 0..t, |φ s|
    have hGc : ContinuousOn G (Icc 0 T) := by
      have hg : IntegrableOn (fun t ↦ |φ t|) (uIcc 0 T) volume := by
        rwa [uIcc_of_le hT, ← intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      simpa only [G, uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hg
    obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hGc) 1 zero_lt_one
    have advance (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
        (hd : b - a < δ) (hz : ∀ t ∈ Icc 0 a, f t = 0) : ∀ t ∈ Icc 0 b, f t = 0 := by
      have hmemb : b ∈ Icc 0 T := ⟨ha.trans hab, hb⟩
      have hd' : dist b a < δ := by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hsmall' := hsmall b hmemb a ⟨ha, hab.trans hb⟩ hd'
      have hsplit : G a + (∫ s in a..b, |φ s|) = G b :=
        intervalIntegral.integral_add_adjacent_intervals
          (restrictInt hφabs le_rfl ha (hab.trans hb)) (restrictInt hφabs ha hab hb)
      have hless : (∫ s in a..b, |φ s|) < 1 := by
        rw [Real.dist_eq] at hsmall'
        linarith [le_abs_self (G b - G a)]
      have hleft : (∫ s in 0..a, |φ s| * M s) = 0 := by
        calc
          _ = ∫ _s in 0..a, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            rw [uIcc_of_le ha]
            intro s hs
            obtain ⟨u, hu, hm, _⟩ := hmax s ⟨hs.1, hs.2.trans (hab.trans hb)⟩
            change |φ s| * M s = 0
            rw [hm, hz u ⟨hu.1, hu.2.trans hs.2⟩, mul_zero]
          _ = _ := by simp
      have hxle (x : ℝ) (hx : x ∈ Icc 0 b) : f x ≤ (∫ s in a..b, |φ s|) * M b := by
        have hm := hMnon b hmemb
        by_cases hxa : x ≤ a
        · rw [hz x ⟨hx.1, hxa⟩]
          exact mul_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ ↦ abs_nonneg _)) hm
        have hax := le_of_not_ge hxa
        have hseg := restrictInt hφabs ha hax (hx.2.trans hb)
        have hs := intervalIntegral.integral_add_adjacent_intervals
          (restrictInt hφabsM le_rfl ha (hab.trans hb))
          (restrictInt hφabsM ha hax (hx.2.trans hb))
        rw [hleft, zero_add] at hs
        have hmle := intervalIntegral.integral_mono_on hax
          (restrictInt hφabsM ha hax (hx.2.trans hb)) (hseg.mul_const (M b))
          (fun s hs ↦ mul_le_mul_of_nonneg_left
            (hMmono ⟨ha.trans hs.1, hs.2.trans (hx.2.trans hb)⟩ hmemb (hs.2.trans hx.2))
            (abs_nonneg _))
        rw [intervalIntegral.integral_mul_const] at hmle
        exact ((hi' x ⟨hx.1, hx.2.trans hb⟩).trans (le_of_eq hs.symm)).trans
          (hmle.trans (mul_le_mul_of_nonneg_right
            (intervalIntegral.integral_mono_interval le_rfl hax hx.2
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (restrictInt hφabs ha hab hb)) hm))
      obtain ⟨u, hu, he, hupp⟩ := hmax b hmemb
      have hbzero : M b = 0 := by
        have hu' := hxle u hu
        rw [← he] at hu'
        by_contra hne
        have hpos := lt_of_le_of_ne (hMnon b hmemb) (Ne.symm hne)
        have hm := mul_lt_mul_of_pos_right hless hpos
        linarith
      intro x hx
      exact le_antisymm ((hupp x hx).trans_eq hbzero) (hnonneg x ⟨hx.1, hx.2.trans hb⟩)
    let grid (n : ℕ) := min T ((n : ℝ) * (δ / 2))
    have hgrid0 (n : ℕ) : 0 ≤ grid n := le_min hT (by positivity)
    have hgridT (n : ℕ) : grid n ≤ T := min_le_left _ _
    have hz (n : ℕ) : ∀ t ∈ Icc 0 (grid n), f t = 0 := by
      induction n with
      | zero => simp [grid, min_eq_right hT, hf0]
      | succ n ih =>
        have hdiff : grid (n + 1) - grid n < δ := by
          dsimp [grid]
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          rcases le_total T ((n : ℝ) * (δ / 2)) with h | h
          · rw [min_eq_left h, min_eq_left (by linarith : T ≤ (n : ℝ) * (δ / 2) + δ / 2)]
            linarith
          · rw [min_eq_right h]
            linarith [min_le_right T ((n : ℝ) * (δ / 2) + δ / 2)]
        have hmon' : grid n ≤ grid (n + 1) := by
          dsimp [grid]
          gcongr
          exact Nat.le_succ n
        exact advance _ _ (hgrid0 n) hmon' (hgridT (n + 1)) hdiff ih
    obtain ⟨n, hn⟩ := exists_nat_gt (T / (δ / 2))
    have he : grid n = T := min_eq_left ((div_lt_iff₀ (by positivity)).mp hn).le
    simpa only [he] using hz n
  refine ⟨?_, integral_case⟩
  intro hd
  apply integral_case
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hACt := hAC.mono (by rwa [uIcc_of_le ht.1, uIcc_of_le hT])
  have hAe := ae_mono (Measure.restrict_mono hsub (le_refl volume)) hd
  have hm := intervalIntegral.integral_mono_ae_restrict ht.1 hACt.intervalIntegrable_deriv
    (restrictInt hφM le_rfl ht.1 ht.2) hAe
  simpa only [hACt.integral_deriv_eq_sub, hf0, sub_zero] using hm

end OMA.P_mo_173283

theorem OMA.solution : type_of% @OMA.S_mo_173283.main := OMA.P_mo_173283.main
