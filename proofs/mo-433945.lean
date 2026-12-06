import OMAStatements.S_mo_433945
open MeasureTheory Set Filter
open scoped Topology

namespace D7Shuffle433945
open OMA.S_mo_433945

lemma tail_fixed {a b x : ℝ} (hab : a ≤ b) (hx : b < x) : shuffle a b x = x := by
  simp only [shuffle, if_neg (show ¬ x < a by linarith), if_neg (not_le.mpr hx)]

lemma not_weak {a b : ℝ} (hab : a ≤ b) (hb0 : 0 < b) (hb1 : b < 1) :
    ¬ WeakMixing (shuffle a b) := by
  intro hmix
  let A : Set ℝ := Ioc b 1
  have hmeas : MeasurableSet A := measurableSet_Ioc
  have hm : (deck A).toReal = 1-b := by
    rw [deck, Measure.restrict_apply hmeas]
    have hsub : A ⊆ Icc 0 1 := by
      intro x hx
      exact ⟨hb0.le.trans hx.1.le, hx.2⟩
    rw [inter_eq_left.mpr hsub, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hb1.le)]
  have hcorr (k : ℕ) : A ∩ ((shuffle a b)^[k]) ⁻¹' A = A := by
    apply inter_eq_left.mpr
    intro x hx
    change ((shuffle a b)^[k]) x ∈ A
    rw [Function.iterate_fixed (tail_fixed hab hx.1) k]
    exact hx
  let c : ℝ := (1-b) - (1-b)*(1-b)
  have hc : 0 < c := by dsimp [c]; nlinarith
  have herror (k : ℕ) :
      |(deck (A ∩ ((shuffle a b)^[k]) ⁻¹' A)).toReal -
        (deck A).toReal * (deck A).toReal| = c := by
    rw [hcorr, hm]
    exact abs_of_pos hc
  have hev : (fun n : ℕ =>
      (∑ k ∈ Finset.range n,
        |(deck (A ∩ ((shuffle a b)^[k]) ⁻¹' A)).toReal -
          (deck A).toReal * (deck A).toReal|) / (n : ℝ)) =ᶠ[atTop] fun _ => c := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [herror, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  have hlim : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n,
        |(deck (A ∩ ((shuffle a b)^[k]) ⁻¹' A)).toReal -
          (deck A).toReal * (deck A).toReal|) / (n : ℝ)) atTop (𝓝 c) :=
    (tendsto_congr' hev).mpr tendsto_const_nhds
  have hc0 : c = 0 := tendsto_nhds_unique hlim (hmix A A hmeas hmeas)
  linarith

lemma interior_ae : ∀ᵐ x ∂deck, x ∈ Ioo (0 : ℝ) 1 := by
  change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ∈ Ioo (0 : ℝ) 1
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma whole : ∀ᵐ y ∂deck, ∀ᵐ z ∂deck,
    ¬ WeakMixing (shuffle (min y z) (max y z)) := by
  filter_upwards [interior_ae] with y hy
  filter_upwards [interior_ae] with z hz
  exact not_weak (min_le_max : min y z ≤ max y z) (lt_max_iff.mpr (Or.inl hy.1)) (max_lt hy.2 hz.2)

end D7Shuffle433945

theorem OMA.solution : type_of% @OMA.S_mo_433945.main := D7Shuffle433945.whole
