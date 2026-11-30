import OMAStatements.S_mo_433945

open MeasureTheory Set Filter OMA.S_mo_433945

private theorem failsWeakMixing (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ¬ WeakMixing (shuffle a b) := by
  intro hw
  let A : Set ℝ := Ioc b 1
  have hA : MeasurableSet A := measurableSet_Ioc
  have hsub : A ⊆ Icc 0 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hm : (deck A).toReal = 1 - b := by
    rw [deck, Measure.restrict_apply hA, inter_eq_left.mpr hsub, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
  have hf {x : ℝ} (hx : x ∈ A) : shuffle a b x = x := by
    have hx' : b < x := hx.1
    simp [shuffle, not_lt.mpr (by linarith : a ≤ x), not_le.mpr hx']
  have hit (k : ℕ) {x : ℝ} (hx : x ∈ A) : (shuffle a b)^[k] x = x :=
    Function.iterate_fixed (hf hx) k
  have hs (k : ℕ) : A ∩ ((shuffle a b)^[k]) ⁻¹' A = A :=
    inter_eq_left.mpr fun x hx => by
      change (shuffle a b)^[k] x ∈ A
      rw [hit k hx]
      exact hx
  let c : ℝ := |1 - b - (1 - b) * (1 - b)|
  have hc : 0 < c := by
    apply abs_pos.mpr
    have hpos : 0 < (1 - b) * b := mul_pos (by linarith) (by linarith)
    have heq : 1 - b - (1 - b) * (1 - b) = (1 - b) * b := by ring
    rw [heq]
    exact ne_of_gt hpos
  have hlim := hw A A hA hA
  have hev : (fun n : ℕ =>
      (∑ k ∈ Finset.range n,
        |(deck (A ∩ ((shuffle a b)^[k]) ⁻¹' A)).toReal -
          (deck A).toReal * (deck A).toReal|) / (n : ℝ)) =ᶠ[atTop] fun _ => c := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [hs, hm, ← show c = |1 - b - (1 - b) * (1 - b)| from rfl,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c (by exact_mod_cast (show n ≠ 0 by omega))
  have hzero : c = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev)
  exact (ne_of_gt hc) hzero

theorem OMA.solution : type_of% @OMA.S_mo_433945.main := by
  have h : ∀ᵐ x : ℝ ∂deck, x ∈ Ioo (0 : ℝ) 1 := by
    rw [deck, ← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1)]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [h] with y hy
  filter_upwards [h] with z hz
  exact failsWeakMixing _ _ (lt_min hy.1 hz.1)
    (le_trans (min_le_left _ _) (le_max_left _ _)) (max_lt hy.2 hz.2)
