import OMAStatements.S_mo_247032

open MeasureTheory OMA.S_mo_247032
open scoped ENNReal NNReal

private noncomputable def clamp (x : ℝ) : ℝ := min (max 0 x) 1

private lemma clamp_lipschitz : LipschitzWith 1 clamp :=
  (LipschitzWith.id.const_max 0).min_const 1

private lemma clamp_bounded : BddAbove (Set.range fun x => |clamp x|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  unfold clamp
  exact abs_le.mpr ⟨le_min ((by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _))
    (by norm_num), min_le_right _ _⟩

private lemma bmo_const_one : bmo (fun _ => 1) = 0 := by
  unfold bmo
  apply le_antisymm (iSup_le fun I => ?_) bot_le
  have h : I.1.2 - I.1.1 ≠ 0 := sub_ne_zero.mpr I.2.ne'
  have hm : intervalMean (fun _ => 1) I.1.1 I.1.2 = 1 := by
    simp [intervalMean, h]
  simp only [hm, sub_self, abs_zero]
  simp [intervalMean]

set_option maxHeartbeats 1000000 in
private lemma bmo_clamp : 0 < bmo clamp := by
  let I : {I : ℝ × ℝ // I.1 < I.2} := ⟨(0, 1), zero_lt_one⟩
  have hm : intervalMean clamp 0 1 = 1 / 2 := by
    unfold intervalMean
    have he : (∫ x in (0 : ℝ)..1, clamp x) = ∫ x in (0 : ℝ)..1, x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      exact fun x hx => by simp [clamp, max_eq_right hx.1, min_eq_left hx.2]
    rw [he, integral_id]
    norm_num
  have hp : 0 < ∫ x in (0 : ℝ)..1, |clamp x - 1 / 2| := by
    refine intervalIntegral.integral_pos zero_lt_one
      (clamp_lipschitz.continuous.sub continuous_const).abs.continuousOn
      (fun _ _ => abs_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    norm_num [clamp]
  refine lt_of_lt_of_le (b := ENNReal.ofReal (intervalMean
    (fun x => |clamp x - intervalMean clamp 0 1|) 0 1)) ?_ ?_
  · rw [ENNReal.ofReal_pos, hm]
    simpa [intervalMean] using hp
  · exact le_iSup (fun I => ENNReal.ofReal
      (intervalMean (fun x => |clamp x - intervalMean clamp I.1.1 I.1.2|) I.1.1 I.1.2)) I

private lemma clamp_unbounded (C : ℝ≥0)
    (h : ∀ g : ℝ → ℝ, LocallyIntegrable g volume → bmo g ≠ ⊤ →
      bmo (fun x => g x * clamp x) ≤ (C : ℝ≥0∞) * bmo g) : False := by
  have ht := h (fun _ => 1) continuous_const.locallyIntegrable (by simp [bmo_const_one])
  exact bmo_clamp.not_ge (by simpa [bmo_const_one] using ht)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247032.main) := by
  rintro (h | h)
  · obtain ⟨C, hC⟩ := h clamp clamp_lipschitz.continuous clamp_bounded
    exact clamp_unbounded C hC
  · obtain ⟨C, hC⟩ := h clamp clamp_lipschitz clamp_bounded
    exact clamp_unbounded C hC
