import OMAStatements.S_mo_308811

open MeasureTheory Set
open scoped ENNReal

namespace OMA.X_mo_308811

open OMA.S_mo_308811

private abbrev Ω := ZMod 32

private instance : MeasurableSpace Ω := ⊤
private instance : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩

private noncomputable def μ : Measure Ω := (32 : ℝ≥0∞)⁻¹ • Measure.count

private theorem μ_fin (S : Finset Ω) : μ (S : Set Ω) = (32 : ℝ≥0∞)⁻¹ * S.card := by
  simp [μ, Measure.smul_apply]

private theorem μ_prob : IsProbabilityMeasure μ := by
  constructor
  rw [← Finset.coe_univ, μ_fin, Finset.card_univ, ZMod.card]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def T (x : Ω) : Ω := x + 1

private theorem T_preserving : MeasurePreserving T μ μ := by
  have hm : Measurable T := measurable_of_countable T
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  simp only [μ, Measure.smul_apply, smul_eq_mul]
  have hinj : Function.Injective T := fun _ _ h => add_right_cancel h
  have hsurj : Function.Surjective T := fun x => ⟨x - 1, sub_add_cancel _ _⟩
  rw [← Measure.count_injective_image hinj (T ⁻¹' s), image_preimage_eq _ hsurj]

private theorem T_iter (n : ℕ) (x : Ω) : T^[n] x = x + (n : Ω) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, T, Nat.cast_succ, add_assoc]

private def supportBlock : Finset Ω := {20, 21, 22, 23, 24, 25, 26, 27}
private def firstStarts : Finset Ω := {10, 11, 12, 13, 14, 15, 16}
private def secondStarts : Finset Ω := {0, 1, 2, 3, 4}

private noncomputable def f (x : Ω) : ℝ :=
  if x ∈ supportBlock then 9 else 0

private theorem f_nonneg (x : Ω) : 0 ≤ f x := by unfold f; split <;> norm_num

private theorem f_integrable : Integrable f μ := by
  let : IsProbabilityMeasure μ := μ_prob
  refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 9
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg x)]
  unfold f
  split <;> norm_num

private theorem window_one : ∀ x ∈ firstStarts,
    ∀ i ∈ Finset.Ico (10 : ℕ) 12, x + (i : Ω) ∈ supportBlock := by decide

private theorem window_two : ∀ x ∈ secondStarts,
    ∀ i ∈ Finset.Ico (20 : ℕ) 24, x + (i : Ω) ∈ supportBlock := by decide

private theorem block_lower (x : Ω) (e n : ℕ) (hn : 1 ≤ n)
    (hw : ∀ i ∈ Finset.Ico (5 * 2 ^ n : ℕ) (6 * 2 ^ n), x + (i : Ω) ∈ supportBlock) :
    ENNReal.ofReal 8 < maxFun e 3 T f x := by
  have hsum : (∑ i ∈ Finset.Ico (5 * 2 ^ n : ℕ) (6 * 2 ^ n), f (T^[i] x)) =
      (2 : ℝ) ^ n * 9 := by
    calc
      _ = ∑ _i ∈ Finset.Ico (5 * 2 ^ n : ℕ) (6 * 2 ^ n), (9 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [T_iter, f, if_pos (hw i hi)]
      _ = _ := by
        have hlen : 6 * 2 ^ n - 5 * 2 ^ n = 2 ^ n := by omega
        simp [Nat.card_Ico, hlen]
  have hbound : (2 : ℝ) ^ n * 9 ≤
      ∑ i ∈ Finset.Ico (5 * 2 ^ n : ℕ) (6 * 2 ^ n + e), f (T^[i] x) := by
    rw [← hsum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Ico_subset_Ico_right (Nat.le_add_right _ _)
    · exact fun i _ _ => f_nonneg (T^[i] x)
  have hstrict : (8 : ℝ) <
      |∑ i ∈ Finset.Ico (5 * 2 ^ n : ℕ) (6 * 2 ^ n + e), f (T^[i] x)| / 2 ^ n := by
    apply (lt_div_iff₀ (by positivity)).mpr
    apply lt_of_lt_of_le _ (hbound.trans (le_abs_self _))
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : 0 ≤ (8 : ℝ))).mpr hstrict).trans_le ?_
  let A (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (|∑ i ∈ Finset.Ico (5 * 2 ^ j) (6 * 2 ^ j + e), f (T^[i] x)| / 2 ^ j)
  change A n ≤ ⨆ j : ℕ, ⨆ _ : 1 ≤ j, A j
  exact (le_iSup (fun _ : 1 ≤ n => A n) hn).trans (le_iSup (fun j : ℕ => ⨆ _ : 1 ≤ j, A j) n)

private theorem event_lower (e : ℕ) :
    (32 : ℝ≥0∞)⁻¹ * 12 ≤ μ {x | ENNReal.ofReal 8 < maxFun e 3 T f x} := by
  have hs : (↑(firstStarts ∪ secondStarts) : Set Ω) ⊆
      {x | ENNReal.ofReal 8 < maxFun e 3 T f x} := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact block_lower x e 1 (by decide) (window_one x h)
    · exact block_lower x e 2 (by decide) (window_two x h)
  have hc : (firstStarts ∪ secondStarts).card = 12 := by decide
  simpa only [μ_fin, hc, Nat.cast_ofNat] using (measure_mono (μ := μ) hs)

private theorem tail_integral :
    (∫⁻ u in Ioi (1 : ℝ), μ {x | (8 : ℝ) * u / 2 < |f x|}) =
      ((32 : ℝ≥0∞)⁻¹ * 8) * ENNReal.ofReal (5 / 4) := by
  calc
    _ = ∫⁻ u in Ioi (1 : ℝ), (Iio (9 / 4 : ℝ)).indicator
        (fun _ => μ (supportBlock : Set Ω)) u := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      simp only [mem_Ioi] at hu
      change μ {x | (8 : ℝ) * u / 2 < |f x|} =
        (Iio (9 / 4 : ℝ)).indicator (fun _ => μ (supportBlock : Set Ω)) u
      by_cases h : u < 9 / 4
      · rw [indicator_of_mem (show u ∈ Iio (9 / 4 : ℝ) from h)]
        have he : {x : Ω | (8 : ℝ) * u / 2 < |f x|} = (supportBlock : Set Ω) := by
          ext x
          change ((8 : ℝ) * u / 2 < |f x|) ↔ x ∈ supportBlock
          by_cases hx : x ∈ supportBlock
          · rw [f, if_pos hx, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
            exact iff_of_true (by linarith) hx
          · rw [f, if_neg hx, abs_zero]
            exact iff_of_false (by linarith) hx
        exact congrArg μ he
      · rw [indicator_of_notMem (show u ∉ Iio (9 / 4 : ℝ) from h), ← measure_empty (μ := μ)]
        have he : {x : Ω | (8 : ℝ) * u / 2 < |f x|} = ∅ := by
          ext x
          change ((8 : ℝ) * u / 2 < |f x|) ↔ False
          by_cases hx : x ∈ supportBlock
          · rw [f, if_pos hx, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
            exact iff_false_intro (by linarith)
          · rw [f, if_neg hx, abs_zero]
            exact iff_false_intro (by linarith)
        exact congrArg μ he
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
        Iio_inter_Ioi, Real.volume_Ioo, μ_fin]
      have hc : supportBlock.card = 8 := by decide
      rw [hc, show (9 / 4 : ℝ) - 1 = 5 / 4 by norm_num]
      rfl

private theorem counter (e : ℕ) : ¬ MET e := by
  intro hm
  let : IsProbabilityMeasure μ := μ_prob
  have h := hm Ω μ T T_preserving 3 (by decide) f f_integrable 8 (by norm_num)
  rw [tail_integral] at h
  have hb := (event_lower e).trans h
  rw [mul_assoc] at hb
  have hb' : (12 : ℝ≥0∞) ≤ 8 * ENNReal.ofReal (5 / 4) :=
    (ENNReal.mul_le_mul_iff_left (by simp : (32 : ℝ≥0∞)⁻¹ ≠ 0)
      (by norm_num : (32 : ℝ≥0∞)⁻¹ ≠ ∞)).mp (by simpa only [mul_comm (32 : ℝ≥0∞)⁻¹] using hb)
  have hc : ENNReal.ofReal (12 : ℝ) ≤ ENNReal.ofReal (8 * (5 / 4) : ℝ) := by
    simpa [ENNReal.ofReal_mul] using hb'
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (8 * (5 / 4) : ℝ))).mp hc
  norm_num at this

end OMA.X_mo_308811

open OMA.X_mo_308811 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  rintro (h | h)
  · exact counter 1 h
  · exact counter 0 h
