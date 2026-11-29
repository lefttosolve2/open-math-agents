import OMAStatements.S_mo_335229

open MeasureTheory Metric

namespace OMA.Aux335229

lemma key (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ m) (hm : m < 1) :
    -Real.log (1 - (a + b)) ≤ -Real.log (1 - a) + b / (1 - m) := by
  have hy : 0 < 1 - (a + b) := by linarith
  have hx : 0 < 1 - a := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h1
  have h2 : (1 - a) / (1 - (a + b)) - 1 = b / (1 - (a + b)) := by
    field_simp; ring
  have h3 : b / (1 - (a + b)) ≤ b / (1 - m) :=
    div_le_div_of_nonneg_left hb (by linarith) (by linarith)
  linarith

noncomputable def W {n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ENNReal.ofReal (1 / (1 - (Q (closedBall 0 (⌈‖x‖⌉₊ : ℝ))).toReal))

lemma step {n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    (hQ : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Q K < 1) (j : ℕ)
    (K1 K2 : Set (EuclideanSpace ℝ (Fin n))) (h1 : MeasurableSet K1) (h2 : MeasurableSet K2)
    (hd : Disjoint K1 K2) (hj : ∀ x ∈ K2, ⌈‖x‖⌉₊ = j)
    (hsub : K1 ∪ K2 ⊆ closedBall 0 (j : ℝ))
    (ih : ENNReal.ofReal (-Real.log (1 - (Q K1).toReal)) ≤ ∫⁻ x in K1, W Q x ∂Q) :
    ENNReal.ofReal (-Real.log (1 - (Q (K1 ∪ K2)).toReal)) ≤ ∫⁻ x in K1 ∪ K2, W Q x ∂Q := by
  have hfin : ∀ S : Set (EuclideanSpace ℝ (Fin n)), Q S ≠ ⊤ := fun S => measure_ne_top Q S
  set m := (Q (closedBall 0 (j : ℝ))).toReal with hmdef
  have hm : m < 1 := by
    have := hQ _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (j : ℝ))
    rw [hmdef]
    have h := ENNReal.toReal_strict_mono (by simp) this
    simpa using h
  set a := (Q K1).toReal with hadef
  set b := (Q K2).toReal with hbdef
  have hun : (Q (K1 ∪ K2)).toReal = a + b := by
    rw [measure_union hd h2, ENNReal.toReal_add (hfin _) (hfin _)]
  have hab : a + b ≤ m := by
    rw [← hun]
    exact ENNReal.toReal_mono (hfin _) (measure_mono hsub)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hk := key a b m ha hb hab hm
  have hlog : 0 ≤ -Real.log (1 - a) := by
    have h0 : 1 - a ≤ 1 := by linarith
    have h0' : 0 < 1 - a := by linarith
    have := Real.log_nonpos h0'.le h0
    linarith
  have hW : ∫⁻ x in K2, W Q x ∂Q = ENNReal.ofReal (1 / (1 - m)) * Q K2 := by
    have : ∀ x ∈ K2, W Q x = ENNReal.ofReal (1 / (1 - m)) := by
      intro x hx
      simp only [W, hj x hx, hmdef]
    rw [setLIntegral_congr_fun h2 this, setLIntegral_const]
  rw [hun, lintegral_union h2 hd, hW]
  calc ENNReal.ofReal (-Real.log (1 - (a + b)))
      ≤ ENNReal.ofReal (-Real.log (1 - a) + b / (1 - m)) := ENNReal.ofReal_le_ofReal hk
    _ = ENNReal.ofReal (-Real.log (1 - a)) + ENNReal.ofReal (b / (1 - m)) :=
        ENNReal.ofReal_add hlog (div_nonneg hb (by linarith))
    _ ≤ (∫⁻ x in K1, W Q x ∂Q) + ENNReal.ofReal (1 / (1 - m)) * Q K2 := by
        gcongr
        have : b / (1 - m) = b * (1 / (1 - m)) := by ring
        rw [this, ENNReal.ofReal_mul hb, mul_comm, hbdef, ENNReal.ofReal_toReal (hfin _)]

lemma induct {n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    (hQ : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → Q K < 1) :
    ∀ N : ℕ, ∀ K : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet K → K ⊆ closedBall 0 (N : ℝ) →
      ENNReal.ofReal (-Real.log (1 - (Q K).toReal)) ≤ ∫⁻ x in K, W Q x ∂Q := by
  intro N
  induction N with
  | zero =>
    intro K hK hsub
    have := step Q hQ 0 ∅ K MeasurableSet.empty hK (by simp) ?_ (by simpa using hsub) ?_
    · simpa using this
    · intro x hx
      have := hsub hx
      simp only [mem_closedBall, dist_zero_right, Nat.cast_zero] at this
      exact Nat.ceil_eq_zero.mpr this
    · simp
  | succ N ih =>
    intro K hK hsub
    have hB : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin n)) (N : ℝ)) :=
      measurableSet_closedBall
    have hsplit : K = (K ∩ closedBall 0 (N : ℝ)) ∪ (K \ closedBall 0 (N : ℝ)) := by
      ext x; by_cases h : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (N : ℝ) <;> simp [h]
    have := step Q hQ (N + 1) (K ∩ closedBall 0 (N : ℝ)) (K \ closedBall 0 (N : ℝ))
      (hK.inter hB) (hK.diff hB)
      (by rw [Set.disjoint_left]; intro x hx hx'; exact hx'.2 hx.2) ?_ ?_ (ih _ (hK.inter hB) Set.inter_subset_right)
    · rw [← hsplit] at this
      exact this
    · intro x hx
      have h1 := hsub hx.1
      have h2 := hx.2
      simp only [mem_closedBall, dist_zero_right, not_le, Nat.cast_add, Nat.cast_one] at h1 h2
      rw [Nat.ceil_eq_iff (by omega)]
      simp only [Nat.add_sub_cancel]
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
    · rw [← hsplit]; exact hsub

end OMA.Aux335229

open OMA.Aux335229 in
theorem OMA.solution : type_of% @OMA.S_mo_335229.main := by
  intro n Q hQp hQ
  haveI := hQp
  refine ⟨Q.withDensity (W Q), ?_, ?_⟩
  · -- finite on compacts
    have hmeas : Measurable (W Q) := by
      unfold W
      have hg : Measurable (fun k : ℕ =>
          ENNReal.ofReal (1 / (1 - (Q (closedBall 0 (k : ℝ))).toReal))) := measurable_from_nat
      exact hg.comp (Nat.measurable_ceil.comp measurable_norm)
    haveI : IsFiniteMeasureOnCompacts (Q.withDensity (W Q)) := by
      refine ⟨fun K hK => ?_⟩
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      set N := ⌈R⌉₊
      have hKN : K ⊆ closedBall 0 (N : ℝ) :=
        hR.trans (closedBall_subset_closedBall (Nat.le_ceil R))
      set S : ENNReal := ∑ j ∈ Finset.range (N + 1),
        ENNReal.ofReal (1 / (1 - (Q (closedBall 0 (j : ℝ))).toReal)) with hS
      have hSfin : S ≠ ⊤ := by
        rw [hS]
        exact ENNReal.sum_ne_top.mpr (fun j _ => ENNReal.ofReal_ne_top)
      have hbound : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (N : ℝ), W Q x ≤ S := by
        intro x hx
        simp only [mem_closedBall, dist_zero_right] at hx
        have hc : ⌈‖x‖⌉₊ ≤ N := Nat.ceil_mono hx |>.trans (by simp [N])
        have : ⌈‖x‖⌉₊ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        exact Finset.single_le_sum (f := fun j : ℕ =>
          ENNReal.ofReal (1 / (1 - (Q (closedBall 0 (j : ℝ))).toReal))) (fun _ _ => bot_le) this
      calc Q.withDensity (W Q) K ≤ Q.withDensity (W Q) (closedBall 0 (N : ℝ)) :=
            measure_mono hKN
        _ = ∫⁻ x in closedBall 0 (N : ℝ), W Q x ∂Q :=
            withDensity_apply _ measurableSet_closedBall
        _ ≤ ∫⁻ x in closedBall 0 (N : ℝ), S ∂Q := setLIntegral_mono measurable_const hbound
        _ = S * Q (closedBall 0 (N : ℝ)) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top hSfin.lt_top (measure_lt_top _ _)
    infer_instance
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    have hKN : K ⊆ closedBall 0 (⌈R⌉₊ : ℝ) :=
      hR.trans (closedBall_subset_closedBall (Nat.le_ceil R))
    have h := induct Q hQ ⌈R⌉₊ K hK.measurableSet hKN
    rwa [← withDensity_apply _ hK.measurableSet] at h
