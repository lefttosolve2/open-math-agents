import OMAStatements.S_arxiv_2501_05437
import Mathlib

open Filter Topology Set

lemma OMA.mono_aux_2501_05437 (g g' : ℝ → ℝ) (T : ℝ)
    (hg : ∀ t, T ≤ t → HasDerivAt g (g' t) t) (hg' : ∀ t, T ≤ t → 0 ≤ g' t) :
    MonotoneOn g (Ici T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici T)
  · intro t ht
    exact (hg t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hg t ht.le).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hg t ht.le).deriv]
    exact hg' t ht.le

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hf hlim
  have hν1 : 0 < ν - 1 := sub_pos.2 hν
  have hν1' : ν - 1 ≠ 0 := hν1.ne'
  have hν2 : 1 - ν ≠ 0 := (sub_neg.2 hν).ne
  -- Step 1: existence of the limit
  obtain ⟨M, hMpos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in atTop, |t ^ ν * f' t| < M :=
    ⟨|a| + 1, by positivity, hlim.abs.eventually_lt_const (lt_add_one _)⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hf.and hM).and (eventually_ge_atTop (1 : ℝ)))
  have hpos : ∀ t, T ≤ t → 0 < t := fun t ht => lt_of_lt_of_le one_pos (hT t ht).2
  have hbd : ∀ t, T ≤ t → |f' t| ≤ M * t ^ (-ν) := by
    intro t ht
    have h0 := hpos t ht
    have h1 := (hT t ht).1.2
    have h2 : 0 < t ^ ν := Real.rpow_pos_of_pos h0 ν
    rw [abs_mul, abs_of_pos h2] at h1
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]
    exact h1.le
  have hφ : ∀ t, 0 < t →
      HasDerivAt (fun x : ℝ => M * x ^ (1 - ν) / (ν - 1)) (-(M * t ^ (-ν))) t := by
    intro t ht
    have h := ((Real.hasDerivAt_rpow_const (x := t) (p := 1 - ν) (Or.inl ht.ne')).const_mul
      M).div_const (ν - 1)
    have e : M * ((1 - ν) * t ^ (1 - ν - 1)) / (ν - 1) = -(M * t ^ (-ν)) := by
      rw [show (1 : ℝ) - ν - 1 = -ν by ring]
      generalize t ^ (-ν) = y
      rw [div_eq_iff hν1']
      ring
    rw [e] at h
    exact h
  have hφpos : ∀ t, 0 < t → 0 ≤ M * t ^ (1 - ν) / (ν - 1) := by
    intro t ht
    have h1 : 0 < t ^ (1 - ν) := Real.rpow_pos_of_pos ht (1 - ν)
    positivity
  have hmono1 : MonotoneOn (fun x => f x - M * x ^ (1 - ν) / (ν - 1)) (Ici T) := by
    refine OMA.mono_aux_2501_05437 _ (fun t => f' t - -(M * t ^ (-ν))) T
      (fun t ht => ?_) (fun t ht => ?_)
    · exact (hT t ht).1.1.sub (hφ t (hpos t ht))
    · show 0 ≤ f' t - -(M * t ^ (-ν))
      have h1 := hbd t ht
      have h2 := neg_abs_le (f' t)
      linarith
  have hmono2 : MonotoneOn (fun x => -(f x + M * x ^ (1 - ν) / (ν - 1))) (Ici T) := by
    refine OMA.mono_aux_2501_05437 _ (fun t => -(f' t + -(M * t ^ (-ν)))) T
      (fun t ht => ?_) (fun t ht => ?_)
    · exact ((hT t ht).1.1.add (hφ t (hpos t ht))).neg
    · show 0 ≤ -(f' t + -(M * t ^ (-ν)))
      have h1 := hbd t ht
      have h2 := le_abs_self (f' t)
      linarith
  have hbound : ∀ t, T ≤ t →
      f t - M * t ^ (1 - ν) / (ν - 1) ≤ f T + M * T ^ (1 - ν) / (ν - 1) := by
    intro t ht
    have h1 : -(f T + M * T ^ (1 - ν) / (ν - 1)) ≤ -(f t + M * t ^ (1 - ν) / (ν - 1)) :=
      hmono2 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h2 := hφpos t (hpos t ht)
    linarith
  obtain ⟨L, hg1L⟩ :
      ∃ L, Tendsto (fun x => f x - M * x ^ (1 - ν) / (ν - 1)) atTop (𝓝 L) := by
    have hmonoh : Monotone (fun s => f (max s T) - M * (max s T) ^ (1 - ν) / (ν - 1)) := by
      intro s s' hss
      exact hmono1 (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _))
        (max_le_max hss le_rfl)
    have hbddh :
        BddAbove (range (fun s => f (max s T) - M * (max s T) ^ (1 - ν) / (ν - 1))) := by
      refine ⟨f T + M * T ^ (1 - ν) / (ν - 1), ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hbound (max s T) (le_max_right _ _)
    refine ⟨_, (tendsto_atTop_ciSup hmonoh hbddh).congr' ?_⟩
    filter_upwards [eventually_ge_atTop T] with s hs
    rw [max_eq_left hs]
  have hg0 : Tendsto (fun t : ℝ => t ^ (1 - ν)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (y := ν - 1) hν1
    rw [neg_sub] at h
    exact h
  have hφ0 : Tendsto (fun t : ℝ => M * t ^ (1 - ν) / (ν - 1)) atTop (𝓝 0) := by
    have h := (hg0.const_mul M).div_const (ν - 1)
    rw [mul_zero, zero_div] at h
    exact h
  have hfL : Tendsto f atTop (𝓝 L) := by
    have h := hg1L.add hφ0
    rw [add_zero] at h
    refine h.congr fun x => ?_
    exact sub_add_cancel _ _
  -- Step 2: the rate, by L'Hopital at infinity
  refine ⟨L, hfL, ?_⟩
  have hF0 : Tendsto (fun t => f t - L) atTop (𝓝 0) := by
    have h := hfL.sub_const L
    rw [sub_self] at h
    exact h
  have hgd : ∀ᶠ t in atTop,
      HasDerivAt (fun t : ℝ => t ^ (1 - ν)) ((1 - ν) * t ^ (-ν)) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := Real.hasDerivAt_rpow_const (x := t) (p := 1 - ν) (Or.inl ht.ne')
    rw [show (1 : ℝ) - ν - 1 = -ν by ring] at h
    exact h
  have hg'ne : ∀ᶠ t in atTop, (1 - ν) * t ^ (-ν) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_ne_zero hν2 (Real.rpow_pos_of_pos ht _).ne'
  have hdiv : Tendsto (fun t => f' t / ((1 - ν) * t ^ (-ν))) atTop (𝓝 (a / (1 - ν))) := by
    refine (hlim.div_const (1 - ν)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h2 : t ^ ν ≠ 0 := (Real.rpow_pos_of_pos ht ν).ne'
    rw [Real.rpow_neg ht.le]
    generalize t ^ ν = y at h2
    field_simp
  have key := HasDerivAt.lhopital_zero_atTop (f := fun t => f t - L) (f' := f')
    (g := fun t : ℝ => t ^ (1 - ν)) (g' := fun t : ℝ => (1 - ν) * t ^ (-ν))
    (hf.mono fun t ht => ht.sub_const L) hgd hg'ne hF0 hg0 hdiv
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [show (1 : ℝ) - ν = -(ν - 1) by ring, Real.rpow_neg ht.le, div_inv_eq_mul, mul_comm]
