import OMAStatements.S_mo_232742

-- Problem: Upper tail concentration of sample covariance matrices
-- Upstream: formal-conjectures statements/mo-232742.lean:0 (declaration OMA.S_mo_232742.main)

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace OMA.Mo232742

open OMA.S_mo_232742

private instance : IsProbabilityMeasure normal := by
  unfold normal
  infer_instance

private instance (n : ℕ) : IsProbabilityMeasure (vectorNormal n) := by
  unfold vectorNormal
  infer_instance

private lemma tail_pos (t : ℝ) : 0 < normal.real (Ioi t) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have h := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) hz
  simp at h

private noncomputable def above (x : ℝ) : ℝ :=
  (Ioi (1 : ℝ)).indicator (fun _ => (1 : ℝ)) x

private lemma above_bounds (x : ℝ) : above x ≤ 1 ∧ above x ≤ x ^ 2 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · have h : 1 < x := hx
    simp [above, hx, show 1 ≤ x ^ 2 by nlinarith]
  · simp [above, hx, sq_nonneg]

private def rowEvent (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | c * n ≤ ∑ i, x i ^ 2}

private lemma rowEvent_measurable (n : ℕ) (c : ℝ) : MeasurableSet (rowEvent n c) := by
  unfold rowEvent
  exact measurableSet_le measurable_const (by fun_prop)

-- The count of coordinates above one has mean twice the target cutoff
-- and is bounded by both the dimension and the squared norm.
private lemma rowEvent_lower (n : ℕ) (hn : 0 < n) :
    let c := normal.real (Ioi 1) / 2
    c ≤ (vectorNormal n).real (rowEvent n c) := by
  classical
  let c := normal.real (Ioi 1) / 2
  let d : ℝ := n
  let E := rowEvent n c
  let Z : (Fin n → ℝ) → ℝ := E.indicator (fun _ => 1)
  change c ≤ (vectorNormal n).real E
  have hc : 0 < c := half_pos (tail_pos 1)
  have hd : 0 < d := Nat.cast_pos.mpr hn
  have hZ : Integrable Z (vectorNormal n) :=
    (integrable_const _).indicator (rowEvent_measurable n c)
  have habove : Integrable above normal :=
    (integrable_const _).indicator measurableSet_Ioi
  have hi (i : Fin n) : Integrable (fun x : Fin n → ℝ => above (x i)) (vectorNormal n) :=
    (measurePreserving_eval (fun _ : Fin n => normal) i).integrable_comp_of_integrable habove
  have he (i : Fin n) :
      (∫ x : Fin n → ℝ, above (x i) ∂vectorNormal n) = normal.real (Ioi 1) := by
    rw [vectorNormal, integral_comp_eval (μ := fun _ : Fin n => normal) habove.aestronglyMeasurable]
    exact integral_indicator_one measurableSet_Ioi
  have hle (x : Fin n → ℝ) : (∑ i, above (x i)) ≤ c * d + d * Z x := by
    by_cases hx : x ∈ E
    · have hs : (∑ i, above (x i)) ≤ d := calc
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (above_bounds (x i)).1
        _ = d := by simp [d]
      simpa [Z, hx] using hs.trans (le_add_of_nonneg_left (mul_nonneg hc.le hd.le))
    · have hs : (∑ i, above (x i)) ≤ ∑ i, x i ^ 2 :=
        Finset.sum_le_sum fun i _ => (above_bounds (x i)).2
      have hxd : ¬ c * d ≤ ∑ i, x i ^ 2 := hx
      simpa [Z, hx] using hs.trans (le_of_not_ge hxd)
  have h := integral_mono
    (integrable_finsetSum _ fun i _ => hi i)
    ((integrable_const (c * d)).add (hZ.const_mul d)) hle
  change (∫ x, ∑ i, above (x i) ∂vectorNormal n) ≤
    ∫ x, c * d + d * Z x ∂vectorNormal n at h
  rw [integral_finsetSum _ (fun i _ => hi i),
    integral_add (integrable_const _) (hZ.const_mul _),
    integral_const, integral_const_mul,
    show (∫ x, Z x ∂vectorNormal n) = (vectorNormal n).real E from
      integral_indicator_one (rowEvent_measurable n c)] at h
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    probReal_univ, one_smul] at h
  by_contra! hsmall
  have hp : normal.real (Ioi 1) = 2 * c := by dsimp [c]; ring
  rw [hp] at h
  change d * (2 * c) ≤ c * d + d * (vectorNormal n).real E at h
  nlinarith [mul_pos hd (sub_pos.mpr hsmall)]

-- Test the upper quadratic form bound in the direction of a sampled row.
private lemma row_bound {n m : ℕ} {δ : ℝ} {s : Sample n m}
    (hs : s ∈ upperEvent n m δ) (k : Fin m) (hq : 0 < ∑ i, s.1 k i ^ 2) :
    s.2 k ^ 2 * (∑ i, s.1 k i ^ 2) ≤ (m : ℝ) * (1 + δ) := by
  let Q := ∑ i, s.1 k i ^ 2
  let f : Fin m → ℝ := fun j => s.2 j ^ 2 * (∑ i, s.1 j i * s.1 k i) ^ 2
  have hk : f k ≤ ∑ j, f j :=
    Finset.single_le_sum (f := f)
      (fun j _ => mul_nonneg (sq_nonneg (s.2 j)) (sq_nonneg (∑ i, s.1 j i * s.1 k i)))
      (Finset.mem_univ k)
  have hfk : f k = (s.2 k ^ 2 * Q) * Q := by
    dsimp [f, Q]
    simp only [pow_two]
    ring
  change 0 < Q at hq
  have hsum : (∑ j, f j) ≤ (m : ℝ) * (1 + δ) * Q := hs (s.1 k)
  rw [hfk] at hk
  exact le_of_mul_le_mul_right (hk.trans hsum) hq

end OMA.Mo232742

open OMA.Mo232742 OMA.S_mo_232742

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232742.main) := by
  intro h
  obtain ⟨C, hC, hprob⟩ := h (1 / 2) (by norm_num)
  obtain ⟨A, hA⟩ := exists_nat_gt C
  have hApos : 0 < A := Nat.cast_pos.mp (hC.trans hA)
  let c := normal.real (Ioi 1) / 2
  have hc : 0 < c := half_pos (tail_pos 1)
  obtain ⟨T, hT⟩ := exists_gt (max (1 : ℝ) (((A : ℝ) * (1 + 1 / 2)) / c))
  have hT1 : 1 < T := (le_max_left _ _).trans_lt hT
  have hTpos : 0 < T := by linarith
  have hTc : (A : ℝ) * (1 + 1 / 2) < T * c :=
    (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hT)
  let p := normal.real (Ioi T)
  have hp : 0 < p := tail_pos T
  have hcp : 0 < c * p := mul_pos hc hp
  obtain ⟨N, hN⟩ := hprob (c * p / 2) (half_pos hcp)
  let n := N + 1
  have hn : 0 < n := Nat.succ_pos _
  have hNn : N ≤ n := Nat.le_succ _
  let m := A * n
  have hm : 0 < m := Nat.mul_pos hApos hn
  have hmcast : (m : ℝ) = (A : ℝ) * (n : ℝ) := Nat.cast_mul _ _
  have hnm : C * (n : ℝ) ≤ (m : ℝ) := by
    rw [hmcast]
    exact mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg n)
  let k : Fin m := ⟨0, hm⟩
  let weights := Measure.pi (fun _ : Fin m => normal)
  have hweights (j : Fin m) : weights.map (Function.eval j) = normal :=
    (measurePreserving_eval (fun _ : Fin m => normal) j).map_eq
  let μ := samples n m weights
  have : IsProbabilityMeasure μ := by
    dsimp [μ, samples, weights]
    infer_instance
  have hlower : 1 - c * p / 2 ≤ μ.real (upperEvent n m (1 / 2)) :=
    hN n m hn hNn hm hnm weights
      (show IsProbabilityMeasure (Measure.pi (fun _ : Fin m => normal)) by infer_instance) hweights
  let E : Set (Fin m → Fin n → ℝ) := (Function.eval k) ⁻¹' rowEvent n c
  let F : Set (Fin m → ℝ) := (Function.eval k) ⁻¹' Ioi T
  have hE : MeasurableSet E := (rowEvent_measurable _ _).preimage (measurable_pi_apply k)
  have hF : MeasurableSet F := measurableSet_Ioi.preimage (measurable_pi_apply k)
  have hmass : c * p ≤ μ.real (E ×ˢ F) := by
    change c * p ≤ ((Measure.pi fun _ : Fin m => vectorNormal n).prod weights).real (E ×ˢ F)
    rw [measureReal_prod_prod]
    have hrow := (measurePreserving_eval (fun _ : Fin m => vectorNormal n) k).measureReal_preimage
      (rowEvent_measurable n c).nullMeasurableSet
    have hweight := (measurePreserving_eval (fun _ : Fin m => normal) k).measureReal_preimage
      (measurableSet_Ioi (a := T)).nullMeasurableSet
    change c * p ≤ (Measure.pi fun _ : Fin m => vectorNormal n).real E * weights.real F
    rw [hrow, hweight]
    exact mul_le_mul_of_nonneg_right (rowEvent_lower n hn) hp.le
  have hsub : upperEvent n m (1 / 2) ⊆ (E ×ˢ F)ᶜ := by
    intro s hs hbad
    change s.1 ∈ E ∧ s.2 ∈ F at hbad
    let Q := ∑ i, s.1 k i ^ 2
    have hQ : c * (n : ℝ) ≤ Q := hbad.1
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hQpos : 0 < Q := (mul_pos hc hnpos).trans_le hQ
    have hb : T < s.2 k := hbad.2
    have hbsq : T < s.2 k ^ 2 := by
      have h1 : 1 < s.2 k := hT1.trans hb
      nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < s.2 k by linarith)]
    have hlarge : (m : ℝ) * (1 + 1 / 2) < s.2 k ^ 2 * Q := calc
      (m : ℝ) * (1 + 1 / 2) = ((A : ℝ) * (1 + 1 / 2)) * (n : ℝ) := by rw [hmcast]; ring
      _ < (T * c) * (n : ℝ) := mul_lt_mul_of_pos_right hTc hnpos
      _ = T * (c * (n : ℝ)) := mul_assoc _ _ _
      _ ≤ T * Q := mul_le_mul_of_nonneg_left hQ hTpos.le
      _ < s.2 k ^ 2 * Q := mul_lt_mul_of_pos_right hbsq hQpos
    exact hlarge.not_ge (row_bound hs k hQpos)
  have hupper := measureReal_mono (μ := μ) hsub
  rw [measureReal_compl (hE.prod hF), probReal_univ] at hupper
  linarith
