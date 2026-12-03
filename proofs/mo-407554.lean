import OMAStatements.S_mo_407554

open MeasureTheory Set Finset
open scoped Matrix NNReal ENNReal
open OMA.S_mo_407554

private theorem block_inverse {n : ℕ} (p : Rest n)
    (hp : (corner p).det ≠ 0) (t : ℝ) :
    ∃ r : ℝ, r = 1 - ((-upper p) * (corner p)⁻¹ * (-lower p)) () () ∧
      ((1 - gaussianMatrix p t)⁻¹) (Sum.inl ()) (Sum.inl ()) = (r - t)⁻¹ := by
  classical
  let D : Matrix (Fin n) (Fin n) ℝ := corner p
  let : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hp)
  let r : ℝ := 1 - ((-upper p) * D⁻¹ * (-lower p)) () ()
  refine ⟨r, rfl, ?_⟩
  have hblock : 1 - gaussianMatrix p t =
      Matrix.fromBlocks (Matrix.of fun _ _ => 1 - t) (-upper p) (-lower p) D := by
    ext i j
    rcases i with u | i <;> rcases j with w | j
    · cases u; cases w; simp [gaussianMatrix]
    · simp [gaussianMatrix]
    · simp [gaussianMatrix]
    · simp [gaussianMatrix, D, corner, Matrix.one_apply]
  have hdet : (1 - gaussianMatrix p t).det = D.det * (r - t) := by
    rw [hblock, Matrix.det_fromBlocks₂₂, Matrix.det_eq_elem_of_subsingleton _ (),
      Matrix.invOf_eq_nonsing_inv]
    simp only [Matrix.sub_apply, Matrix.of_apply, r]
    ring
  have hupdate : (1 - gaussianMatrix p t).updateRow (Sum.inl ()) (Pi.single (Sum.inl ()) 1) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (-lower p) D := by
    rw [hblock]
    ext i j
    rcases i with u | i <;> rcases j with w | j
    · cases u; cases w; simp [Matrix.updateRow_self]
    · cases u; simp [Matrix.updateRow_self]
    · rw [Matrix.updateRow_ne (by simp)]; rfl
    · rw [Matrix.updateRow_ne (by simp)]; rfl
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, Matrix.adjugate_apply,
    hupdate, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, hdet]
  change ((D.det * (r - t))⁻¹) * D.det = (r - t)⁻¹
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hp, mul_one]

private theorem score_ge {n : ℕ} (W : Matrix (Idx n) (Idx n) ℝ) :
    ((((1 - W)⁻¹) (Sum.inl ()) (Sum.inl ())) ^ 2) / (n + 1 : ℝ) ≤
      normalizedTrace W := by
  classical
  let A := (1 - W)⁻¹
  have hTrace : (Aᵀ * A).trace = ∑ i, ∑ j, (A j i) ^ 2 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
  have h1 : (A (Sum.inl ()) (Sum.inl ())) ^ 2 ≤ ∑ j, (A j (Sum.inl ())) ^ 2 :=
    Finset.single_le_sum (f := fun j : Idx n => (A j (Sum.inl ())) ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ (Sum.inl ()))
  have h2 : (∑ j, (A j (Sum.inl ())) ^ 2) ≤ ∑ i, ∑ j, (A j i) ^ 2 :=
    Finset.single_le_sum (f := fun i : Idx n => ∑ j, (A j i) ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (mem_univ (Sum.inl ()))
  unfold normalizedTrace
  change (A (Sum.inl ()) (Sum.inl ())) ^ 2 / _ ≤ (Aᵀ * A).trace / _
  rw [hTrace]
  exact div_le_div_of_nonneg_right (h1.trans h2) (by positivity)

private theorem pole_integral (f : ℝ → ℝ) (r c ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (hlower : ∀ t ∈ Ioo r (r + ε), c * (t - r)⁻¹ ^ 2 ≤ f t) :
    (∫⁻ t : ℝ, ENNReal.ofReal (f t)) = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro R
  let d : ℝ := min ε (c / (2 * ((R : ℝ) + 1)))
  have hR : 0 ≤ (R : ℝ) := R.coe_nonneg
  have hd : 0 < d := lt_min hε (by positivity)
  have hde : d ≤ ε := min_le_left _ _
  have hdc : d * (2 * ((R : ℝ) + 1)) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ε _)
  have hbig : (R : ℝ) ≤ c / (2 * d) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  let s := Ioo (r + d / 2) (r + d)
  have hs : MeasurableSet s := measurableSet_Ioo
  have hl (t : ℝ) : s.indicator (fun _ => ENNReal.ofReal (c * d⁻¹ ^ 2)) t ≤
      ENNReal.ofReal (f t) := by
    by_cases ht : t ∈ s
    · rw [indicator_of_mem ht]
      apply ENNReal.ofReal_le_ofReal
      have hpos : 0 < t - r := by have := ht.1; linarith
      have htd : t - r ≤ d := by have := ht.2; linarith
      have ht' : t ∈ Ioo r (r + ε) := ⟨by linarith, by have := ht.2; linarith⟩
      refine le_trans ?_ (hlower t ht')
      have hi : d⁻¹ ≤ (t - r)⁻¹ := inv_anti₀ hpos htd
      gcongr
    · simp [indicator_of_notMem ht]
  have hmeasure : volume s = ENNReal.ofReal (d / 2) := by
    dsimp [s]
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc
    (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := by simp
    _ ≤ ENNReal.ofReal (c / (2 * d)) := ENNReal.ofReal_le_ofReal hbig
    _ = ENNReal.ofReal (c * d⁻¹ ^ 2) * volume s := by
      rw [hmeasure, ← ENNReal.ofReal_mul (show 0 ≤ c * d⁻¹ ^ 2 by positivity)]
      congr 1
      field_simp
    _ = ∫⁻ t : ℝ, s.indicator (fun _ => ENNReal.ofReal (c * d⁻¹ ^ 2)) t :=
      (lintegral_indicator_const hs _).symm
    _ ≤ _ := lintegral_mono hl

theorem OMA.solution : type_of% @OMA.S_mo_407554.main := by
  intro n v hv
  let U : Set (Rest n) := {p | (corner p).det ≠ 0}
  have hdet : Continuous (fun p : Rest n => (corner p).det) :=
    by unfold corner; fun_prop
  have hU : IsOpen U := isOpen_ne_fun hdet continuous_const
  have hnU : U.Nonempty := ⟨(0, 0, 0), by simp [U, corner]⟩
  let : Measure.IsOpenPosMeasure (volume : Measure ℝ) := ⟨by
    intro S hS hnS
    obtain ⟨x, hx⟩ := hnS
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp hS x hx
    have hI : Ioo (x - e) (x + e) ⊆ S := by simpa [Real.ball_eq_Ioo] using hsub
    have hvol : 0 < volume (Ioo (x - e) (x + e)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact ne_of_gt (hvol.trans_le (measure_mono hI))⟩
  let : Measure.IsOpenPosMeasure (volume : Measure (Unit → ℝ)) := Measure.pi.isOpenPosMeasure _
  let : Measure.IsOpenPosMeasure (volume : Measure (Fin n → ℝ)) := Measure.pi.isOpenPosMeasure _
  let : Measure.IsOpenPosMeasure (volume : Measure (Unit → Fin n → ℝ)) :=
    Measure.pi.isOpenPosMeasure _
  let : Measure.IsOpenPosMeasure (volume : Measure (Fin n → Unit → ℝ)) :=
    Measure.pi.isOpenPosMeasure _
  let : Measure.IsOpenPosMeasure (volume : Measure (Fin n → Fin n → ℝ)) :=
    Measure.pi.isOpenPosMeasure _
  let : Measure.IsOpenPosMeasure (volume : Measure (Rest n)) :=
    Measure.prod.instIsOpenPosMeasure
  have hposU : 0 < volume U := hU.measure_pos volume hnU
  have hinner (p : Rest n) (hp : p ∈ U) :
      (∫⁻ t : ℝ, ENNReal.ofReal (normalizedTrace (gaussianMatrix p t) *
        density v (gaussianMatrix p t))) = ⊤ := by
    let r := 1 - ((-upper p) * (corner p)⁻¹ * (-lower p)) () ()
    let g (t : ℝ) := density v (gaussianMatrix p t)
    have hcoord (i j : Idx n) : Continuous (fun t : ℝ => gaussianMatrix p t i j) := by
      cases i <;> cases j <;> first | exact continuous_id | exact continuous_const
    have hg : Continuous g := by
      unfold g density
      refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
      unfold ProbabilityTheory.gaussianPDFReal
      fun_prop
    have hgr : 0 < g r := by
      unfold g density
      exact prod_pos fun i _ => prod_pos fun j _ =>
        ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv
    let k := g r / 2
    have hk : 0 < k := by dsimp [k]; positivity
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg) r
      (show r ∈ {t | k < g t} by dsimp [k]; linarith)
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    refine pole_integral _ r (k / (n + 1 : ℝ)) ε (div_pos hk hn) hε ?_
    intro t ht
    have htball : t ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    have hgt : k ≤ g t := le_of_lt (hball htball)
    obtain ⟨r', hr', hinv⟩ := block_inverse p hp t
    have hscore := score_ge (gaussianMatrix p t)
    rw [hinv, show r' = r from hr'] at hscore
    rw [show r - t = -(t - r) by ring, inv_neg, neg_sq] at hscore
    calc
      k / (n + 1 : ℝ) * (t - r)⁻¹ ^ 2 =
          ((t - r)⁻¹ ^ 2 / (n + 1 : ℝ)) * k := by ring
      _ ≤ normalizedTrace (gaussianMatrix p t) * g t :=
        mul_le_mul hscore hgt hk.le (le_trans (by positivity) hscore)
  apply top_unique
  calc
    ⊤ = ⊤ * volume U := (ENNReal.top_mul (ne_of_gt hposU)).symm
    _ = ∫⁻ p : Rest n, U.indicator (fun _ => (⊤ : ℝ≥0∞)) p :=
      (lintegral_indicator_const hU.measurableSet _).symm
    _ ≤ _ := lintegral_mono fun p => by
      by_cases hp : p ∈ U
      · rw [indicator_of_mem hp, hinner p hp]
      · simp [indicator_of_notMem hp]
