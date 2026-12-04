import OMAStatements.S_mo_485909
open OMA.S_mo_485909
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter
namespace OMA.Mo485909

abbrev Index (j : ℕ) := Fin (2 ^ j)

def unitAt {j : ℕ} (a b : Index j) : Block j := Matrix.single a b 1

lemma unit_mul {j : ℕ} (a b : Index j) (M : Block j) (r s : Index j) :
    (unitAt a b * M) r s = if a = r then M b s else 0 := by
  classical
  by_cases h : a = r
  · subst r
    simp [unitAt, Matrix.mul_apply, Matrix.single_apply]
  · simp [unitAt, Matrix.mul_apply, h]

lemma unit_star {j : ℕ} (a b : Index j) : star (unitAt a b) = unitAt b a := by
  change (Matrix.single a b (1 : ℂ)).conjTranspose = _
  rw [Matrix.conjTranspose_single, star_one]
  rfl

lemma unit_comp {j : ℕ} (a b c : Index j) :
    unitAt a b * unitAt b c = unitAt a c := by
  ext r s
  rw [unit_mul]
  by_cases h : a = r <;> simp [unitAt, Matrix.single_apply, h]

lemma unit_trace {j : ℕ} (a : Index j) : Matrix.trace (unitAt a a) = 1 := by
  classical
  simp [Matrix.trace, unitAt]

noncomputable def place (j : ℕ) (M : Block j) : Algebra :=
  ⟨fun i => if h : j = i then h ▸ M else 0, memℓp_infty (by
    refine ⟨‖M‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases h : j = i
    · subst i
      simp
    · simp [h])⟩

@[simp] lemma place_same (j : ℕ) (M : Block j) : place j M j = M := by
  simp [place]

@[simp] lemma place_other {i j : ℕ} (M : Block j) (h : j ≠ i) : place j M i = 0 := by
  simp [place, h]

lemma eval_mul (x y : Algebra) (j : ℕ) : (x * y) j = x j * y j := rfl

lemma entry_norm {j : ℕ} (M : Block j) (a b : Index j) : ‖M a b‖ ≤ ‖M‖ := by
  let v : EuclideanSpace ℂ (Index j) := PiLp.single 2 b 1
  let w : EuclideanSpace ℂ (Index j) := (EuclideanSpace.equiv (Index j) ℂ).symm (M.mulVec v.ofLp)
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hw : w.ofLp a = M a b := by
    change M.mulVec v.ofLp a = _
    simp [v, Matrix.mulVec_single, Matrix.col]
  calc
    ‖M a b‖ = ‖w.ofLp a‖ := by rw [hw]
    _ ≤ ‖w‖ := PiLp.norm_apply_le w a
    _ ≤ ‖M‖ := by simpa [hv, w] using Matrix.l2_opNorm_mulVec M v

noncomputable def term (p : ℕ × ℕ) : Algebra :=
  if h : p.2 < 2 ^ p.1 then place p.1 (unitAt 0 ⟨p.2, h⟩) else 0

noncomputable def seq (n : ℕ) : Algebra := term n.unpair

lemma seq_pair (j : ℕ) (k : Index j) :
    seq (Nat.pair j k.val) = place j (unitAt 0 k) := by
  rw [seq, Nat.unpair_pair]
  exact dif_pos k.isLt

lemma zero_energy : energy (0 : Algebra) = 0 := by
  simp [energy, trace]

lemma place_energy (j : ℕ) (k : Index j) :
    energy (place j (unitAt 0 k)) = (2 ^ j : ℝ≥0∞)⁻¹ := by
  unfold energy trace
  rw [tsum_eq_single j]
  · simp [eval_mul, unit_star, unit_comp, unit_trace]
  · intro i hi
    simp [eval_mul, place_other _ (Ne.symm hi)]

lemma weight_real (j : ℕ) :
    (2 ^ j : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ j) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_num [ENNReal.inv_pow]

lemma geom_zero : Tendsto (fun j : ℕ => (2⁻¹ : ℝ) ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma seq_finite (n : ℕ) : energy (seq n) < ⊤ := by
  by_cases h : n.unpair.2 < 2 ^ n.unpair.1
  · rw [show seq n = place n.unpair.1 (unitAt 0 ⟨n.unpair.2, h⟩) by simp [seq, term, h],
      place_energy, weight_real]
    exact ENNReal.ofReal_lt_top
  · simp [seq, term, h, zero_energy]

lemma seq_eventually (J : ℕ) :
    ∀ᶠ n in atTop, seq n = 0 ∨ ∃ (j : ℕ) (k : Index j),
      J ≤ j ∧ seq n = place j (unitAt 0 k) := by
  filter_upwards [eventually_ge_atTop ((max J (2 ^ J) + 1) ^ 2)] with n hn
  by_cases hk : n.unpair.2 < 2 ^ n.unpair.1
  · right
    refine ⟨n.unpair.1, ⟨n.unpair.2, hk⟩, ?_, by simp [seq, term, hk]⟩
    by_contra! h
    have hp : 2 ^ n.unpair.1 ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) h.le
    have hm : max n.unpair.1 n.unpair.2 ≤ max J (2 ^ J) :=
      max_le_max h.le (hk.le.trans hp)
    have ht := Nat.pair_lt_max_add_one_sq n.unpair.1 n.unpair.2
    rw [Nat.pair_unpair] at ht
    exact (not_lt_of_ge hn) (ht.trans_le (Nat.pow_le_pow_left (by omega) 2))
  · left
    simp [seq, term, hk]

lemma seq_l2 : Tendsto (fun n => l2Norm (seq n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun j : ℕ => Real.sqrt ((2⁻¹ : ℝ) ^ j)) atTop (𝓝 0) := by
    have ht := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp geom_zero
    rw [Real.sqrt_zero] at ht
    exact ht
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  obtain ⟨J, hJ⟩ := hs ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (seq_eventually J)
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with h | ⟨j, k, hj, h⟩
  · simpa [h, l2Norm, zero_energy] using hε
  · rw [h]
    unfold l2Norm
    rw [place_energy, weight_real, ENNReal.toReal_ofReal (by positivity)]
    exact hJ j hj

def cutoffBlock (J j : ℕ) : Block j :=
  if j < J then 1 else 1 - unitAt 0 0

lemma cutoffBlock_proj (J j : ℕ) : IsStarProjection (cutoffBlock J j) := by
  constructor
  · change cutoffBlock J j * cutoffBlock J j = cutoffBlock J j
    by_cases h : j < J
    · simp [cutoffBlock, h]
    · simp [cutoffBlock, h, sub_mul, mul_sub, unit_comp]
  · change star (cutoffBlock J j) = cutoffBlock J j
    by_cases h : j < J <;> simp [cutoffBlock, h, unit_star]

noncomputable def cutoff (J : ℕ) : Algebra :=
  ⟨cutoffBlock J, memℓp_infty (by
    refine ⟨1, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact IsStarProjection.norm_le _ (cutoffBlock_proj J j))⟩

lemma cutoff_proj (J : ℕ) : IsStarProjection (cutoff J) := by
  constructor
  · change cutoff J * cutoff J = cutoff J
    apply lp.ext
    funext j
    exact (cutoffBlock_proj J j).isIdempotentElem
  · change star (cutoff J) = cutoff J
    apply lp.ext
    funext j
    exact (cutoffBlock_proj J j).isSelfAdjoint

lemma cutoff_kills (J j : ℕ) (k : Index j) (hj : J ≤ j) :
    cutoff J * place j (unitAt 0 k) = 0 := by
  apply lp.ext
  funext i
  change cutoffBlock J i * place j (unitAt 0 k) i = 0
  by_cases h : j = i
  · subst i
    simp [cutoffBlock, not_lt_of_ge hj, sub_mul, unit_comp]
  · simp [h]

lemma cutoff_trace (J : ℕ) :
    trace (1 - cutoff J) = (2 ^ J : ℝ≥0∞)⁻¹ * ∑' i : ℕ, (2 ^ i : ℝ≥0∞)⁻¹ := by
  let w : ℕ → ℝ≥0∞ := fun i => (2 ^ i : ℝ≥0∞)⁻¹
  let e : ℕ ≃ {i : ℕ // J ≤ i} :=
    { toFun := fun i => ⟨J + i, by omega⟩
      invFun := fun i => i.val - J
      left_inv := by intro i; simp
      right_inv := by intro i; apply Subtype.ext; exact Nat.add_sub_of_le i.property }
  calc
    trace (1 - cutoff J) = ∑' i : ℕ, (Set.Ici J).indicator w i := by
      unfold trace
      congr 1
      funext i
      change w i * ENNReal.ofReal (Matrix.trace (1 - cutoffBlock J i)).re = _
      by_cases h : i < J
      · simp [cutoffBlock, h, Set.indicator, not_le_of_gt h]
      · simp [cutoffBlock, h, Set.indicator, le_of_not_gt h, unit_trace]
    _ = ∑' i : {i : ℕ // J ≤ i}, w i.val := (tsum_subtype (Set.Ici J) w).symm
    _ = ∑' i : ℕ, w (J + i) := (e.tsum_eq (fun i => w i.val)).symm
    _ = _ := by
      simp only [w, ENNReal.inv_pow]
      simp only [pow_add, ENNReal.tsum_mul_left]

lemma geom_total : (∑' i : ℕ, (2 ^ i : ℝ≥0∞)⁻¹) = 2 := by
  simp only [ENNReal.inv_pow]
  rw [ENNReal.tsum_geometric]
  norm_num

lemma seq_bau : BilaterallyAlmostUniformlyZero seq := by
  intro ε hε
  have ht : Tendsto (fun j : ℕ => (2⁻¹ : ℝ) ^ j * 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using geom_zero.mul_const 2
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp ht ε hε
  have hsmall : (2⁻¹ : ℝ) ^ J * 2 < ε := by
    have hh := hJ J le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
  refine ⟨cutoff J, cutoff_proj J, ?_, ?_⟩
  · rw [cutoff_trace, geom_total, weight_real, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hsmall
  · have he : (fun n => ‖cutoff J * seq n * cutoff J‖) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [seq_eventually J] with n hn
      rcases hn with h | ⟨j, k, hj, h⟩
      · simp [h]
      · rw [h, cutoff_kills J j k hj, zero_mul, norm_zero]
    exact tendsto_const_nhds.congr' he.symm

lemma diag_large (e : Algebra) (he : trace (1 - e) < ENNReal.ofReal (1 / 2)) (j : ℕ) :
    ∃ k : Index j, (1 / 2 : ℝ) ≤ (e j k k).re := by
  by_contra! h
  have hs : (2 : ℝ) ^ j * (1 / 2) ≤ (Matrix.trace (1 - e j)).re := by
    rw [Matrix.trace, Complex.re_sum]
    calc
      (2 : ℝ) ^ j * (1 / 2) = ∑ _k : Index j, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun k _ => by
        simp [Matrix.sub_apply]
        linarith [h k])
  have ht : ENNReal.ofReal (1 / 2) ≤
      (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace (1 - e j)).re := by
    rw [weight_real, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (1 / 2 : ℝ) = (2⁻¹ : ℝ) ^ j * ((2 : ℝ) ^ j * (1 / 2)) := by
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hle : (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace (1 - e j)).re ≤ trace (1 - e) := by
    unfold trace
    exact ENNReal.le_tsum (f := fun i =>
      (2 ^ i : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace ((1 - e) i)).re) j
  exact (not_lt_of_ge (ht.trans hle)) he

lemma seq_not_au : ¬ AlmostUniformlyZero seq := by
  intro h
  obtain ⟨e, _, he, ht⟩ := h (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := diag_large e he N
  let n := Nat.pair N k.val
  have hn : N ≤ n := Nat.left_le_pair N k.val
  have heval : (seq n * e) N 0 k = e N k k := by
    rw [show seq n = place N (unitAt 0 k) from seq_pair N k, eval_mul, place_same, unit_mul]
    simp
  have hnorm : (1 / 2 : ℝ) ≤ ‖seq n * e‖ := calc
    _ ≤ (e N k k).re := hk
    _ ≤ ‖e N k k‖ := Complex.re_le_norm _
    _ ≤ ‖(seq n * e) N‖ := heval ▸ entry_norm ((seq n * e) N) 0 k
    _ ≤ ‖seq n * e‖ := lp.norm_apply_le_norm (by simp) _ _
  have habs := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at habs
  exact (not_lt_of_ge hnorm) habs

end OMA.Mo485909

theorem OMA.solution : type_of% @OMA.S_mo_485909.main := by
  exact ⟨OMA.Mo485909.seq, OMA.Mo485909.seq_finite, OMA.Mo485909.seq_l2,
    OMA.Mo485909.seq_bau, OMA.Mo485909.seq_not_au⟩
