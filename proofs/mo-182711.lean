import OMAStatements.S_mo_182711

namespace OMA.S_mo_182711

open MeasureTheory Set
open scoped ENNReal

open Filter
open scoped Topology

private def hardyCell (h : ℝ) (i : ℕ) : Set ℝ :=
  Ico ((i : ℝ) * h) (((i : ℝ) + 1) * h)

private theorem measurable_hardyCell (h : ℝ) (i : ℕ) :
    MeasurableSet (hardyCell h i) := measurableSet_Ico

private theorem hardyCell_nonneg {h : ℝ} (hh : 0 < h) {i : ℕ} {x : ℝ}
    (hx : x ∈ hardyCell h i) : 0 ≤ x :=
  (mul_nonneg i.cast_nonneg hh.le).trans hx.1

private theorem floor_eq_of_hardyCell {h : ℝ} (hh : 0 < h) {i : ℕ} {x : ℝ}
    (hx : x ∈ hardyCell h i) : ⌊x / h⌋₊ = i :=
  (Nat.floor_eq_iff (div_nonneg (hardyCell_nonneg hh hx) hh.le)).2
    ⟨(le_div_iff₀ hh).2 hx.1, (div_lt_iff₀ hh).2 hx.2⟩

private theorem positiveVolume_hardyCell {h : ℝ} (hh : 0 < h) (i : ℕ) :
    positiveVolume (hardyCell h i) = ENNReal.ofReal h := by
  have hsub : hardyCell h i ⊆ Ici 0 := fun _ hx => hardyCell_nonneg hh hx
  rw [positiveVolume, Measure.restrict_apply (measurable_hardyCell h i), inter_eq_left.mpr hsub]
  unfold hardyCell
  rw [Real.volume_Ico, show ((i : ℝ) + 1) * h - (i : ℝ) * h = h by ring]

private theorem hardyCell_cover {h : ℝ} (hh : 0 < h) :
    (⋃ i : ℕ, hardyCell h i) = Ici 0 := by
  ext x
  rw [mem_iUnion, mem_Ici]
  constructor
  · rintro ⟨i, hi⟩
    exact hardyCell_nonneg hh hi
  · intro hx
    exact ⟨⌊x/h⌋₊, (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hx hh.le)),
      (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (x/h))⟩

private theorem lintegral_hardyCell {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂positiveVolume) = ∑' i : ℕ, ∫⁻ x in hardyCell h i, f x ∂positiveVolume := by
  rw [← lintegral_iUnion (measurable_hardyCell h) _ f, hardyCell_cover hh]
  · unfold positiveVolume
    rw [Measure.restrict_restrict measurableSet_Ici, inter_self]
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij ((floor_eq_of_hardyCell hh hxi).symm.trans (floor_eq_of_hardyCell hh hxj))

private noncomputable def cellMass (h : ℝ) (f : ℝ → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in hardyCell h i, f x ∂positiveVolume

private noncomputable def cellCoeff (r : ℝ) (f : ℝ → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  cellMass (r^2) f i * (ENNReal.ofReal r)⁻¹

private theorem half_rpow_square (x : ℝ≥0∞) : (x ^ ((1:ℝ)/2)) ^ (2:ℕ) = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem cellCoeff_sq_le {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (i : ℕ) :
    cellCoeff r f i ^ 2 ≤ cellMass (r^2) (fun x => f x ^ 2) i := by
  let μ := positiveVolume.restrict (hardyCell (r^2) i)
  let F := cellMass (r^2) (fun x => f x ^ 2) i
  let R := ENNReal.ofReal r
  have hR0 : R ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hr)
  have hRt : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable (g := fun _ => 1) measurable_const.aemeasurable
  have hμ : μ univ = R ^ (2:ℕ) := by
    rw [show μ univ = positiveVolume (hardyCell (r^2) i) by simp [μ],
      positiveVolume_hardyCell (sq_pos_of_pos hr), ENNReal.ofReal_pow hr.le]
  have hholder : cellMass (r^2) f i ≤ F ^ ((1:ℝ)/2) * (R ^ (2:ℕ)) ^ ((1:ℝ)/2) := by
    change (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, f x ^ (2:ℕ) ∂μ) ^ ((1:ℝ)/2) * (R ^ (2:ℕ)) ^ ((1:ℝ)/2)
    simpa only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_one, hμ] using hnorm
  have hsquares := pow_le_pow_left' hholder (2:ℕ)
  rw [mul_pow, half_rpow_square, half_rpow_square] at hsquares
  have hc : R ^ (2:ℕ) * (R⁻¹) ^ (2:ℕ) = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel hR0 hRt, one_pow]
  calc
    cellCoeff r f i ^ 2 = cellMass (r^2) f i ^ 2 * (R⁻¹) ^ (2:ℕ) := mul_pow _ _ _
    _ ≤ (F * R ^ (2:ℕ)) * (R⁻¹) ^ (2:ℕ) := by gcongr
    _ = F := by rw [mul_assoc, hc, mul_one]

private theorem cellCoeff_norm {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∑' i, cellCoeff r f i ^ 2) ≤ ∫⁻ x, f x ^ 2 ∂positiveVolume := by
  rw [lintegral_hardyCell (sq_pos_of_pos hr)]
  exact ENNReal.tsum_le_tsum fun i => cellCoeff_sq_le hr hf i

private noncomputable def meshDenom (h x y : ℝ) : ℝ :=
  Real.pi * ((⌊x/h⌋₊ : ℝ) + (⌊y/h⌋₊ : ℝ) + 2) * h

private noncomputable def meshKernel (h x y : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (meshDenom h x y))⁻¹

private theorem meshKernel_eq {h : ℝ} (hh : 0 < h) {i j : ℕ} {x y : ℝ}
    (hx : x ∈ hardyCell h i) (hy : y ∈ hardyCell h j) :
    meshKernel h x y = discreteKernel i j * (ENNReal.ofReal h)⁻¹ := by
  unfold meshKernel meshDenom discreteKernel
  rw [floor_eq_of_hardyCell hh hx, floor_eq_of_hardyCell hh hy,
    ENNReal.ofReal_mul' hh.le, ENNReal.mul_inv (by simp) (by simp)]

private theorem inner_partition {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) {i : ℕ} {x : ℝ} (hx : x ∈ hardyCell h i) (c : ℝ≥0∞) :
    (∫⁻ y, c * g y * meshKernel h x y ∂positiveVolume) =
      ∑' j, c * cellMass h g j * (discreteKernel i j * (ENNReal.ofReal h)⁻¹) := by
  rw [lintegral_hardyCell hh]
  apply tsum_congr
  intro j
  calc
    _ = ∫⁻ y in hardyCell h j,
          c * g y * (discreteKernel i j * (ENNReal.ofReal h)⁻¹) ∂positiveVolume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_hardyCell h j)] with y hy
      rw [meshKernel_eq hh hx hy]
    _ = _ := by
      have hm : Measurable (fun y => c * g y) := measurable_const.mul hg
      rw [lintegral_mul_const _ hm, lintegral_const_mul _ hg, cellMass]

private theorem meshForm_eq {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, f x * g y * meshKernel (r^2) x y ∂positiveVolume ∂positiveVolume) =
      ∑' i, ∑' j, cellCoeff r f i * cellCoeff r g j * discreteKernel i j := by
  have hh : 0 < r^2 := sq_pos_of_pos hr
  rw [lintegral_hardyCell hh]
  apply tsum_congr
  intro i
  calc
    _ = ∫⁻ x in hardyCell (r^2) i, ∑' j,
          f x * cellMass (r^2) g j * (discreteKernel i j * (ENNReal.ofReal (r^2))⁻¹)
          ∂positiveVolume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_hardyCell (r^2) i)] with x hx
      exact inner_partition hh hg hx (f x)
    _ = _ := by
      have hm (j : ℕ) : Measurable (fun x => f x * cellMass (r^2) g j) :=
        hf.mul measurable_const
      have hm' (j : ℕ) : Measurable (fun x =>
          f x * cellMass (r^2) g j * (discreteKernel i j * (ENNReal.ofReal (r^2))⁻¹)) :=
        (hm j).mul measurable_const
      rw [lintegral_tsum (fun j => (hm' j).aemeasurable)]
      apply tsum_congr
      intro j
      rw [lintegral_mul_const _ (hm j), lintegral_mul_const _ hf]
      change cellMass (r^2) f i * cellMass (r^2) g j *
        (discreteKernel i j * (ENNReal.ofReal (r^2))⁻¹) =
        cellCoeff r f i * cellCoeff r g j * discreteKernel i j
      unfold cellCoeff
      rw [ENNReal.ofReal_pow hr.le]
      simp only [pow_two, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
        (Or.inl ENNReal.ofReal_ne_top)]
      ac_rfl

private theorem meshDenom_bounds {h x y : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.pi * (x + y) ≤ meshDenom h x y ∧
      meshDenom h x y ≤ Real.pi * (x + y + 2*h) := by
  have hx₁ : (⌊x/h⌋₊ : ℝ) * h ≤ x :=
    (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hx hh.le))
  have hx₂ : x < ((⌊x/h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)
  have hy₁ : (⌊y/h⌋₊ : ℝ) * h ≤ y :=
    (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hy hh.le))
  have hy₂ : y < ((⌊y/h⌋₊ : ℝ) + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)
  rw [meshDenom, mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    linarith
  · apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    linarith

/-- Right-endpoint sampling underestimates the Hardy kernel, with a uniform
error bound when the sum of the two coordinates is bounded away from zero. -/
private theorem meshKernel_error {h x y : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x + y) :
    0 ≤ (Real.pi * (x + y))⁻¹ - (meshDenom h x y)⁻¹ ∧
      (Real.pi * (x + y))⁻¹ - (meshDenom h x y)⁻¹ ≤
        2*h / (Real.pi * (x+y)^2) := by
  obtain ⟨h₁, h₂⟩ := meshDenom_bounds hh hx hy
  have hbase : 0 < Real.pi * (x+y) := mul_pos Real.pi_pos hxy
  have hdenom : 0 < meshDenom h x y := hbase.trans_le h₁
  constructor
  · exact sub_nonneg.mpr (inv_le_inv₀ hdenom hbase |>.2 h₁)
  · have heq :
        (Real.pi * (x+y))⁻¹ - (meshDenom h x y)⁻¹ =
          (meshDenom h x y - Real.pi * (x+y)) /
            (Real.pi * (x+y) * meshDenom h x y) := by
      field_simp [hbase.ne', hdenom.ne', Real.pi_pos.ne', hxy.ne']
    rw [heq]
    calc
      _ ≤ Real.pi * (2*h) / (Real.pi * (x+y) * meshDenom h x y) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg hbase.le hdenom.le)
        linarith
      _ ≤ Real.pi * (2*h) / (Real.pi * (x+y) * (Real.pi * (x+y))) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hbase hbase)
          (mul_le_mul_of_nonneg_left h₁ hbase.le)
      _ = _ := by field_simp [Real.pi_pos.ne', hxy.ne']

private theorem measurable_meshKernel (h : ℝ) :
    Measurable (fun p : ℝ × ℝ => meshKernel h p.1 p.2) := by
  unfold meshKernel meshDenom
  fun_prop

private theorem measurable_continuousKernel :
    Measurable (fun p : ℝ × ℝ => continuousKernel p.1 p.2) := by
  unfold continuousKernel
  fun_prop

private noncomputable def rootWidth (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem rootWidth_pos (n : ℕ) : 0 < rootWidth n := by
  unfold rootWidth
  positivity

private theorem meshDenom_tendsto {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ => meshDenom (rootWidth n ^ 2) x y) atTop
      (𝓝 (Real.pi * (x + y))) := by
  have hr : Tendsto rootWidth atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hh : Tendsto (fun n : ℕ => rootWidth n ^ 2) atTop (𝓝 (0:ℝ)) := by
    simpa using hr.pow 2
  have hu : Tendsto (fun n : ℕ => Real.pi * (x + y + 2 * rootWidth n ^ 2)) atTop
      (𝓝 (Real.pi * (x + y))) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hh))
  exact tendsto_const_nhds.squeeze hu
    (fun n => (meshDenom_bounds (sq_pos_of_pos (rootWidth_pos n)) hx hy).1)
    (fun n => (meshDenom_bounds (sq_pos_of_pos (rootWidth_pos n)) hx hy).2)

private theorem meshKernel_tendsto {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ => meshKernel (rootWidth n ^ 2) x y) atTop
      (𝓝 (continuousKernel x y)) :=
  tendsto_inv_iff.2 (ENNReal.tendsto_ofReal (meshDenom_tendsto hx hy))

private instance : SigmaFinite positiveVolume := by
  unfold positiveVolume
  infer_instance

theorem continuous_of_discrete {C : ℝ≥0∞} (hd : DiscreteBound C) : ContinuousBound C := by
  intro f g hf hg hfn hgn
  let μ := positiveVolume.prod positiveVolume
  let B : (ℝ × ℝ) → ℝ≥0∞ := fun p => f p.1 * g p.2 * continuousKernel p.1 p.2
  let Bn (n : ℕ) : (ℝ × ℝ) → ℝ≥0∞ :=
    fun p => f p.1 * g p.2 * meshKernel (rootWidth n ^ 2) p.1 p.2
  have hB : Measurable B :=
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul measurable_continuousKernel
  have hBn (n : ℕ) : Measurable (Bn n) :=
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul (measurable_meshKernel _)
  have hnBound (n : ℕ) : (∫⁻ p, Bn n p ∂μ) ≤ C := by
    rw [lintegral_prod _ (hBn n).aemeasurable]
    change (∫⁻ x, ∫⁻ y,
      f x * g y * meshKernel (rootWidth n ^ 2) x y ∂positiveVolume ∂positiveVolume) ≤ C
    rw [meshForm_eq (rootWidth_pos n) hf hg]
    exact hd _ _ ((cellCoeff_norm (rootWidth_pos n) hf).trans hfn)
      ((cellCoeff_norm (rootWidth_pos n) hg).trans hgn)
  have haen : ∀ᵐ p ∂μ, p ∈ (Ici (0:ℝ)) ×ˢ (Ici (0:ℝ)) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ici.prod measurableSet_Ici)).2
    filter_upwards [show ∀ᵐ x ∂positiveVolume, x ∈ Ici (0:ℝ) from
      ae_restrict_mem measurableSet_Ici] with x hx
    filter_upwards [show ∀ᵐ y ∂positiveVolume, y ∈ Ici (0:ℝ) from
      ae_restrict_mem measurableSet_Ici] with y hy
    exact ⟨hx, hy⟩
  have hlim : ∀ᵐ p ∂μ, liminf (fun n => Bn n p) atTop = B p := by
    filter_upwards [haen] with p hp
    have hK : continuousKernel p.1 p.2 ≠ 0 := by
      unfold continuousKernel
      simp
    have ht : Tendsto (fun n => Bn n p) atTop (𝓝 (B p)) :=
      ENNReal.Tendsto.const_mul (meshKernel_tendsto hp.1 hp.2) (Or.inl hK)
    exact ht.liminf_eq
  rw [← lintegral_prod _ hB.aemeasurable]
  change (∫⁻ p, B p ∂μ) ≤ C
  calc
    _ = ∫⁻ p, liminf (fun n => Bn n p) atTop ∂μ := lintegral_congr_ae (hlim.mono fun _ h => h.symm)
    _ ≤ liminf (fun n => ∫⁻ p, Bn n p ∂μ) atTop := lintegral_liminf_le hBn
    _ ≤ C := liminf_le_of_frequently_le' (Eventually.of_forall hnBound).frequently
private theorem lintegral_on_unit_cells (g : ℕ → ℝ≥0∞) :
    (∫⁻ x : ℝ, g ⌊x⌋₊ ∂positiveVolume) = ∑' n, g n := by
  rw [lintegral_hardyCell (by norm_num : (0 : ℝ) < 1)]
  apply tsum_congr
  intro n
  have heq : EqOn (fun x : ℝ => g ⌊x⌋₊) (fun _ => g n) (hardyCell 1 n) := by
    intro x hx
    have hi := floor_eq_of_hardyCell (by norm_num : (0 : ℝ) < 1) hx
    exact congrArg g (by simpa using hi)
  rw [setLIntegral_congr_fun (measurable_hardyCell 1 n) heq, setLIntegral_const,
    positiveVolume_hardyCell (by norm_num : (0 : ℝ) < 1)]
  simp

theorem discrete_of_continuous {C : ℝ≥0∞} : ContinuousBound C → DiscreteBound C := by
  intro h a b ha hb
  have hstep := h (fun x => a ⌊x⌋₊) (fun y => b ⌊y⌋₊)
    ((measurable_of_countable a).comp Nat.measurable_floor)
    ((measurable_of_countable b).comp Nat.measurable_floor)
    ((lintegral_on_unit_cells (fun i => a i ^ 2)).trans_le ha)
    ((lintegral_on_unit_cells (fun i => b i ^ 2)).trans_le hb)
  refine le_trans ?_ hstep
  rw [← lintegral_on_unit_cells (fun i => ∑' j, a i * b j * discreteKernel i j)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← lintegral_on_unit_cells (fun j => a ⌊x⌋₊ * b j * discreteKernel ⌊x⌋₊ j)]
  apply lintegral_mono
  intro y
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  apply ENNReal.inv_le_inv.mpr
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  linarith [Nat.lt_floor_add_one x, Nat.lt_floor_add_one y]

/-- In either direction, the sharp upper bound is carried to the same value.
In particular a least discrete bound of 1 gives both continuous boundedness
by 1 and the impossibility of any smaller continuous bound. -/
theorem sharp_bound_transfer (C : ℝ≥0∞) :
    IsLeast { c | DiscreteBound c } C ↔ IsLeast { c | ContinuousBound c } C := by
  have h : { c | DiscreteBound c } = { c | ContinuousBound c } :=
    Set.ext fun c => ⟨continuous_of_discrete, discrete_of_continuous⟩
  rw [h]


end OMA.S_mo_182711

theorem OMA.solution : type_of% @OMA.S_mo_182711.main := by
  intro C
  exact ⟨OMA.S_mo_182711.continuous_of_discrete, OMA.S_mo_182711.discrete_of_continuous⟩
