import OMAStatements.S_mo_483107

/- PeriodicCell.lean -/
section

open Filter MeasureTheory Set

namespace MO483107

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

def integerVector {n : ℕ} (z : Fin n → ℤ) : Euclid n :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

def unitCell (n : ℕ) : Set (Euclid n) :=
  {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

theorem measurableSet_unitCell (n : ℕ) : MeasurableSet (unitCell n) := by
  have he : unitCell n = ⋂ i : Fin n, (fun x : Euclid n => x i) ⁻¹' Ico (0 : ℝ) 1 := by
    ext x
    simp [unitCell]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable

theorem exists_sub_integerVector_mem_unitCell {n : ℕ} (x : Euclid n) :
    ∃ z : Fin n → ℤ, x - integerVector z ∈ unitCell n := by
  refine ⟨fun i => ⌊x i⌋,?_⟩
  intro i
  change x i - (⌊x i⌋ : ℝ) ∈ Ico (0 : ℝ) 1
  exact ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add').mpr (Int.lt_floor_add_one _)⟩

theorem ae_of_periodic_restrict {n : ℕ} {p : Euclid n → Prop}
    (hperiodic : ∀ x (z : Fin n → ℤ), p (x - integerVector z) → p x)
    (h : ∀ᵐ x ∂volume.restrict (unitCell n), p x) :
    ∀ᵐ x ∂volume, p x := by
  have h' := (ae_restrict_iff' (measurableSet_unitCell n)).mp h
  have hshift (z : Fin n → ℤ) :
      ∀ᵐ x ∂(volume : Measure (Euclid n)),
        x - integerVector z ∈ unitCell n → p (x - integerVector z) :=
    (measurePreserving_sub_right volume (integerVector z)).quasiMeasurePreserving.ae h'
  filter_upwards [ae_all_iff.mpr hshift] with x hx
  obtain ⟨z,hz⟩ := exists_sub_integerVector_mem_unitCell x
  exact hperiodic x z (hx z hz)

end MO483107

end

/- DyadicGrid.lean -/
section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace MO483107

def dyadicScale (k : ℕ) : ℕ := 2 ^ k

theorem dyadicScale_pos (k : ℕ) : 0 < dyadicScale k := by
  unfold dyadicScale
  positivity

private theorem dyadicScale_real_pos (k : ℕ) : (0 : ℝ) < dyadicScale k := by
  exact_mod_cast dyadicScale_pos k

noncomputable def dyadicIndex {n : ℕ} (k : ℕ) (x : Euclid n) (i : Fin n) : ℤ :=
  ⌊(dyadicScale k : ℝ) * x i⌋

noncomputable def dyadicAnchor {n : ℕ} (k : ℕ) (z : Fin n → ℤ) : Euclid n :=
  WithLp.toLp 2 fun i => (z i : ℝ) / dyadicScale k

def dyadicCell {n : ℕ} (k : ℕ) (z : Fin n → ℤ) : Set (Euclid n) :=
  {x | ∀ i, x i ∈ Ico ((z i : ℝ) / dyadicScale k) (((z i : ℝ) + 1) / dyadicScale k)}

def dyadicOpenCell {n : ℕ} (k : ℕ) (z : Fin n → ℤ) : Set (Euclid n) :=
  {x | ∀ i, x i ∈ Ioo ((z i : ℝ) / dyadicScale k) (((z i : ℝ) + 1) / dyadicScale k)}

def dyadicFaces (n k : ℕ) : Set (Euclid n) :=
  ⋃ (i : Fin n) (z : ℤ), {x | x i = (z : ℝ) / dyadicScale k}

abbrev unitCellGridIndex (n k : ℕ) := Fin n → Fin (dyadicScale k)

def unitCellGridLabel {n k : ℕ} (z : unitCellGridIndex n k) : Fin n → ℤ :=
  fun i => (z i).val

theorem dyadicOpenCell_subset_cell {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    dyadicOpenCell k z ⊆ dyadicCell k z :=
  fun _ hx i => ⟨(hx i).1.le,(hx i).2⟩

theorem dyadicCell_mem_index_iff {n : ℕ} (k : ℕ) (z : Fin n → ℤ) (x : Euclid n) :
    x ∈ dyadicCell k z ↔ dyadicIndex k x = z := by
  change (∀ i, (z i : ℝ) / dyadicScale k ≤ x i ∧ x i < ((z i : ℝ) + 1) / dyadicScale k) ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [div_le_iff₀ (dyadicScale_real_pos k), lt_div_iff₀ (dyadicScale_real_pos k), dyadicIndex,
    Int.floor_eq_iff, mul_comm (x i)]

theorem mem_dyadicCell_index {n : ℕ} (k : ℕ) (x : Euclid n) :
    x ∈ dyadicCell k (dyadicIndex k x) :=
  (dyadicCell_mem_index_iff _ _ _).2 rfl

theorem dyadicAnchor_mem_cell {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    dyadicAnchor k z ∈ dyadicCell k z := by
  intro i
  change (z i : ℝ) / dyadicScale k ≤ _ ∧ (z i : ℝ) / dyadicScale k < _
  refine ⟨le_rfl, (div_lt_div_iff_of_pos_right (dyadicScale_real_pos k)).2 ?_⟩
  linarith

theorem dyadicIndex_anchor {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    dyadicIndex k (dyadicAnchor k z) = z :=
  (dyadicCell_mem_index_iff _ _ _).1 (dyadicAnchor_mem_cell _ _)

theorem isOpen_dyadicOpenCell {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    IsOpen (dyadicOpenCell k z) := by
  have h : dyadicOpenCell k z = ⋂ i : Fin n, (fun x : Euclid n => x i) ⁻¹'
      Ioo ((z i : ℝ) / dyadicScale k) (((z i : ℝ) + 1) / dyadicScale k) := by
    ext x
    simp [dyadicOpenCell]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

theorem measurableSet_dyadicCell {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    MeasurableSet (dyadicCell k z) := by
  have h : dyadicCell k z = ⋂ i : Fin n, (fun x : Euclid n => x i) ⁻¹'
      Ico ((z i : ℝ) / dyadicScale k) (((z i : ℝ) + 1) / dyadicScale k) := by
    ext x
    simp [dyadicCell]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

theorem dyadicCell_pairwise {n : ℕ} (k : ℕ) :
    Pairwise (fun a b : Fin n → ℤ => Disjoint (dyadicCell k a) (dyadicCell k b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  exact hab (((dyadicCell_mem_index_iff _ _ _).1 hxa).symm.trans
    ((dyadicCell_mem_index_iff _ _ _).1 hxb))

theorem dyadicIndex_add {n : ℕ} (k l : ℕ) (x : Euclid n) (i : Fin n) :
    dyadicIndex (k + l) x i / (dyadicScale l : ℤ) = dyadicIndex k x i := by
  have he : (dyadicScale (k+l) : ℝ) * x i =
      ((dyadicScale k : ℝ) * x i) * dyadicScale l := by
    simp only [dyadicScale, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp only [dyadicIndex, he]
  exact Int.mul_natCast_floor_div_cancel (dyadicScale_pos l).ne' _

theorem dyadicIndex_refines {n : ℕ} {k l : ℕ} (hkl : k ≤ l) {x y : Euclid n}
    (hxy : dyadicIndex l x = dyadicIndex l y) : dyadicIndex k x = dyadicIndex k y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkl
  funext i
  rw [← dyadicIndex_add k m x i, ← dyadicIndex_add k m y i, hxy]

theorem dyadicCell_refines {n : ℕ} {k l : ℕ} (hkl : k ≤ l)
    (z : Fin n → ℤ) : dyadicCell l z ⊆ dyadicCell k (dyadicIndex k (dyadicAnchor l z)) := by
  intro x hx
  apply (dyadicCell_mem_index_iff _ _ _).2
  apply dyadicIndex_refines hkl
  rw [dyadicIndex_anchor]
  exact (dyadicCell_mem_index_iff _ _ _).1 hx

theorem dyadicAnchor_left {n : ℕ} (k : ℕ) (x : Euclid n) (i : Fin n) :
    dyadicAnchor k (dyadicIndex k x) i ≤ x i :=
  (mem_dyadicCell_index k x i).1

theorem dyadicAnchor_preserves_exterior {n : ℕ} {k l : ℕ} (hkl : k ≤ l)
    {z : Fin n → ℤ} {x : Euclid n} (hx : x ∉ dyadicOpenCell k z) :
    dyadicAnchor l (dyadicIndex l x) ∉ dyadicOpenCell k z := by
  intro ha
  have hx' : x ∈ dyadicCell k z := by
    apply (dyadicCell_mem_index_iff _ _ _).2
    have h := (dyadicCell_mem_index_iff _ _ _).1 (dyadicOpenCell_subset_cell _ _ ha)
    rw [← h]
    exact dyadicIndex_refines hkl (dyadicIndex_anchor _ _).symm
  apply hx
  intro i
  exact ⟨(ha i).1.trans_le (dyadicAnchor_left l x i),(hx' i).2⟩

theorem dyadicIndex_translate {n : ℕ} (k : ℕ) (x : Euclid n) (z : Fin n → ℤ) :
    dyadicIndex k (x - integerVector z) = fun i => dyadicIndex k x i - (dyadicScale k : ℤ) * z i := by
  funext i
  change ⌊(dyadicScale k : ℝ) * (x i - (z i : ℝ))⌋ = _
  rw [mul_sub, ← Int.cast_natCast (R := ℝ) (dyadicScale k), ← Int.cast_mul, Int.floor_sub_intCast]
  rfl

theorem dyadicAnchor_translate {n : ℕ} (k : ℕ) (x : Euclid n) (z : Fin n → ℤ) :
    dyadicAnchor k (dyadicIndex k (x - integerVector z)) =
      dyadicAnchor k (dyadicIndex k x) - integerVector z := by
  rw [dyadicIndex_translate]
  apply PiLp.ext
  intro i
  change ((dyadicIndex k x i - (dyadicScale k : ℤ) * z i : ℤ) : ℝ) / dyadicScale k =
    (dyadicIndex k x i : ℝ) / dyadicScale k - (z i : ℝ)
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have h := (dyadicScale_real_pos k).ne'
  field_simp

theorem coordinate_level_null {n : ℕ} (i : Fin n) (a : ℝ) :
    volume {x : Euclid n | x i = a} = 0 := by
  have h : (volume : Measure (Fin n → ℝ)) {x | x i = a} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i a
  rw [← (PiLp.volume_preserving_toLp (Fin n)).map_eq,
    Measure.map_apply (PiLp.volume_preserving_toLp _).measurable
      (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet]
  exact h

theorem dyadicFaces_null (n k : ℕ) : volume (dyadicFaces n k) = 0 := by
  apply measure_iUnion_null fun i => ?_
  exact measure_iUnion_null fun z => coordinate_level_null i _

theorem dyadicCell_mem_open_off_faces {n : ℕ} (k : ℕ) (z : Fin n → ℤ) {x : Euclid n}
    (hx : x ∈ dyadicCell k z) (hf : x ∉ dyadicFaces n k) : x ∈ dyadicOpenCell k z := by
  intro i
  refine ⟨lt_of_le_of_ne (hx i).1 (fun he => hf ?_), (hx i).2⟩
  exact mem_iUnion_of_mem i (mem_iUnion_of_mem (z i) he.symm)

theorem exists_unitCellGridLabel {n k : ℕ} {x : Euclid n} (hx : x ∈ unitCell n) :
    ∃ z : unitCellGridIndex n k, x ∈ dyadicCell k (unitCellGridLabel z) := by
  have hpos (i : Fin n) : 0 ≤ dyadicIndex k x i := Int.floor_nonneg.mpr
    (mul_nonneg (dyadicScale_real_pos k).le (hx i).1)
  have hlt (i : Fin n) : dyadicIndex k x i < (dyadicScale k : ℤ) := by
    apply Int.floor_lt.mpr
    rw [Int.cast_natCast]
    exact mul_lt_of_lt_one_right (dyadicScale_real_pos k) (hx i).2
  let z : unitCellGridIndex n k := fun i => ⟨(dyadicIndex k x i).toNat, (Int.toNat_lt_of_ne_zero (dyadicScale_pos k).ne').2 (hlt i)⟩
  refine ⟨z, (dyadicCell_mem_index_iff _ _ _).2 ?_⟩
  funext i
  exact (Int.toNat_of_nonneg (hpos i)).symm

theorem unitCellGridLabel_cell_subset {n k : ℕ} (z : unitCellGridIndex n k) :
    dyadicCell k (unitCellGridLabel z) ⊆ unitCell n := by
  intro x hx i
  have h0 : (0 : ℝ) ≤ (((z i).val : ℕ) : ℝ) / dyadicScale k := by positivity
  have h1 : (((z i).val : ℕ) : ℝ) + 1 ≤ (dyadicScale k : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (z i).isLt
  refine ⟨h0.trans ?_, (hx i).2.trans_le ?_⟩
  · simpa [unitCellGridLabel] using (hx i).1
  · rw [div_le_iff₀ (dyadicScale_real_pos k), one_mul]
    simpa [unitCellGridLabel] using h1


theorem unitCellGrid_partition (n k : ℕ) :
    (⋃ z : unitCellGridIndex n k, dyadicCell k (unitCellGridLabel z)) = unitCell n := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact unitCellGridLabel_cell_subset z hz
  · intro hx
    obtain ⟨z,hz⟩ := exists_unitCellGridLabel (k := k) hx
    exact mem_iUnion_of_mem z hz

theorem unitCellGrid_open_partition_ae (n k : ℕ) :
    ∀ᵐ x ∂(volume : Measure (Euclid n)), x ∈ unitCell n →
      x ∈ ⋃ z : unitCellGridIndex n k, dyadicOpenCell k (unitCellGridLabel z) := by
  filter_upwards [compl_mem_ae_iff.mpr (dyadicFaces_null n k)] with x hf hx
  obtain ⟨z,hz⟩ := exists_unitCellGridLabel (k := k) hx
  exact mem_iUnion_of_mem z (dyadicCell_mem_open_off_faces _ _ hz hf)

noncomputable def dyadicDiameter (n k : ℕ) : ℝ := Real.sqrt n / dyadicScale k

theorem dyadicCell_dist_le {n k : ℕ} {z : Fin n → ℤ} {x y : Euclid n}
    (hx : x ∈ dyadicCell k z) (hy : y ∈ dyadicCell k z) : dist x y ≤ dyadicDiameter n k := by
  let d : ℝ := 1 / dyadicScale k
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hi (i : Fin n) : dist (x i) (y i) ≤ d := by
    rw [Real.dist_eq, abs_le]
    have hwidth : (((z i : ℝ) + 1) / dyadicScale k) -
        ((z i : ℝ) / dyadicScale k) = d := by simp [d, add_div]
    have hxl := (hx i).1
    have hxu := (hx i).2
    have hyl := (hy i).1
    have hyu := (hy i).2
    constructor <;> linarith
  have hsum : ∑ i : Fin n, dist (x i) (y i) ^ 2 ≤ (n : ℝ) * d ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, d^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ dist_nonneg (hi i) 2
      _ = _ := by simp
  rw [EuclideanSpace.dist_eq, dyadicDiameter]
  calc
    _ ≤ Real.sqrt ((n : ℝ) * d ^ 2) := Real.sqrt_le_sqrt hsum
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd]
      simp [d, div_eq_mul_inv]

theorem isBounded_dyadicCell {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    Bornology.IsBounded (dyadicCell k z) := by
  refine (Metric.isBounded_closedBall (x := dyadicAnchor k z) (r := dyadicDiameter n k)).subset ?_
  intro x hx
  exact Metric.mem_closedBall.mpr (dyadicCell_dist_le hx (dyadicAnchor_mem_cell _ _))

theorem isBounded_dyadicOpenCell {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    Bornology.IsBounded (dyadicOpenCell k z) :=
  (isBounded_dyadicCell _ _).subset (dyadicOpenCell_subset_cell _ _)

theorem dyadicDiameter_tendsto_zero (n : ℕ) :
    Tendsto (dyadicDiameter n) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)).const_mul (Real.sqrt n)
  change Tendsto (fun k => Real.sqrt n / (dyadicScale k : ℝ)) atTop (𝓝 0)
  simpa [dyadicScale, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, inv_pow] using ht

theorem dyadicCell_oscillation {n : ℕ} {Y : Type*} [PseudoMetricSpace Y] {f : Euclid n → Y}
    (hf : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x y : Euclid n, dyadicIndex k x = dyadicIndex k y → dist (f x) (f y) < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  filter_upwards [(dyadicDiameter_tendsto_zero n).eventually_lt_const hδ] with k hk x y hxy
  apply h
  apply lt_of_le_of_lt _ hk
  apply dyadicCell_dist_le (mem_dyadicCell_index k x)
  rw [hxy]
  exact mem_dyadicCell_index _ _

noncomputable def dyadicApprox {n : ℕ} {Y : Type*} (k : ℕ) (f : Euclid n → Y) (x : Euclid n) : Y :=
  f (dyadicAnchor k (dyadicIndex k x))

theorem dyadicApprox_const_on_cell {n : ℕ} {Y : Type*} (k : ℕ) (f : Euclid n → Y)
    (z : Fin n → ℤ) {x : Euclid n} (hx : x ∈ dyadicCell k z) :
    dyadicApprox k f x = f (dyadicAnchor k z) := by
  rw [dyadicApprox, (dyadicCell_mem_index_iff _ _ _).1 hx]

theorem dyadicApprox_zero_outside {n : ℕ} {Y : Type*} [Zero Y]
    {k l : ℕ} (hkl : k ≤ l) {z : Fin n → ℤ} {f : Euclid n → Y}
    (hf : ∀ x ∉ dyadicOpenCell k z, f x = 0) {x : Euclid n}
    (hx : x ∉ dyadicOpenCell k z) : dyadicApprox l f x = 0 :=
  hf _ (dyadicAnchor_preserves_exterior hkl hx)

theorem dyadicApprox_translate {n : ℕ} {Y : Type*} (k : ℕ) {f : Euclid n → Y}
    (hf : ∀ x z, f (x - integerVector z) = f x) (x : Euclid n) (z : Fin n → ℤ) :
    dyadicApprox k f (x - integerVector z) = dyadicApprox k f x := by
  rw [dyadicApprox, dyadicAnchor_translate, hf]
  rfl

theorem dyadicCell_oscillation_family {n : ℕ} {ι : Type*} [Finite ι] {Y : Type*}
    [PseudoMetricSpace Y] (f : ι → Euclid n → Y) (hf : ∀ i, UniformContinuous (f i))
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) (k₀ : ℕ) :
    ∃ k ≥ k₀, ∀ i x y, dyadicIndex k x = dyadicIndex k y → dist (f i x) (f i y) < ε i := by
  have h := Filter.eventually_all.mpr fun i => dyadicCell_oscillation (hf i) (hε i)
  exact ((eventually_ge_atTop k₀).and h).exists.imp fun _ hk => hk

theorem dyadicApprox_family {n : ℕ} {ι : Type*} [Finite ι] {Y : Type*}
    [PseudoMetricSpace Y] (f : ι → Euclid n → Y) (hf : ∀ i, UniformContinuous (f i))
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) (k₀ : ℕ) :
    ∃ k ≥ k₀, ∀ i x, dist (dyadicApprox k (f i) x) (f i x) < ε i := by
  obtain ⟨k,hk,h⟩ := dyadicCell_oscillation_family f hf ε hε k₀
  exact ⟨k,hk,fun i x => h i _ _ (dyadicIndex_anchor k (dyadicIndex k x))⟩

private theorem dyadicIndex_zero_on_unitCell {n : ℕ} {x : Euclid n} (hx : x ∈ unitCell n) :
    dyadicIndex 0 x = 0 := by
  apply (dyadicCell_mem_index_iff _ _ _).1
  intro i
  simpa [dyadicScale] using hx i

/-- Continuous functions on Euclidean space that repeat under every integer translation
are uniformly continuous. -/
theorem uniformContinuous_of_integerPeriod {n : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {f : Euclid n → Y} (hf : Continuous f) (hp : ∀ x z, f (x - integerVector z) = f x) :
    UniformContinuous f := by
  let R := dyadicDiameter n 0
  have h_uc := (isCompact_closedBall (0 : Euclid n) (R+1)).uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,hcontrol⟩ := Metric.uniformContinuousOn_iff.mp h_uc ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro x y hxy
  obtain ⟨z,hz⟩ := exists_sub_integerVector_mem_unitCell x
  let a := x - integerVector z
  let b := y - integerVector z
  have ha : a ∈ dyadicCell 0 0 := (dyadicCell_mem_index_iff _ _ _).2 (dyadicIndex_zero_on_unitCell hz)
  have h0 : (0 : Euclid n) ∈ dyadicCell 0 0 := by
    have ha0 : dyadicAnchor (n := n) 0 0 = 0 := by
      apply PiLp.ext
      intro i
      simp [dyadicAnchor]
    rw [← ha0]
    exact dyadicAnchor_mem_cell _ _
  have haR : dist a 0 ≤ R := dyadicCell_dist_le ha h0
  have hab : dist a b = dist x y := by
    simp [a,b,dist_eq_norm]
  have hbR : dist b 0 ≤ R+1 := by
    calc
      _ ≤ dist b a + dist a 0 := dist_triangle _ _ _
      _ ≤ R+1 := by
        rw [dist_comm b a,hab]
        have h₁ : dist x y < 1 := hxy.trans_le (min_le_right _ _)
        linarith
  rw [← hp x z, ← hp y z]
  exact hcontrol a (Metric.mem_closedBall.mpr (haR.trans (by linarith)))
    b (Metric.mem_closedBall.mpr hbR) (hab.symm ▸ hxy.trans_le (min_le_left _ _))


theorem unitCellGridLabel_injective (n k : ℕ) :
    Function.Injective (unitCellGridLabel (n := n) (k := k)) := by
  intro z w h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  change ((z i).val : ℤ) = ((w i).val : ℤ) at hi
  exact_mod_cast hi

theorem unitCellGrid_open_pairwise (n k : ℕ) :
    Pairwise (fun z w : unitCellGridIndex n k =>
      Disjoint (dyadicOpenCell k (unitCellGridLabel z)) (dyadicOpenCell k (unitCellGridLabel w))) := by
  intro z w h
  apply (dyadicCell_pairwise k (fun h' => h (unitCellGridLabel_injective n k h'))).mono
    (dyadicOpenCell_subset_cell _ _) (dyadicOpenCell_subset_cell _ _)

def openUnitCell (n : ℕ) : Set (Euclid n) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

theorem unitCellGrid_open_subset_openUnitCell {n k : ℕ} (z : unitCellGridIndex n k) :
    dyadicOpenCell k (unitCellGridLabel z) ⊆ openUnitCell n := by
  intro x hx i
  have h0 : (0 : ℝ) ≤ (((z i).val : ℕ) : ℝ) / dyadicScale k := by positivity
  have h1 : (((z i).val : ℕ) : ℝ) + 1 ≤ (dyadicScale k : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (z i).isLt
  refine ⟨h0.trans_lt ?_, (hx i).2.trans_le ?_⟩
  · simpa [unitCellGridLabel] using (hx i).1
  · rw [div_le_iff₀ (dyadicScale_real_pos k), one_mul]
    simpa [unitCellGridLabel] using h1


theorem openUnitCell_subset_unitCell (n : ℕ) : openUnitCell n ⊆ unitCell n :=
  fun _ hx i => ⟨(hx i).1.le,(hx i).2⟩

theorem dyadicOpenCell_volume_ne_top {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    volume (dyadicOpenCell k z) ≠ ⊤ :=
  ((isBounded_dyadicOpenCell k z).measure_lt_top (μ := volume)).ne


/-- The grid anchor of a point outside every integer translate of an open
coarse cell remains outside every such translate. -/
theorem dyadicApprox_zero_outside_integerTranslates {n : ℕ} {Y : Type*} [Zero Y]
    {k l : ℕ} (hkl : k ≤ l) {z : Fin n → ℤ} {f : Euclid n → Y}
    (hf : ∀ x, (∀ w : Fin n → ℤ, x - integerVector w ∉ dyadicOpenCell k z) → f x = 0)
    {x : Euclid n} (hx : ∀ w : Fin n → ℤ, x - integerVector w ∉ dyadicOpenCell k z) :
    dyadicApprox l f x = 0 := by
  apply hf
  intro w
  rw [← dyadicAnchor_translate]
  exact dyadicAnchor_preserves_exterior hkl (hx w)

theorem exists_simultaneous_dyadic_refinement {n : ℕ} {ι : Type*} [Finite ι]
    {Y : Type*} [PseudoMetricSpace Y] (s : Euclid n → Y)
    (hs : UniformContinuous s) (δ : ℝ) (hδ : 0 < δ)
    (f : ι → Euclid n → ℝ) (hf : ∀ i, UniformContinuous (f i))
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) (k₀ : ℕ) :
    ∃ k ≥ k₀,
      (∀ x y, dyadicIndex k x = dyadicIndex k y → dist (s x) (s y) < δ) ∧
      (∀ i x, |dyadicApprox k (f i) x - f i x| < ε i) := by
  obtain ⟨k₁,h₁⟩ := eventually_atTop.mp (dyadicCell_oscillation hs hδ)
  obtain ⟨k,hk,ha⟩ := dyadicApprox_family f hf ε hε (max k₀ k₁)
  exact ⟨k,(le_max_left _ _).trans hk,h₁ k ((le_max_right _ _).trans hk),fun i x => by
    simpa only [Real.dist_eq] using ha i x⟩

end MO483107

end

/- LocalOscillation.lean -/
section

namespace MO483107

open scoped Topology ENNReal ContDiff BigOperators
open Set MeasureTheory Filter

private noncomputable def periodicSine (t : ℝ) : ℝ := Real.sin (2 * Real.pi * t)

private noncomputable def waveSlope (δ t : ℝ) : ℝ :=
  Real.smoothTransition (periodicSine t / δ) -
    Real.smoothTransition (-(periodicSine t / δ))

private theorem waveSlope_smooth (δ : ℝ) : ContDiff ℝ ∞ (waveSlope δ) := by
  unfold waveSlope periodicSine
  have h : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (2 * Real.pi * t) / δ) := by
    fun_prop
  exact (Real.smoothTransition.contDiff.comp h).sub
    (Real.smoothTransition.contDiff.comp h.neg)

private theorem waveSlope_bound (δ t : ℝ) : |waveSlope δ t| ≤ 1 := by
  rw [abs_le]
  unfold waveSlope
  constructor <;> linarith [
    Real.smoothTransition.nonneg (periodicSine t / δ),
    Real.smoothTransition.le_one (periodicSine t / δ),
    Real.smoothTransition.nonneg (-(periodicSine t / δ)),
    Real.smoothTransition.le_one (-(periodicSine t / δ))]

private theorem waveSlope_bad (δ t : ℝ) (hδ : 0 < δ)
    (h : |waveSlope δ t| ≠ 1) : |periodicSine t| < δ := by
  contrapose! h
  by_cases hsgn : 0 ≤ periodicSine t
  · rw [abs_of_nonneg hsgn] at h
    rw [waveSlope, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 h),
      Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr (div_nonneg hsgn hδ.le))]
    norm_num
  · have hn : periodicSine t ≤ 0 := (lt_of_not_ge hsgn).le
    rw [abs_of_nonpos hn] at h
    rw [waveSlope, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn hδ.le),
      Real.smoothTransition.one_of_one_le (by rw [← neg_div]; exact (one_le_div hδ).2 h)]
    norm_num

private theorem waveSlope_halfPeriod (δ t : ℝ) : waveSlope δ (t + 1/2) = -waveSlope δ t := by
  have hh : periodicSine (t + 1/2) = -periodicSine t := by
    unfold periodicSine
    rw [show 2 * Real.pi * (t + 1/2) = 2 * Real.pi * t + Real.pi by ring, Real.sin_add_pi]
  simp only [waveSlope, hh, neg_div, neg_neg]
  ring

private theorem waveSlope_period (δ : ℝ) : Function.Periodic (waveSlope δ) 1 := by
  intro t
  rw [show t + 1 = (t + 1/2) + 1/2 by ring, waveSlope_halfPeriod, waveSlope_halfPeriod, neg_neg]

private noncomputable def wavePrimitive (δ t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t, waveSlope δ z

private theorem wavePrimitive_deriv (δ : ℝ) (t : ℝ) :
    HasDerivAt (wavePrimitive δ) (waveSlope δ t) t := by
  have hc := (waveSlope_smooth δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem wavePrimitive_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (wavePrimitive δ) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (wavePrimitive_deriv δ t).differentiableAt, ?_⟩
  rw [show deriv (wavePrimitive δ) = waveSlope δ from funext fun t => (wavePrimitive_deriv δ t).deriv]
  exact waveSlope_smooth δ

private theorem wavePrimitive_period (δ : ℝ) :
    Function.Periodic (wavePrimitive δ) 1 := by
  have hc := (waveSlope_smooth δ).continuous
  have hz : wavePrimitive δ 1 = 0 := by
    have h₂ := intervalIntegral.integral_comp_add_right (waveSlope δ) (a := 0) (b := 1/2) (1/2)
    rw [zero_add, show (1/2 : ℝ) + 1/2 = 1 by ring] at h₂
    calc
      wavePrimitive δ 1 = (∫ z in (0 : ℝ)..(1/2), waveSlope δ z) +
          (∫ z in (1/2 : ℝ)..1, waveSlope δ z) :=
        (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1)).symm
      _ = 0 := by
        rw [← h₂]
        simp only [waveSlope_halfPeriod, intervalIntegral.integral_neg, add_neg_cancel]
  intro t
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) 1) (hc.intervalIntegrable 1 (t + 1))
  change wavePrimitive δ 1 + (∫ z in (1 : ℝ)..t + 1, waveSlope δ z) = wavePrimitive δ (t+1) at h
  rw [hz, zero_add] at h
  have hs := intervalIntegral.integral_comp_add_right (waveSlope δ) (a := 0) (b := t) 1
  have ht (x : ℝ) : waveSlope δ (x + 1) = waveSlope δ x := waveSlope_period δ x
  change wavePrimitive δ (t + 1) = ∫ z in (0 : ℝ)..t, waveSlope δ z
  simpa only [ht, zero_add, h] using hs.symm

private theorem wavePrimitive_bound (δ : ℝ) (t : ℝ) : |wavePrimitive δ t| ≤ 1 := by
  have hp := (wavePrimitive_period δ).sub_int_mul_eq ⌊t⌋ (x := t)
  rw [mul_one] at hp
  rw [← hp]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t - ⌊t⌋) (C := 1)
    (fun x _ => (Real.norm_eq_abs _).symm ▸ waveSlope_bound δ x)
  simp only [Real.norm_eq_abs, one_mul, sub_zero] at h
  exact h.trans (by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
    have ht := Int.lt_floor_add_one t
    linarith)

noncomputable def wavePhase {N : ℕ} (i : Fin N) : ℝ := (i.val : ℝ) / (2 * (N : ℝ))

private theorem phase_separation_pos {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    0 < |periodicSine (wavePhase i - wavePhase j)| := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) < N := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < N := by exact_mod_cast j.isLt
  have hi₀ : (0 : ℝ) ≤ i.val := by positivity
  have hj₀ : (0 : ℝ) ≤ j.val := by positivity
  have hne : (i.val : ℝ) ≠ j.val := by exact_mod_cast fun h => hij (Fin.ext h)
  have he : 2 * Real.pi * (wavePhase i - wavePhase j) = Real.pi * ((i.val : ℝ) - j.val) / N := by
    unfold wavePhase
    field_simp
  have h₁ : -Real.pi < Real.pi * ((i.val : ℝ) - j.val) / N := by
    apply (lt_div_iff₀ hN).2
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr (show -(N : ℝ) < (i.val : ℝ) - j.val by linarith))]
  have h₂ : Real.pi * ((i.val : ℝ) - j.val) / N < Real.pi := by
    apply (div_lt_iff₀ hN).2
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr (show (i.val : ℝ) - j.val < (N : ℝ) by linarith))]
  have h₃ : Real.pi * ((i.val : ℝ) - j.val) / N ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_pos.ne' (sub_ne_zero.mpr hne)) hN.ne'
  unfold periodicSine
  rw [he]
  exact abs_pos.mpr ((lt_or_gt_of_ne h₃).elim
    (fun h => (Real.sin_neg_of_neg_of_neg_pi_lt h h₁).ne)
    (fun h => (Real.sin_pos_of_pos_of_lt_pi h h₂).ne'))

private theorem periodicSine_sub_le (u v : ℝ) :
    |periodicSine (u - v)| ≤ |periodicSine u| + |periodicSine v| := by
  unfold periodicSine
  rw [mul_sub, Real.sin_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

private theorem exists_separatedSlope (N : ℕ) (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i j : Fin N), i ≠ j → ∀ t : ℝ,
      ¬ (|waveSlope δ (t + wavePhase i)| ≠ 1 ∧ |waveSlope δ (t + wavePhase j)| ≠ 1) := by
  classical
  let f : Fin N × Fin N → ℝ := fun ij =>
    if ij.1 = ij.2 then 1 else |periodicSine (wavePhase ij.1 - wavePhase ij.2)|
  let S := Finset.univ.image f
  let i₀ : Fin N := ⟨0,hN⟩
  have hn : S.Nonempty := ⟨f (i₀,i₀), Finset.mem_image.mpr ⟨(i₀,i₀), Finset.mem_univ _, rfl⟩⟩
  let m := S.min' hn
  have hm : 0 < m := by
    obtain ⟨⟨i,j⟩, _, h⟩ := Finset.mem_image.mp (S.min'_mem hn)
    change 0 < S.min' hn
    rw [← h]
    dsimp only [f]
    split
    · norm_num
    · exact phase_separation_pos ‹_›
  refine ⟨m/3, by positivity, fun i j hij t h => ?_⟩
  have hl : m ≤ |periodicSine (wavePhase i - wavePhase j)| := by
    apply S.min'_le
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, by simp [f,hij]⟩
  have h₁ := waveSlope_bad _ _ (show 0 < m/3 by positivity) h.1
  have h₂ := waveSlope_bad _ _ (show 0 < m/3 by positivity) h.2
  have h₃ := periodicSine_sub_le (t + wavePhase i) (t + wavePhase j)
  rw [show (t + wavePhase i) - (t + wavePhase j) = wavePhase i - wavePhase j by ring] at h₃
  linarith

/-- A smooth sawtooth with a bounded primitive and mutually exclusive derivative defects
at equally spaced phases. -/
theorem exists_periodic_profile (N : ℕ) (hN : 0 < N) :
    ∃ (φ g : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ Continuous g ∧ Function.Periodic φ 1 ∧
      (∀ t : ℝ, HasDerivAt φ (g t) t) ∧
      (∀ t : ℝ, |φ t| ≤ 1) ∧ (∀ t : ℝ, |g t| ≤ 1) ∧
      ∀ (i j : Fin N), i ≠ j → ∀ t : ℝ,
        ¬ (|g (t + wavePhase i)| ≠ 1 ∧ |g (t + wavePhase j)| ≠ 1) := by
  obtain ⟨δ,_,hseparate⟩ := exists_separatedSlope N hN
  exact ⟨wavePrimitive δ,waveSlope δ,wavePrimitive_smooth δ,
    (waveSlope_smooth δ).continuous,wavePrimitive_period δ,wavePrimitive_deriv δ,
    wavePrimitive_bound δ,waveSlope_bound δ,hseparate⟩


theorem exists_phase_with_small_defect {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {K : Set E} (hK : MeasurableSet K)
    (F : E → ℝ) (hF : Measurable F)
    {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) (hg : Continuous g)
    (hsep : ∀ (i j : Fin N), i ≠ j → ∀ t : ℝ,
      ¬ (|g (t + wavePhase i)| ≠ 1 ∧ |g (t + wavePhase j)| ≠ 1))
    (η : ℝ≥0∞) (hη : μ K ≤ (N : ℝ≥0∞) * η) :
    ∃ i : Fin N, μ {x | x ∈ K ∧ |g (F x + wavePhase i)| ≠ 1} ≤ η := by
  classical
  let A (i : Fin N) : Set E := {x | x ∈ K ∧ |g (F x + wavePhase i)| ≠ 1}
  have hm (i : Fin N) : MeasurableSet (A i) :=
    hK.inter ((continuous_abs.measurable.comp (hg.measurable.comp (hF.add_const _)))
      (measurableSet_singleton (1 : ℝ)).compl)
  have hd : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint A := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hsep i j hij (F x) ⟨hi.2,hj.2⟩
  have hb : (⋃ i ∈ (Finset.univ : Finset (Fin N)), A i) ⊆ K := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hi
    exact hi.1
  have hsum : (∑ i : Fin N, μ (A i)) ≤ (N : ℝ≥0∞) * η := by
    rw [← measure_biUnion_finset hd (fun i _ => hm i)]
    exact (measure_mono hb).trans hη
  have hun : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hN⟩, Finset.mem_univ _⟩
  have hsum' : (∑ i : Fin N, μ (A i)) ≤ ∑ _ : Fin N, η := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  obtain ⟨i, _, hi⟩ := ENNReal.exists_le_of_sum_le hun hsum'
  exact ⟨i, hi⟩


section Localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_waveCutoff [FiniteDimensional ℝ E] {U K : Set E}
    (hU : IsOpen U) (hUbounded : Bornology.IsBounded U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (ψ : E → ℝ) (C : ℝ), ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ U ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      (∀ x, ‖fderiv ℝ ψ x‖ ≤ C) := by
  by_cases hne : K.Nonempty
  · obtain ⟨V,hVo,hKV,hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
    obtain ⟨f,hfV,hfSmooth,hfRange⟩ := hVo.exists_contDiff_support_eq (n := ⊤)
    obtain ⟨k,hk,hmin⟩ := hK.exists_isMinOn hne hfSmooth.continuous.continuousOn
    have hfk : 0 < f k := by
      have hk' : k ∈ Function.support f := hfV ▸ hKV hk
      exact lt_of_le_of_ne (hfRange (mem_range_self k)).1 (Ne.symm hk')
    let ψ : E → ℝ := fun x => Real.smoothTransition (f x / f k)
    have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (hfSmooth.div_const _)
    have hs : tsupport ψ ⊆ closure V := by
      apply closure_mono
      intro x hx
      by_contra hxV
      have hfx : f x = 0 := by
        by_contra hn
        exact hxV (hfV ▸ hn)
      exact hx (by simp [ψ,hfx])
    have hVbounded : Bornology.IsBounded V := hUbounded.subset (subset_closure.trans hVU)
    have hc : HasCompactSupport ψ := hVbounded.isCompact_closure.of_isClosed_subset
      isClosed_closure hs
    have hb : BddAbove (Set.range (fun x => ‖fderiv ℝ ψ x‖)) := by
      apply (hψ.continuous_fderiv (by decide)).norm.bddAbove_range_of_hasCompactSupport
      apply HasCompactSupport.comp_left _ norm_zero
      exact hc.fderiv ℝ
    obtain ⟨C,hC⟩ := hb
    refine ⟨ψ,C,hψ,hs.trans hVU,fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      ?_, fun x => hC (mem_range_self x)⟩
    intro x hx
    exact Real.smoothTransition.one_of_one_le ((one_le_div hfk).2 (hmin hx))
  · refine ⟨0,0,contDiff_const,?_,by simp,fun x hx => (hne ⟨x,hx⟩).elim,by simp⟩
    simpa only [tsupport, Function.support_zero, closure_empty] using (empty_subset U)

private theorem waveCutoff_fderiv_zero {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψrange : ∀ x, ψ x ∈ Icc 0 1) {x : E} (hx : ψ x = 1) :
    fderiv ℝ ψ x = 0 := by
  have hmax : IsLocalMax ψ x := Filter.Eventually.of_forall fun y => hx.symm ▸ (hψrange y).2
  exact hmax.hasFDerivAt_eq_zero ((hψ.differentiable (by decide) x).hasFDerivAt)

private theorem hasFDerivAt_localizedWave (L : E →L[ℝ] ℝ) (ψ : E → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (φ g : ℝ → ℝ) (hφ : ∀ y, HasDerivAt φ (g y) y)
    (m θ : ℝ) (hm : 0 < m) (x : E) :
    HasFDerivAt (fun y => φ (m * L y + θ) * ψ y / m)
      ((ψ x * g (m * L x + θ)) • L + (φ (m * L x + θ) / m) • fderiv ℝ ψ x) x := by
  have ha : HasFDerivAt (fun y => m * L y + θ) (m • L) x :=
    (L.hasFDerivAt.const_mul m).add_const θ
  have hb := (hφ (m * L x + θ)).comp_hasFDerivAt x ha
  have hc := (hb.mul ((hψ.differentiable (by decide) x).hasFDerivAt)).const_mul m⁻¹
  have he : (fun y => φ (m * L y + θ) * ψ y / m) =
      (fun y => m⁻¹ * ((φ ∘ fun y => m * L y + θ) * ψ) y) := by
    funext y
    simp [Function.comp_def, div_eq_mul_inv]
    ring
  have hd : (ψ x * g (m * L x + θ)) • L + (φ (m * L x + θ) / m) • fderiv ℝ ψ x =
      m⁻¹ • ((φ ∘ fun y => m * L y + θ) x • fderiv ℝ ψ x + ψ x • g (m * L x + θ) • m • L) := by
    apply ContinuousLinearMap.ext
    intro y
    simp [div_eq_mul_inv]
    field_simp
    ring
  rw [he, hd]
  exact hc

/-- Localized oscillation in any prescribed covector direction. The derivative is within
the prescribed error of the segment joining the two covectors. It attains an endpoint at
all but the specified measure of the compact interior set. -/
theorem exists_localized_oscillation [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {U K : Set E} (hU : IsOpen U) (hUbounded : Bornology.IsBounded U)
    (hK : IsCompact K) (hKU : K ⊆ U) (L : E →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 0 < N)
    (η : ℝ≥0∞) (hη : μ K ≤ (N : ℝ≥0∞) * η) :
    ∃ u c : (E → ℝ), ContDiff ℝ ∞ u ∧ tsupport u ⊆ U ∧ tsupport c ⊆ U ∧ Continuous c ∧
      (∀ x, |u x| < ε) ∧ (∀ x, |c x| ≤ 1) ∧
      (∀ x, ‖fderiv ℝ u x - c x • L‖ < ε) ∧
      μ {x | x ∈ K ∧ fderiv ℝ u x ≠ L ∧ fderiv ℝ u x ≠ -L} ≤ η := by
  obtain ⟨ψ,C,hψ,hψU,hψrange,hψK,hC⟩ := exists_waveCutoff hU hUbounded hK hKU
  obtain ⟨φ,g,hφ,hg,_,hD,hφb,hgb,hseparate⟩ := exists_periodic_profile N hN
  obtain ⟨m,hm'⟩ := exists_gt (max (1/ε) (C/ε))
  have hm₀ : 1/ε < m := (le_max_left _ _).trans_lt hm'
  have hm₁ : C/ε < m := (le_max_right _ _).trans_lt hm'
  have hm : 0 < m := (one_div_pos.mpr hε).trans hm₀
  have hamp : 1/m < ε :=
    (div_lt_iff₀ hm).2 (by linarith [(div_lt_iff₀ hε).1 hm₀])
  have herr : C/m < ε :=
    (div_lt_iff₀ hm).2 (by linarith [(div_lt_iff₀ hε).1 hm₁])
  have hF : Continuous (fun x => m * L x) := L.continuous.const_mul m
  obtain ⟨i, hi⟩ := exists_phase_with_small_defect μ hK.isClosed.measurableSet
    (fun x => m * L x) hF.measurable hN g hg hseparate η hη
  let A : E → ℝ := fun x => m * L x + wavePhase i
  let u : E → ℝ := fun x => φ (A x) * ψ x / m
  let c : E → ℝ := fun x => ψ x * g (A x)
  have hAsmooth : ContDiff ℝ ∞ A := by dsimp [A]; fun_prop
  have huc : ContDiff ℝ ∞ u := ((hφ.comp hAsmooth).mul hψ).div_const m
  have hus : tsupport u ⊆ tsupport ψ := by
    apply closure_mono
    intro x hx
    by_contra hxψ
    have hzero : ψ x = 0 := not_not.mp hxψ
    exact hx (by simp [u,hzero])
  have hcs : tsupport c ⊆ tsupport ψ := by
    apply closure_mono
    intro x hx
    by_contra hxψ
    have hzero : ψ x = 0 := not_not.mp hxψ
    exact hx (by simp [c,hzero])
  have hD' (x : E) :
      fderiv ℝ u x = c x • L + (φ (A x) / m) • fderiv ℝ ψ x :=
    (hasFDerivAt_localizedWave L ψ hψ φ g hD m (wavePhase i) hm x).fderiv
  have hψabs (x : E) : |ψ x| ≤ 1 := (abs_of_nonneg (hψrange x).1).symm ▸ (hψrange x).2
  refine ⟨u,c,huc,hus.trans hψU,hcs.trans hψU,hψ.continuous.mul (hg.comp hAsmooth.continuous),?_,?_,?_,?_⟩
  · intro x
    dsimp [u]
    rw [abs_div, abs_mul, abs_of_pos hm]
    exact (div_le_div_of_nonneg_right
      (mul_le_one₀ (hφb (A x)) (abs_nonneg _) (hψabs x)) hm.le).trans_lt hamp
  · intro x
    dsimp [c]
    rw [abs_mul]
    exact mul_le_one₀ (hψabs x) (abs_nonneg _) (hgb (A x))
  · intro x
    rw [hD', add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hm]
    calc
      _ ≤ (1 / m) * C :=
        mul_le_mul (div_le_div_of_nonneg_right (hφb (A x)) hm.le) (hC x)
          (norm_nonneg _) (by positivity)
      _ = C/m := by ring
      _ < ε := herr
  · refine (measure_mono ?_).trans hi
    intro x hx
    refine ⟨hx.1, fun h => ?_⟩
    have hc₁ : c x = g (A x) := by simp [c, hψK x hx.1]
    have hd : fderiv ℝ u x = g (A x) • L := by
      rw [hD', hc₁, waveCutoff_fderiv_zero hψ hψrange (hψK x hx.1), smul_zero, add_zero]
    by_cases hsign : 0 ≤ g (A x)
    · have he : g (A x) = 1 := (abs_of_nonneg hsign).symm.trans h
      exact hx.2.1 (by rw [hd,he,one_smul])
    · have he : g (A x) = -1 := by
        have he' := (abs_of_nonpos (le_of_not_ge hsign)).symm.trans h
        exact neg_eq_iff_eq_neg.mp he' 
      exact hx.2.2 (by rw [hd,he]; exact neg_one_smul ℝ L)


/-- A finite-measure open cell admits an arbitrarily small oscillation with a prescribed
absolute bound on the measure where the derivative misses the two endpoints. -/
theorem exists_localized_oscillation_open [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.InnerRegularCompactLTTop μ]
    {U : Set E} (hU : IsOpen U) (hUbounded : Bornology.IsBounded U) (hUfinite : μ U ≠ ⊤)
    (L : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ u c : E → ℝ, ContDiff ℝ ∞ u ∧ tsupport u ⊆ U ∧ tsupport c ⊆ U ∧ Continuous c ∧
      (∀ x, |u x| < ε) ∧ (∀ x, |c x| ≤ 1) ∧
      (∀ x, ‖fderiv ℝ u x - c x • L‖ < ε) ∧
      μ {x | x ∈ U ∧ fderiv ℝ u x ≠ L ∧ fderiv ℝ u x ≠ -L} ≤ η := by
  have hhalf : η / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hη, by norm_num⟩
  obtain ⟨K,hKU,hK,hsmall⟩ := hU.measurableSet.exists_isCompact_sdiff_lt hUfinite hhalf
  obtain ⟨N,hN,hw⟩ := ENNReal.exists_nat_pos_mul_gt hhalf (ne_top_of_le_ne_top hUfinite (measure_mono hKU))
  obtain ⟨u,c,hu,hus,hcs,hct,huε,hc,he,hbad⟩ :=
    exists_localized_oscillation μ hU hUbounded hK hKU L hε hN (η/2) hw.le
  refine ⟨u,c,hu,hus,hcs,hct,huε,hc,he,?_⟩
  calc
    μ {x | x ∈ U ∧ fderiv ℝ u x ≠ L ∧ fderiv ℝ u x ≠ -L} ≤
      μ ({x | x ∈ K ∧ fderiv ℝ u x ≠ L ∧ fderiv ℝ u x ≠ -L} ∪ (U \ K)) := by
      apply measure_mono
      intro x hx
      by_cases hk : x ∈ K
      · exact Or.inl ⟨hk,hx.2⟩
      · exact Or.inr ⟨hx.1,hk⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ η := (add_le_add hbad hsmall.le).trans_eq (ENNReal.add_halves _)

end Localization
end MO483107

end

/- FiniteGlue.lean -/
section

namespace MO483107

open Function Set MeasureTheory
open scoped BigOperators ContDiff ENNReal

section Gluing

variable {ι X Y : Type*} [Fintype ι] [TopologicalSpace X] [AddCommMonoid Y]

/-- A finite family of functions joined by addition. For disjoint supports, the
joined function agrees pointwise with the unique local function at each point. -/
def cellSum (f : ι → X → Y) (x : X) : Y := ∑ i, f i x

theorem cellSum_eq_of_mem {O : ι → Set X}
    (hd : Pairwise fun i j => Disjoint (O i) (O j)) (f : ι → X → Y)
    (hs : ∀ i, tsupport (f i) ⊆ O i) {i : ι} {x : X} (hx : x ∈ O i) :
    cellSum f x = f i x := by
  classical
  unfold cellSum
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.mp (hd (Ne.symm hj)) hx (hs j h)
  · simp

theorem cellSum_eq_zero {O : ι → Set X} (f : ι → X → Y)
    (hs : ∀ i, tsupport (f i) ⊆ O i) {x : X} (hx : x ∉ ⋃ i, O i) :
    cellSum f x = 0 := by
  unfold cellSum
  refine Finset.sum_eq_zero fun i _ => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion_of_mem i (hs i h))

theorem cellSum_tsupport_subset {O : ι → Set X} (f : ι → X → Y)
    (hs : ∀ i, tsupport (f i) ⊆ O i) :
    tsupport (cellSum f) ⊆ ⋃ i, O i := by
  have hcl : IsClosed (⋃ i, tsupport (f i)) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hsub : Function.support (cellSum f) ⊆ ⋃ i, tsupport (f i) := by
    intro x hx
    by_contra hn
    exact hx (cellSum_eq_zero f (fun _ => Subset.rfl) hn)
  exact (closure_minimal hsub hcl).trans (iUnion_mono hs)

theorem cellSum_tsupport_subset_of_subset {O : ι → Set X} {V : Set X}
    (f : ι → X → Y) (hs : ∀ i, tsupport (f i) ⊆ O i) (hOV : ∀ i, O i ⊆ V) :
    tsupport (cellSum f) ⊆ V :=
  (cellSum_tsupport_subset f hs).trans (iUnion_subset hOV)

theorem continuous_cellSum [TopologicalSpace Y] [ContinuousAdd Y]
    {f : ι → X → Y} (hf : ∀ i, Continuous (f i)) : Continuous (cellSum f) :=
  continuous_finsetSum _ fun i _ => hf i

end Gluing

section Derivative

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_cellSum {f : ι → E → F} {r : ℕ∞ω}
    (hf : ∀ i, ContDiff ℝ r (f i)) : ContDiff ℝ r (cellSum f) :=
  ContDiff.sum fun i _ => hf i

theorem fderiv_cellSum {f : ι → E → F} (hf : ∀ i, Differentiable ℝ (f i)) (x : E) :
    fderiv ℝ (cellSum f) x = cellSum (fun i => fderiv ℝ (f i)) x :=
  fderiv_fun_sum fun i _ => hf i x

theorem fderiv_cellSum_eq_of_mem {O : ι → Set E}
    (hd : Pairwise fun i j => Disjoint (O i) (O j)) {f : ι → E → F}
    (hf : ∀ i, Differentiable ℝ (f i)) (hs : ∀ i, tsupport (f i) ⊆ O i)
    {i : ι} {x : E} (hx : x ∈ O i) :
    fderiv ℝ (cellSum f) x = fderiv ℝ (f i) x := by
  rw [fderiv_cellSum hf]
  have hs' (j : ι) : tsupport (fderiv ℝ (f j)) ⊆ O j :=
    (tsupport_fderiv_subset (f := f j) ℝ).trans (hs j)
  exact cellSum_eq_of_mem hd (fun j => fderiv ℝ (f j)) hs' hx

theorem fderiv_cellSum_eq_zero {O : ι → Set E} {f : ι → E → F}
    (hs : ∀ i, tsupport (f i) ⊆ O i) {x : E} (hx : x ∉ ⋃ i, O i) :
    fderiv ℝ (cellSum f) x = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h => hx (cellSum_tsupport_subset f hs h)

end Derivative

section Family

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] in
/-- Choose a local smooth wave and a scalar amplitude on every cell.
Where the specified covector is zero, the local wave is identically zero. -/
theorem exists_local_wave_family (μ : Measure E) [Measure.InnerRegularCompactLTTop μ]
    (O : ι → Set E) (hO : ∀ i, IsOpen (O i)) (hOb : ∀ i, Bornology.IsBounded (O i))
    (hOf : ∀ i, μ (O i) ≠ ⊤) (L : ι → E →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) (η : ι → ℝ≥0∞) (hη : ∀ i, η i ≠ 0) :
    ∃ u c : ι → E → ℝ,
      ∀ i, ContDiff ℝ ∞ (u i) ∧ tsupport (u i) ⊆ O i ∧ tsupport (c i) ⊆ O i ∧
        Continuous (c i) ∧ (∀ x, |u i x| < ε) ∧ (∀ x, |c i x| ≤ 1) ∧
        (∀ x, ‖fderiv ℝ (u i) x - c i x • L i‖ < ε) ∧
        μ {x | x ∈ O i ∧ fderiv ℝ (u i) x ≠ L i ∧ fderiv ℝ (u i) x ≠ -L i} ≤ η i ∧
        (L i = 0 → u i = 0 ∧ c i = 0) := by
  classical
  have h i := exists_localized_oscillation_open μ (hO i) (hOb i) (hOf i)
    (L i) hε (hη i)
  have h' (i : ι) : ∃ u c : E → ℝ,
      ContDiff ℝ ∞ u ∧ tsupport u ⊆ O i ∧ tsupport c ⊆ O i ∧
        Continuous c ∧ (∀ x, |u x| < ε) ∧ (∀ x, |c x| ≤ 1) ∧
        (∀ x, ‖fderiv ℝ u x - c x • L i‖ < ε) ∧
        μ {x | x ∈ O i ∧ fderiv ℝ u x ≠ L i ∧ fderiv ℝ u x ≠ -L i} ≤ η i ∧
        (L i = 0 → u = 0 ∧ c = 0) := by
    by_cases hL : L i = 0
    · refine ⟨0,0,contDiff_const,?_,?_,continuous_const,?_,?_,?_,?_,fun _ => ⟨rfl,rfl⟩⟩
      · simpa only [tsupport, Function.support_zero, closure_empty] using empty_subset (O i)
      · simpa only [tsupport, Function.support_zero, closure_empty] using empty_subset (O i)
      · simpa using hε
      · simp
      · simpa using hε
      · simp [hL]
    · obtain ⟨u,c,hu,hus,hcs,hct,huε,hc,he,hbad⟩ := h i
      exact ⟨u,c,hu,hus,hcs,hct,huε,hc,he,hbad,fun heq => (hL heq).elim⟩
  choose u c huc using h'
  exact ⟨u,c,huc⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_wave_directions {O : ι → Set E} {c : ι → E → ℝ}
    (hc : ∀ i, Continuous (c i)) (hO : ∀ i, tsupport (c i) ⊆ O i)
    (L : ι → E →L[ℝ] ℝ) :
    Continuous (cellSum fun i x => c i x • L i) ∧
      tsupport (cellSum fun i x => c i x • L i) ⊆ ⋃ i, O i := by
  constructor
  · exact continuous_cellSum (fun i => (hc i).smul continuous_const)
  · apply cellSum_tsupport_subset
    intro i
    exact (tsupport_comp_subset (g := fun t : ℝ => t • L i) (zero_smul ℝ (L i)) _).trans (hO i)

end Family
end MO483107

end

/- Periodize.lean -/
section

open Filter Topology Set Function
open scoped BigOperators ContDiff

namespace MO483107

def translateFunction {n : ℕ} (u : Euclid n → ℝ) (z : Fin n → ℤ) :
    Euclid n → ℝ := fun x => u (x - integerVector z)

noncomputable def periodize {n : ℕ} (u : Euclid n → ℝ) (x : Euclid n) : ℝ :=
  ∑ᶠ z : Fin n → ℤ, translateFunction u z x

private theorem integerVector_add {n : ℕ} (z w : Fin n → ℤ) :
    integerVector (z+w) = integerVector z + integerVector w := by
  ext i
  exact Int.cast_add _ _

/-- A compactly supported cell perturbation yields a locally finite family
of lattice translates. The support may approach the faces of the cell. -/
theorem locallyFinite_lattice_support {n : ℕ} {u : Euclid n → ℝ}
    (hu : support u ⊆ unitCell n) :
    LocallyFinite (fun z : Fin n → ℤ => support (translateFunction u z)) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  let lo (i : Fin n) := ⌊x i⌋ - 2
  let hi (i : Fin n) := ⌊x i⌋ + 2
  refine (Set.Finite.pi' (t := fun i => Icc (lo i) (hi i))
    (fun i => finite_Icc _ _)).subset ?_
  intro z hz i
  obtain ⟨y,hy,hball⟩ := hz
  have hycell := hu (show y - integerVector z ∈ support u from hy) i
  change y i - (z i : ℝ) ∈ Ico (0 : ℝ) 1 at hycell
  have hdist : dist (y i) (x i) < 1 :=
    (PiLp.dist_apply_le y x i).trans_lt hball
  rw [Real.dist_eq, abs_lt] at hdist
  have hlo := Int.floor_le (x i)
  have hhi := Int.lt_floor_add_one (x i)
  have hzlo : ((⌊x i⌋ - 2 : ℤ) : ℝ) ≤ (z i : ℝ) := by
    push_cast
    linarith [hdist.1, hycell.2]
  have hzhi : (z i : ℝ) ≤ ((⌊x i⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [hdist.2, hycell.1]
  exact ⟨by exact_mod_cast hzlo, by exact_mod_cast hzhi⟩

theorem continuous_periodize {n : ℕ} {u : Euclid n → ℝ}
    (h : Continuous u) (hu : support u ⊆ unitCell n) :
    Continuous (periodize u) := by
  exact continuous_finsum
    (fun z => h.comp (continuous_id.sub continuous_const))
    (locallyFinite_lattice_support hu)

theorem contDiff_periodize {n : ℕ} {u : Euclid n → ℝ}
    (h : ContDiff ℝ ∞ u) (hu : support u ⊆ unitCell n) :
    ContDiff ℝ ∞ (periodize u) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨I,hI⟩ := finsum_eventually_eq_sum (locallyFinite_lattice_support hu) x
  have hf : ContDiff ℝ ∞ (fun y => ∑ z ∈ I, translateFunction u z y) :=
    ContDiff.sum (fun z _ => h.comp (contDiff_id.sub contDiff_const))
  exact hf.contDiffAt.congr_of_eventuallyEq hI

theorem periodize_periodic {n : ℕ} (u : Euclid n → ℝ) (x : Euclid n) (z : Fin n → ℤ) :
    periodize u (x - integerVector z) = periodize u x := by
  classical
  unfold periodize translateFunction
  simp only [sub_sub, ← integerVector_add]
  exact finsum_comp_equiv (Equiv.addLeft z) (f := fun w => u (x-integerVector w))

private theorem unitCell_translate_unique {n : ℕ} {x : Euclid n}
    (hx : x ∈ unitCell n) {z : Fin n → ℤ}
    (hz : x - integerVector z ∈ unitCell n) : z = 0 := by
  ext i
  have hi := hx i
  have hz' := hz i
  change x i - (z i : ℝ) ∈ Ico (0 : ℝ) 1 at hz'
  change z i = 0
  have hlo : -(1 : ℝ) < (z i : ℝ) := by linarith [hi.1,hz'.2]
  have hhi : (z i : ℝ) < 1 := by linarith [hi.2,hz'.1]
  have h1 : -1 < z i := by exact_mod_cast hlo
  have h2 : z i < 1 := by exact_mod_cast hhi
  omega

theorem periodize_eq_on_cell {n : ℕ} {u : Euclid n → ℝ}
    (hu : support u ⊆ unitCell n) {x : Euclid n} (hx : x ∈ unitCell n) :
    periodize u x = u x := by
  classical
  unfold periodize
  rw [finsum_eq_single _ (0 : Fin n → ℤ)]
  · have hz : integerVector (0 : Fin n → ℤ) = 0 := by
      ext i
      exact Int.cast_zero
    simp [translateFunction, hz]
  · intro z hz
    by_contra hn
    exact hz (unitCell_translate_unique hx (hu hn))

/-- Near each point of the half-open cell, all other translates of a
perturbation supported in the cell vanish. -/
theorem periodize_eventually_eq_on_cell {n : ℕ} {u : Euclid n → ℝ}
    (hu : tsupport u ⊆ unitCell n) {x : Euclid n} (hx : x ∈ unitCell n) :
    periodize u =ᶠ[𝓝 x] u := by
  classical
  have hh : support u ⊆ unitCell n := subset_closure.trans hu
  obtain ⟨I,hI⟩ := (locallyFinite_lattice_support hh).exists_finset_support x
  let J := insert (0 : Fin n → ℤ) I
  have hZero (z : Fin n → ℤ) (hz : z ≠ 0) :
      ∀ᶠ y in 𝓝 x, translateFunction u z y = 0 := by
    have hnot : x - integerVector z ∉ tsupport u :=
      fun hem => hz (unitCell_translate_unique hx (hu hem))
    have hneigh : (tsupport u)ᶜ ∈ 𝓝 (x-integerVector z) :=
      isClosed_closure.isOpen_compl.mem_nhds hnot
    have hC : Continuous (fun y : Euclid n => y - integerVector z) :=
      continuous_id.sub continuous_const
    filter_upwards [hC.continuousAt.preimage_mem_nhds hneigh] with y hy
    exact notMem_support.mp fun h => hy (subset_closure h)
  have he : ∀ᶠ y in 𝓝 x, ∀ z ∈ J, z ≠ 0 → translateFunction u z y = 0 := by
    apply (eventually_all_finset J).2
    intro z _
    by_cases hz : z = 0
    · exact Eventually.of_forall fun _ h => (h hz).elim
    · exact (hZero _ hz).mono fun _ h _ => h
  filter_upwards [hI,he] with y hy hzero
  unfold periodize
  have hsubset : support (fun z : Fin n → ℤ => translateFunction u z y) ⊆ ↑J :=
    hy.trans (Finset.subset_insert _ _)
  rw [finsum_eq_sum_of_support_subset _ hsubset]
  rw [Finset.sum_eq_single_of_mem (0 : Fin n → ℤ) (Finset.mem_insert_self _ _) hzero]
  have hz : integerVector (0 : Fin n → ℤ) = 0 := by
    ext i
    exact Int.cast_zero
  simp [translateFunction,hz]

theorem fderiv_periodize_on_cell {n : ℕ} {u : Euclid n → ℝ}
    (hs : Differentiable ℝ u) (hu : tsupport u ⊆ unitCell n) {x : Euclid n}
    (hx : x ∈ unitCell n) :
    fderiv ℝ (periodize u) x = fderiv ℝ u x :=
  ((hs x).hasFDerivAt.congr_of_eventuallyEq (periodize_eventually_eq_on_cell hu hx)).fderiv

theorem fderiv_of_periodic {n : ℕ} {f : Euclid n → ℝ} (hf : Differentiable ℝ f)
    (hp : ∀ x z, f (x-integerVector z) = f x) (x : Euclid n) (z : Fin n → ℤ) :
    fderiv ℝ f (x-integerVector z) = fderiv ℝ f x := by
  have h := ((hf (x-integerVector z)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const (integerVector z)))
  simp only [ContinuousLinearMap.comp_id] at h
  have h' : HasFDerivAt f (fderiv ℝ f (x-integerVector z)) x :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun y => (hp y z).symm)
  exact h'.fderiv.symm

end MO483107

end

/- GridOscillation.lean -/
section

namespace MO483107

open Function Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal ContDiff

abbrev openGridCell {n k : ℕ} (i : unitCellGridIndex n k) : Set (Euclid n) :=
  dyadicOpenCell k (unitCellGridLabel i)

theorem openGridCell_subset_unitCell {n k : ℕ} (i : unitCellGridIndex n k) :
    openGridCell i ⊆ unitCell n :=
  (unitCellGrid_open_subset_openUnitCell i).trans (openUnitCell_subset_unitCell n)

/-- Periodic versions of the independent local waves on a finite dyadic tiling. -/
structure PeriodicGridOscillation {n k : ℕ}
    (L : unitCellGridIndex n k → Euclid n →L[ℝ] ℝ) (ε : ℝ)
    (η : unitCellGridIndex n k → ℝ≥0∞) where
  u : Euclid n → ℝ
  c : unitCellGridIndex n k → Euclid n → ℝ
  smooth : ContDiff ℝ ∞ u
  periodic : ∀ x z, u (x - integerVector z) = u x
  profile_continuous : ∀ i, Continuous (c i)
  profile_periodic : ∀ i x z, c i (x - integerVector z) = c i x
  amplitude : ∀ x, |u x| < ε
  profile_bound : ∀ i x, |c i x| ≤ 1
  profile_zero_outside : ∀ i x,
    (∀ z : Fin n → ℤ, x - integerVector z ∉ openGridCell i) → c i x = 0
  profile_zero_on_cell : ∀ i x, x ∈ unitCell n → x ∉ openGridCell i → c i x = 0
  derivative_outside_open_cells : ∀ x, x ∈ unitCell n →
    x ∉ ⋃ i : unitCellGridIndex n k, openGridCell i → fderiv ℝ u x = 0
  derivative_approx : ∀ i x, x ∈ openGridCell i →
    ‖fderiv ℝ u x - c i x • L i‖ < ε
  defect : ∀ i, volume {x | x ∈ openGridCell i ∧ fderiv ℝ u x ≠ L i ∧
    fderiv ℝ u x ≠ -L i} ≤ η i
  inactive : ∀ i, L i = 0 → ∀ x ∈ openGridCell i, fderiv ℝ u x = 0

private theorem periodize_zero_without_local_patch {n : ℕ} {f : Euclid n → ℝ}
    (x : Euclid n) (h : ∀ z : Fin n → ℤ, f (x - integerVector z) = 0) : periodize f x = 0 := by
  simp [periodize, translateFunction, h]

theorem exists_periodic_grid_oscillation {n k : ℕ}
    (L : unitCellGridIndex n k → Euclid n →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε)
    (η : unitCellGridIndex n k → ℝ≥0∞) (hη : ∀ i, η i ≠ 0) :
    Nonempty (PeriodicGridOscillation L ε η) := by
  classical
  let O : unitCellGridIndex n k → Set (Euclid n) := openGridCell
  obtain ⟨u,c,h⟩ := exists_local_wave_family volume O
    (fun i => isOpen_dyadicOpenCell k (unitCellGridLabel i))
    (fun i => isBounded_dyadicOpenCell k (unitCellGridLabel i))
    (fun i => dyadicOpenCell_volume_ne_top k (unitCellGridLabel i)) L hε η hη
  have h₀ (i : unitCellGridIndex n k) := (h i).1
  have hs (i : unitCellGridIndex n k) := (h i).2.1
  have hcs (i : unitCellGridIndex n k) := (h i).2.2.1
  have hc (i : unitCellGridIndex n k) := (h i).2.2.2.1
  have hAmp (i : unitCellGridIndex n k) := (h i).2.2.2.2.1
  have hProfile (i : unitCellGridIndex n k) := (h i).2.2.2.2.2.1
  have hApprox (i : unitCellGridIndex n k) := (h i).2.2.2.2.2.2.1
  have hBad (i : unitCellGridIndex n k) := (h i).2.2.2.2.2.2.2.1
  have hInactive (i : unitCellGridIndex n k) := (h i).2.2.2.2.2.2.2.2
  have hdis : Pairwise fun i j => Disjoint (O i) (O j) := unitCellGrid_open_pairwise n k
  let U := cellSum u
  have hU : ContDiff ℝ ∞ U := contDiff_cellSum h₀
  have hUs : tsupport U ⊆ unitCell n :=
    cellSum_tsupport_subset_of_subset u hs (fun i => openGridCell_subset_unitCell i)
  have hUdiff : Differentiable ℝ U := hU.differentiable (by decide)
  have hcs' (i : unitCellGridIndex n k) : support (c i) ⊆ unitCell n :=
    subset_closure.trans ((hcs i).trans (openGridCell_subset_unitCell i))
  have hdEq (i : unitCellGridIndex n k) {x : Euclid n} (hx : x ∈ O i) :
      fderiv ℝ (periodize U) x = fderiv ℝ (u i) x :=
    (fderiv_periodize_on_cell hUdiff hUs (openGridCell_subset_unitCell i hx)).trans
      (fderiv_cellSum_eq_of_mem hdis (fun j => (h₀ j).differentiable (by decide)) hs hx)
  have hcEq (i : unitCellGridIndex n k) {x : Euclid n} (hx : x ∈ unitCell n) :
      periodize (c i) x = c i x := periodize_eq_on_cell (hcs' i) hx
  refine ⟨{
    u := periodize U
    c := fun i => periodize (c i)
    smooth := contDiff_periodize hU (subset_closure.trans hUs)
    periodic := periodize_periodic U
    profile_continuous := fun i => continuous_periodize (hc i) (hcs' i)
    profile_periodic := fun i => periodize_periodic (c i)
    amplitude := ?_
    profile_bound := ?_
    profile_zero_outside := ?_
    profile_zero_on_cell := ?_
    derivative_outside_open_cells := ?_
    derivative_approx := ?_
    defect := ?_
    inactive := ?_ }⟩
  · intro x
    obtain ⟨z,hz⟩ := exists_sub_integerVector_mem_unitCell x
    let y := x - integerVector z
    rw [← periodize_periodic U x z, periodize_eq_on_cell (subset_closure.trans hUs) hz]
    change |cellSum u y| < ε
    by_cases hp : ∃ i, y ∈ O i
    · obtain ⟨i,hi⟩ := hp
      rw [cellSum_eq_of_mem hdis u hs hi]
      exact hAmp i y
    · have hn : y ∉ ⋃ i, O i := fun hy => hp (mem_iUnion.mp hy)
      rw [cellSum_eq_zero u hs hn, abs_zero]
      exact hε
  · intro i x
    obtain ⟨z,hz⟩ := exists_sub_integerVector_mem_unitCell x
    rw [← periodize_periodic (c i) x z, hcEq i hz]
    exact hProfile i _
  · intro i x hx
    exact periodize_zero_without_local_patch x (fun z =>
      image_eq_zero_of_notMem_tsupport fun hz => hx z (hcs i hz))
  · intro i x hx hn
    rw [hcEq i hx]
    exact image_eq_zero_of_notMem_tsupport fun hz => hn (hcs i hz)
  · intro x hx hx'
    rw [fderiv_periodize_on_cell hUdiff hUs hx]
    exact fderiv_cellSum_eq_zero hs hx'
  · intro i x hx
    rw [hdEq i hx, hcEq i (openGridCell_subset_unitCell i hx)]
    exact hApprox i x
  · intro i
    refine (measure_mono ?_).trans (hBad i)
    intro x hx
    exact ⟨hx.1, (hdEq i hx.1) ▸ hx.2⟩
  · intro i hi x hx
    rw [hdEq i hx, (hInactive i hi).1]
    exact fderiv_const_apply _


theorem dyadicAnchor_mem_unitCell {n k : ℕ} {x : Euclid n} (hx : x ∈ unitCell n) :
    dyadicAnchor k (dyadicIndex k x) ∈ unitCell n := by
  obtain ⟨i,hi⟩ := exists_unitCellGridLabel (k := k) hx
  rw [(dyadicCell_mem_index_iff _ _ _).1 hi]
  exact unitCellGridLabel_cell_subset i (dyadicAnchor_mem_cell _ _)

namespace PeriodicGridOscillation

variable {n k : ℕ} {L : unitCellGridIndex n k → Euclid n →L[ℝ] ℝ}
    {ε : ℝ} {η : unitCellGridIndex n k → ℝ≥0∞} (g : PeriodicGridOscillation L ε η)

theorem quantized_profile_bound (l : ℕ) (i : unitCellGridIndex n k) (x : Euclid n) :
    |dyadicApprox l (g.c i) x| ≤ 1 :=
  g.profile_bound i _

theorem quantized_profile_periodic (l : ℕ) (i : unitCellGridIndex n k)
    (x : Euclid n) (z : Fin n → ℤ) :
    dyadicApprox l (g.c i) (x - integerVector z) = dyadicApprox l (g.c i) x :=
  dyadicApprox_translate l (g.profile_periodic i) x z

theorem quantized_profile_zero_on_cell {l : ℕ} (hkl : k ≤ l) (i : unitCellGridIndex n k)
    {x : Euclid n} (hx : x ∈ unitCell n) (hn : x ∉ openGridCell i) :
    dyadicApprox l (g.c i) x = 0 :=
  g.profile_zero_on_cell i _ (dyadicAnchor_mem_unitCell hx) (dyadicAnchor_preserves_exterior hkl hn)

theorem quantized_profile_zero_outside {l : ℕ} (hkl : k ≤ l) (i : unitCellGridIndex n k)
    {x : Euclid n} (hx : ∀ z : Fin n → ℤ, x - integerVector z ∉ openGridCell i) :
    dyadicApprox l (g.c i) x = 0 :=
  dyadicApprox_zero_outside_integerTranslates hkl (g.profile_zero_outside i) hx

theorem exists_profile_refinement (δ : ℝ) (hδ : 0 < δ) :
    ∃ l ≥ k, ∀ i x, |dyadicApprox l (g.c i) x - g.c i x| < δ := by
  obtain ⟨l,hl,h⟩ := dyadicApprox_family g.c
    (fun i => uniformContinuous_of_integerPeriod (g.profile_continuous i) (g.profile_periodic i))
    (fun _ => δ) (fun _ => hδ) k
  exact ⟨l,hl,fun i x => by simpa only [Real.dist_eq] using h i x⟩

end PeriodicGridOscillation
end MO483107

end

/- GradientTracking.lean -/
section

open Filter Topology
open scoped RealInnerProductSpace

namespace MO483107

/-- Summable discrepancies between two sequences of increments transport
Cauchy convergence from the tracked sequence to the actual gradients. -/
theorem cauchy_of_summable_tracking_error {E : Type*} [NormedAddCommGroup E]
    (s σ : ℕ → E) (err : ℕ → ℝ) (hσ : CauchySeq σ) (hsum : Summable err)
    (herr : ∀ k, ‖(s (k+1) - s k) - (σ (k+1) - σ k)‖ ≤ err k) :
    CauchySeq s := by
  have hd : CauchySeq fun k => s k - σ k := by
    apply cauchySeq_of_dist_le_of_summable err _ hsum
    intro n
    rw [dist_comm, dist_eq_norm]
    rw [show s (n+1) - σ (n+1) - (s n - σ n) =
      (s (n+1) - s n) - (σ (n+1) - σ n) by abel]
    exact herr n
  have he := hd.add hσ
  change CauchySeq (fun k => (s k - σ k) + σ k) at he
  simpa only [sub_add_cancel] using he

/-- At least two Euclidean coordinates guarantee a vector of prescribed
positive length orthogonal to any given direction. -/
theorem exists_normed_orthogonal {n : ℕ} (hn : 2 ≤ n) (v : Euclid n)
    (r : ℝ) (hr : 0 < r) :
    ∃ a : Euclid n, ‖a‖ = r ∧ ⟪v,a⟫ = 0 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i,j] at this
  obtain ⟨w,hnz,hw⟩ : ∃ w : Euclid n, w ≠ 0 ∧ ⟪v,w⟫ = 0 := by
    by_cases h : v i = 0 ∧ v j = 0
    · refine ⟨EuclideanSpace.single i 1, ?_, ?_⟩
      · simp
      · simp [EuclideanSpace.inner_single_right,h.1]
    · let w := v j • EuclideanSpace.single i (1 : ℝ) -
        v i • EuclideanSpace.single j (1 : ℝ)
      refine ⟨w,?_,?_⟩
      · intro hz
        have hi : w i = 0 := by rw [hz]; rfl
        have hj : w j = 0 := by rw [hz]; rfl
        apply h
        constructor
        · simpa [w,EuclideanSpace.single_apply,hij,hij.symm] using hj
        · simpa [w,EuclideanSpace.single_apply,hij,hij.symm] using hi
      · simp only [w,inner_sub_right,real_inner_smul_right,EuclideanSpace.inner_single_right,
          RCLike.conj_to_real,mul_one]
        ring
  refine ⟨(r / ‖w‖) • w, ?_, ?_⟩
  · have hNorm : 0 < ‖w‖ := norm_pos_iff.mpr hnz
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hNorm.le), div_mul_cancel₀ _ hNorm.ne']
  · rw [real_inner_smul_right,hw,mul_zero]

end MO483107

end

/- MeasureAggregation.lean -/
section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace MO483107

/-- A covered bad set is accounted for by the large-change event and the
cellwise exceptional sets. The covering is only needed up to a null set. -/
theorem measure_le_large_add_cell_errors {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset ι) (C : ι → Set Ω) (B A : Set Ω) (error : ι → ℝ≥0∞)
    (hcover : μ (B \ (⋃ i ∈ I, C i)) = 0)
    (hfail : ∀ i ∈ I, μ (C i \ A) ≤ error i) :
    μ B ≤ μ A + ∑ i ∈ I, error i := by
  classical
  let U := ⋃ i ∈ I, C i
  let F := ⋃ i ∈ I, C i \ A
  have hsub : B ⊆ A ∪ ((B \ U) ∪ F) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · by_cases hu : x ∈ U
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hu
        obtain ⟨hI,hC⟩ := mem_iUnion.mp hi
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hI,hC,ha⟩⟩))
      · exact Or.inr (Or.inl ⟨hx,hu⟩)
  have hF : μ F ≤ ∑ i ∈ I, error i :=
    (measure_biUnion_finset_le I (fun i => C i \ A)).trans (Finset.sum_le_sum hfail)
  calc
    μ B ≤ μ (A ∪ ((B \ U) ∪ F)) := measure_mono hsub
    _ ≤ μ A + μ ((B \ U) ∪ F) := measure_union_le _ _
    _ ≤ μ A + (μ (B \ U) + μ F) := add_le_add le_rfl (measure_union_le _ _)
    _ ≤ μ A + ∑ i ∈ I, error i := by rw [show μ (B \ U) = 0 from hcover,zero_add]; gcongr

/-- If cell exceptions total at most half of the test threshold, a bad set
above the threshold forces a large-change set above half the threshold. -/
theorem half_lt_measure_large_of_covered_cells {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset ι) (C : ι → Set Ω) (B A : Set Ω)
    (error : ι → ℝ≥0∞) (δ : ℝ≥0∞)
    (hcover : μ (B \ (⋃ i ∈ I, C i)) = 0)
    (hfail : ∀ i ∈ I, μ (C i \ A) ≤ error i)
    (hbudget : ∑ i ∈ I, error i ≤ δ/2)
    (hbad : δ < μ B) :
    δ/2 < μ A := by
  by_contra! h
  have hmass := measure_le_large_add_cell_errors μ I C B A error hcover hfail
  exact (not_lt_of_ge (calc
    μ B ≤ μ A + ∑ i ∈ I, error i := hmass
    _ ≤ δ/2 + δ/2 := add_le_add h hbudget
    _ = δ := ENNReal.add_halves δ)) hbad

/-- The proportional exception budget in pairwise disjoint measurable cells
is bounded by the error fraction times the mass of the surrounding set. -/
theorem cell_error_sum_le_mul_measure {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset ι) (C : ι → Set Ω) (Q : Set Ω) (η : ℝ≥0∞)
    (hdisj : PairwiseDisjoint (↑I : Set ι) C)
    (hmeas : ∀ i ∈ I, MeasurableSet (C i))
    (hsub : ∀ i ∈ I, C i ⊆ Q) :
    ∑ i ∈ I, η * μ (C i) ≤ η * μ Q := by
  rw [← Finset.mul_sum, ← measure_biUnion_finset hdisj hmeas]
  gcongr
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨hI,hC⟩ := mem_iUnion.mp hi
  exact hsub i hI hC

/-- In a unit-mass cell, a per-cell exception fraction of half the test
threshold is sufficient for the large-change conclusion. -/
theorem half_lt_measure_large_of_cell_fraction {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset ι) (C : ι → Set Ω) (Q B A : Set Ω) (δ : ℝ≥0∞)
    (hdisj : PairwiseDisjoint (↑I : Set ι) C)
    (hmeas : ∀ i ∈ I, MeasurableSet (C i))
    (hsub : ∀ i ∈ I, C i ⊆ Q) (hQ : μ Q ≤ 1)
    (hcover : μ (B \ (⋃ i ∈ I, C i)) = 0)
    (hfail : ∀ i ∈ I, μ (C i \ A) ≤ (δ/2) * μ (C i))
    (hbad : δ < μ B) :
    δ/2 < μ A := by
  apply half_lt_measure_large_of_covered_cells μ I C B A (fun i => δ/2 * μ (C i))
    δ hcover hfail _ hbad
  calc
    ∑ i ∈ I, (δ/2) * μ (C i) ≤ (δ/2) * μ Q :=
      cell_error_sum_le_mul_measure μ I C Q (δ/2) hdisj hmeas hsub
    _ ≤ (δ/2) * 1 := by gcongr
    _ = δ/2 := mul_one _

/-- Every cell touched by the bad set is active. The active cells therefore
cover the bad set up to the null remainder of the ambient grid. -/
theorem measure_bad_diff_active_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (all active : Finset ι) (C : ι → Set Ω) (Q B : Set Ω)
    (hB : B ⊆ Q) (hcover : μ (Q \ (⋃ i ∈ all, C i)) = 0)
    (hactive : ∀ i ∈ all, ∀ x ∈ C i, x ∈ B → i ∈ active) :
    μ (B \ (⋃ i ∈ active, C i)) = 0 := by
  apply measure_mono_null _ hcover
  intro x hx
  refine ⟨hB hx.1,?_⟩
  intro hh
  obtain ⟨i,hi⟩ := mem_iUnion.mp hh
  obtain ⟨hI,hC⟩ := mem_iUnion.mp hi
  exact hx.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hactive i hI x hC hx.1,hC⟩⟩)

/-- A positive common error allowance exists for every cell of a finite
grid, and its sum is at most half the test threshold on each subfamily. -/
theorem exists_uniform_cell_budget {ι : Type*} (all : Finset ι) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ η : ℝ≥0∞, η ≠ 0 ∧ ∀ active : Finset ι, active ⊆ all →
      (∑ _ ∈ active, η) ≤ δ/2 := by
  let N : ℕ := all.card + 1
  let η : ℝ≥0∞ := δ / 2 / (N : ℝ≥0∞)
  have hN : (N : ℝ≥0∞) ≠ 0 := by simp [N]
  have hNtop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hhalf : δ/2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hδ, by norm_num⟩
  refine ⟨η,ENNReal.div_ne_zero.mpr ⟨hhalf,hNtop⟩,fun active has => ?_⟩
  calc
    (∑ _ ∈ active, η) = (active.card : ℝ≥0∞) * η := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (N : ℝ≥0∞) * η := by
      gcongr
      exact (Finset.card_le_card has).trans (Nat.le_succ _)
    _ = δ/2 := by rw [mul_comm]; exact ENNReal.div_mul_cancel hN hNtop

end MO483107

end

/- PeriodicBounds.lean -/
section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace MO483107

def closedBox (n : ℕ) (lo hi : ℝ) : Set (Euclid n) :=
  {x | ∀ i, x i ∈ Icc lo hi}

theorem isCompact_closedBox (n : ℕ) (lo hi : ℝ) :
    IsCompact (closedBox n lo hi) := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Icc lo hi
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have he := hK.image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
  convert he using 1
  ext x
  constructor
  · intro hx
    exact ⟨x.ofLp, fun i _ => hx i,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact fun i => hy i trivial

/-- A continuous periodic field with norm pointwise below one has a
uniform bound below one. -/
theorem exists_global_strict_bound {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {D : Euclid n → Y} (hD : Continuous D)
    (hperiodic : ∀ x z, D (x - integerVector z) = D x)
    (hsmall : ∀ x, ‖D x‖ < 1) :
    ∃ L : ℝ≥0, (L : ℝ) < 1 ∧ ∀ x, ‖D x‖₊ ≤ L := by
  have hne : (closedBox n 0 1).Nonempty :=
    ⟨0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨x,hx,hxM⟩ := (isCompact_closedBox n 0 1).exists_isMaxOn hne hD.norm.continuousOn
  refine ⟨‖D x‖₊, hsmall x,fun y => ?_⟩
  obtain ⟨z,hz⟩ := exists_sub_integerVector_mem_unitCell y
  have hy : y-integerVector z ∈ closedBox n 0 1 := fun i => ⟨(hz i).1,(hz i).2.le⟩
  change ‖D y‖ ≤ ‖D x‖
  rw [← hperiodic y z]
  exact hxM hy

end MO483107

end

/- CellVolume.lean -/
section

open MeasureTheory Set
open scoped ENNReal

namespace MO483107

/-- The half-open Euclidean unit cell has volume one. -/
theorem volume_unitCell (n : ℕ) : volume (unitCell n) = 1 := by
  let Q := Set.pi (univ : Set (Fin n)) (fun _ => Ico (0 : ℝ) 1)
  have hQ : MeasurableSet Q := MeasurableSet.pi (Set.to_countable _)
    (fun _ _ => measurableSet_Ico)
  have he : (WithLp.ofLp : Euclid n → Fin n → ℝ) ⁻¹' Q = unitCell n := by
    ext x
    simp [Q,unitCell]
  rw [← he, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hQ.nullMeasurableSet]
  simp only [Q,Real.volume_pi_Ico,sub_zero,ENNReal.ofReal_one,Finset.prod_const_one]

theorem finiteMeasure_restrict_unitCell (n : ℕ) :
    IsFiniteMeasure ((volume : Measure (Euclid n)).restrict (unitCell n)) := by
  constructor
  rw [Measure.restrict_apply_univ, volume_unitCell]
  exact ENNReal.one_lt_top

end MO483107

end

/- ConstructionStep.lean -/
section

open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace ContDiff NNReal ENNReal BigOperators

namespace MO483107

structure SmoothStage (n : ℕ) where
  value : Euclid n → ℝ
  smooth : ContDiff ℝ ∞ value
  periodic : ∀ x z, value (x-integerVector z) = value x
  derivative_lt_one : ∀ x, ‖fderiv ℝ value x‖ < 1
  depth : ℕ
  tracker : Euclid n → Euclid n
  tracker_periodic : ∀ x z, tracker (x-integerVector z) = tracker x
  tracker_on_grid : ∀ x y, dyadicIndex depth x = dyadicIndex depth y → tracker x = tracker y

noncomputable def unitMeasure (n : ℕ) : Measure (Euclid n) :=
  volume.restrict (unitCell n)

open scoped Classical in
/-- A smooth periodic update with prescribed gradient-tracking error.
A large set of deficient gradients forces a large set of exact changes. -/
theorem exists_stage_update {n : ℕ} (hn : 2 ≤ n) (S : SmoothStage n)
    (t : Euclid n → Euclid n) {ε amp err : ℝ}
    (hε : 0 < ε) (hamp : 0 < amp) (herr : 0 < err)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ T : SmoothStage n,
      (∀ x, ‖T.value x-S.value x‖ ≤ amp) ∧
      (∀ x, ‖fderiv ℝ T.value x-fderiv ℝ S.value x‖ ≤ ε) ∧
      (∀ x, ‖(fderiv ℝ T.value x-fderiv ℝ S.value x) -
        innerSL ℝ (T.tracker x-S.tracker x)‖ ≤ err) ∧
      (∀ x, ⟪t (S.tracker x),T.tracker x-S.tracker x⟫ = 0) ∧
      (δ < unitMeasure n {x | ‖fderiv ℝ S.value x‖ < 1-ε} →
        δ/2 < unitMeasure n {x | ε/4 ≤ dist (fderiv ℝ T.value x) (fderiv ℝ S.value x)}) := by
  let D := fderiv ℝ S.value
  have hSdiff : Differentiable ℝ S.value := S.smooth.differentiable (by simp)
  have hDcon : Continuous D := S.smooth.continuous_fderiv (by simp)
  have hDperiod := fderiv_of_periodic hSdiff S.periodic
  have hDunif := uniformContinuous_of_integerPeriod hDcon hDperiod
  obtain ⟨k,hk,hosc⟩ := ((eventually_ge_atTop S.depth).and
    (dyadicCell_oscillation hDunif (show 0 < ε/4 by positivity))).exists
  let ι := unitCellGridIndex n k
  let anchor (i : ι) := dyadicAnchor k (unitCellGridLabel i)
  let active (i : ι) : Prop := ‖D (anchor i)‖ < 1 - 3*ε/4
  have hchoose (i : ι) : ∃ a : Euclid n,
      (active i → ‖a‖ = ε/4) ∧ (¬active i → a = 0) ∧
        ⟪t (S.tracker (anchor i)),a⟫ = 0 := by
    by_cases hi : active i
    · obtain ⟨a,ha,ho⟩ := exists_normed_orthogonal hn (t (S.tracker (anchor i))) (ε/4) (by positivity)
      exact ⟨a,fun _ => ha,fun hh => (hh hi).elim,ho⟩
    · exact ⟨0, fun hh => (hi hh).elim,fun _ => rfl,inner_zero_right _⟩
  choose a ha using hchoose
  let L (i : ι) := innerSL ℝ (a i)
  let tol := min amp (min (ε/4) (err/2))
  have htol : 0 < tol := lt_min hamp (lt_min (by positivity) (by positivity))
  have htAmp : tol ≤ amp := min_le_left _ _
  have htWidth : tol ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have htErr : tol ≤ err/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η,hη,hBudget⟩ := exists_uniform_cell_budget (Finset.univ : Finset ι) hδ
  obtain ⟨W⟩ := exists_periodic_grid_oscillation L htol (fun _ => η) (fun _ => hη)
  let v : Euclid n → Euclid n := cellSum (fun i x => W.c i x • a i)
  have hvC : Continuous v := continuous_cellSum (fun i => (W.profile_continuous i).smul continuous_const)
  have hvP (x : Euclid n) (z : Fin n → ℤ) : v (x-integerVector z) = v x := by
    simp [v,cellSum,W.profile_periodic]
  have hlocalV (i : ι) {x : Euclid n} (hx : x ∈ openGridCell i) :
      v x = W.c i x • a i := by
    classical
    unfold v cellSum
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      have hxQ := (unitCellGrid_open_subset_openUnitCell i).trans (openUnitCell_subset_unitCell n) hx
      have hxnot : x ∉ openGridCell j :=
        fun hy => Set.disjoint_left.mp (unitCellGrid_open_pairwise n k (Ne.symm hj)) hx hy
      change W.c j x • a j = 0
      rw [W.profile_zero_on_cell j x hxQ hxnot,zero_smul]
    · simp
  have hzeroV {x : Euclid n} (hx : x ∈ unitCell n)
      (hnot : x ∉ ⋃ i : ι, openGridCell i) : v x = 0 := by
    unfold v cellSum
    apply Finset.sum_eq_zero
    intro i _
    change W.c i x • a i = 0
    rw [W.profile_zero_on_cell i x hx (fun h => hnot (mem_iUnion_of_mem i h)),zero_smul]
  have hsAtAnchor {i : ι} {x : Euclid n} (hx : x ∈ openGridCell i) :
      S.tracker x = S.tracker (anchor i) := by
    apply S.tracker_on_grid
    apply dyadicIndex_refines hk
    exact ((dyadicCell_mem_index_iff _ _ _).mp
      (dyadicOpenCell_subset_cell k (unitCellGridLabel i) hx)).trans
      (dyadicIndex_anchor k (unitCellGridLabel i)).symm
  have hoscAnchor {i : ι} {x : Euclid n} (hx : x ∈ openGridCell i) :
      ‖D x-D (anchor i)‖ < ε/4 := by
    rw [← dist_eq_norm]
    exact hosc _ _ (((dyadicCell_mem_index_iff _ _ _).mp
      (dyadicOpenCell_subset_cell k (unitCellGridLabel i) hx)).trans
      (dyadicIndex_anchor k (unitCellGridLabel i)).symm)
  have hnormL (i : ι) : ‖a i‖ ≤ ε/4 := by
    by_cases hi : active i
    · exact (ha i).1 hi |>.le
    · rw [(ha i).2.1 hi,norm_zero]
      positivity
  have hvLocal (x : Euclid n) (hx : x ∈ unitCell n) :
      ‖v x‖ ≤ ε/4 ∧
      ‖fderiv ℝ W.u x - innerSL ℝ (v x)‖ ≤ tol ∧
      ⟪t (S.tracker x),v x⟫ = 0 := by
    by_cases hmem : x ∈ ⋃ i : ι, openGridCell i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
      rw [hlocalV i hi,hsAtAnchor hi,real_inner_smul_right,(ha i).2.2,mul_zero]
      refine ⟨?_,?_,rfl⟩
      · rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul (W.profile_bound i x) (hnormL i) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · rw [map_smul]
        exact (W.derivative_approx i x hi).le
    · rw [hzeroV hx hmem,W.derivative_outside_open_cells x hx hmem, map_zero,sub_zero,
        norm_zero,inner_zero_right]
      exact ⟨by positivity,by simpa only [norm_zero] using htol.le,rfl⟩
  have hvGlobal (x : Euclid n) :
      ‖v x‖ ≤ ε/4 ∧
      ‖fderiv ℝ W.u x - innerSL ℝ (v x)‖ ≤ tol ∧
      ⟪t (S.tracker x),v x⟫ = 0 := by
    obtain ⟨z,hz⟩ := exists_sub_integerVector_mem_unitCell x
    simpa only [hvP,S.tracker_periodic,fderiv_of_periodic
      (W.smooth.differentiable (by simp)) W.periodic] using hvLocal _ hz
  have hWdiff : Differentiable ℝ W.u := W.smooth.differentiable (by simp)
  have hWder (x : Euclid n) : ‖fderiv ℝ W.u x‖ ≤ ε/2 := by
    have he := norm_sub_le (fderiv ℝ W.u x-innerSL ℝ (v x)) (-innerSL ℝ (v x))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,innerSL_apply_norm] at he
    exact he.trans (by linarith [(hvGlobal x).1,(hvGlobal x).2.1,htWidth])
  have hnorm (x : Euclid n) : ‖D x + fderiv ℝ W.u x‖ < 1 := by
    obtain ⟨z,hz⟩ := exists_sub_integerVector_mem_unitCell x
    have hd : D (x - integerVector z) = D x := hDperiod x z
    rw [← hd, ← fderiv_of_periodic hWdiff W.periodic x z]
    let y := x - integerVector z
    change ‖D y + fderiv ℝ W.u y‖ < 1
    by_cases hy : y ∈ ⋃ i : ι, openGridCell i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      by_cases hact : active i
      · have htri := norm_sub_le (D y-D (anchor i)) (-D (anchor i))
        rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at htri
        have hsmall : ‖D y‖ < 1 - ε/2 := by
          change ‖D (anchor i)‖ < 1 - 3 * ε / 4 at hact
          linarith [hoscAnchor hi, hact]
        exact (norm_add_le _ _).trans_lt (by linarith [hsmall,hWder y])
      · have hL : L i = 0 := by
          change innerSL ℝ (a i) = 0
          rw [(ha i).2.1 hact,map_zero]
        rw [W.inactive i hL y hi,add_zero]
        exact S.derivative_lt_one y
    · rw [W.derivative_outside_open_cells y hz hy,add_zero]
      exact S.derivative_lt_one y
  have hvU := uniformContinuous_of_integerPeriod hvC hvP
  obtain ⟨l,hl,hclose⟩ := ((eventually_ge_atTop k).and
    (dyadicCell_oscillation hvU (show 0 < err/2 by positivity))).exists
  let p := dyadicApprox l v
  have hp (x : Euclid n) : ‖p x-v x‖ ≤ err/2 :=
    (by rw [← dist_eq_norm]; exact (hclose _ _ (dyadicIndex_anchor l (dyadicIndex l x))).le)
  let T : SmoothStage n :=
    { value := fun x => S.value x+W.u x
      smooth := S.smooth.add W.smooth
      periodic := fun x z => by rw [S.periodic,W.periodic]
      derivative_lt_one := fun x => by rw [fderiv_fun_add (hSdiff x) (hWdiff x)]; exact hnorm x
      depth := l
      tracker := fun x => S.tracker x+p x
      tracker_periodic := by intro x z; simp [p,S.tracker_periodic,dyadicApprox_translate l hvP]
      tracker_on_grid := by
        intro x y he
        change S.tracker x + p x = S.tracker y + p y
        rw [S.tracker_on_grid x y (dyadicIndex_refines (hk.trans hl) he)]
        exact congrArg (S.tracker y + ·) (by dsimp [p,dyadicApprox]; rw [he]) }
  have hTD (x : Euclid n) : fderiv ℝ T.value x - D x = fderiv ℝ W.u x := by
    dsimp [T,D]
    rw [fderiv_fun_add (hSdiff x) (hWdiff x), add_sub_cancel_left]
  have hTσ (x : Euclid n) : T.tracker x - S.tracker x = p x :=
    add_sub_cancel_left _ _
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · intro x
    change ‖S.value x + W.u x - S.value x‖ ≤ amp
    rw [add_sub_cancel_left,Real.norm_eq_abs]
    exact (W.amplitude x).le.trans htAmp
  · intro x
    rw [hTD]
    exact (hWder x).trans (by linarith)
  · intro x
    rw [hTD,hTσ]
    have htriangle := norm_add_le (fderiv ℝ W.u x-innerSL ℝ (v x)) (innerSL ℝ (v x-p x))
    have heq := map_sub (innerSL ℝ : Euclid n →L[ℝ] (Euclid n →L[ℝ] ℝ)) (v x) (p x)
    conv at htriangle => lhs; rw [heq,sub_add_sub_cancel]
    rw [innerSL_apply_norm] at htriangle
    exact htriangle.trans (by linarith [(hvGlobal x).2.1,htErr, hp x, norm_sub_rev (v x) (p x)])
  · intro x
    rw [hTσ]
    let y := dyadicAnchor l (dyadicIndex l x)
    have hh : S.tracker y = S.tracker x :=
      S.tracker_on_grid y x (dyadicIndex_refines (hk.trans hl) (dyadicIndex_anchor l (dyadicIndex l x)))
    change ⟪t (S.tracker x),v y⟫ = 0
    rw [← hh]
    exact (hvGlobal y).2.2
  · intro hbad
    let C (i : ι) := openGridCell i
    let goodCells : Finset ι := Finset.univ.filter active
    let B : Set (Euclid n) := {x | ‖D x‖ < 1-ε} ∩ unitCell n
    let A : Set (Euclid n) := {x | ε/4 ≤ dist (fderiv ℝ T.value x) (D x)}
    have hcover : unitMeasure n (unitCell n \ ⋃ i ∈ (Finset.univ : Finset ι), C i) = 0 := by
      have hvol : volume (unitCell n \ ⋃ i : ι, C i) = 0 := by
        apply compl_mem_ae_iff.mp
        filter_upwards [unitCellGrid_open_partition_ae n k] with x hx
        exact fun hn => hn.2 (hx hn.1)
      have hsub : unitMeasure n ≤ volume := Measure.restrict_le_self
      simpa only [Finset.mem_univ,iUnion_true] using
        (le_antisymm (hvol ▸ hsub (unitCell n \ ⋃ i : ι, C i)) bot_le :
          unitMeasure n (unitCell n \ ⋃ i : ι, C i) = 0)
    have hactive (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) (x : Euclid n)
        (hx : x ∈ C i) (hxB : x ∈ B) : i ∈ goodCells := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have htri := norm_sub_le (D (anchor i)-D x) (-D x)
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_sub_rev] at htri
      change ‖D (anchor i)‖ < 1 - 3 * ε / 4
      have hb : ‖D x‖ < 1 - ε := hxB.1
      exact htri.trans_lt (by linarith [hoscAnchor hx,hb])
    have hcoverB := measure_bad_diff_active_eq_zero (unitMeasure n) Finset.univ goodCells
      C (unitCell n) B (inter_subset_right) hcover hactive
    have hfail (i : ι) (hi : i ∈ goodCells) : unitMeasure n (C i \ A) ≤ η := by
      have hs : C i \ A ⊆ {x | x ∈ C i ∧ fderiv ℝ W.u x ≠ L i ∧ fderiv ℝ W.u x ≠ -L i} := by
        intro x hx
        have hlen : ‖L i‖ = ε/4 := (innerSL_apply_norm ℝ (a i)).trans
          ((ha i).1 (Finset.mem_filter.mp hi).2)
        refine ⟨hx.1,?_,?_⟩ <;> intro he <;> apply hx.2 <;>
          change ε/4 ≤ dist (fderiv ℝ T.value x) (D x) <;>
          rw [dist_eq_norm,hTD,he] <;> simp [hlen]
      exact ((Measure.restrict_le_self (s := unitCell n)) _).trans
        ((measure_mono hs).trans (W.defect i))
    have hbadB : δ < unitMeasure n B := by
      dsimp only [unitMeasure,B] at hbad ⊢
      rw [Measure.restrict_apply' (measurableSet_unitCell n)] at hbad ⊢
      simpa only [inter_assoc,inter_self] using hbad
    exact half_lt_measure_large_of_covered_cells (unitMeasure n) goodCells C B A
      (fun _ => η) δ hcoverB hfail (hBudget _ (Finset.subset_univ _)) hbadB

end MO483107

end

/- DerivativeLimit.lean -/
section

open Filter Set Asymptotics
open scoped Topology

namespace MO483107

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem find_adjacent_scales {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) {N : ℕ} (hsmall : d < a N) :
    ∃ n ≥ N, a (n+1) ≤ d ∧ d < a n := by
  have hf : ∀ᶠ k in atTop, a k < d := ha (Iio_mem_nhds hd)
  have he : ∃ k, N ≤ k ∧ a k ≤ d :=
    ((eventually_ge_atTop N).and (hf.mono fun _ h => h.le)).exists
  let k := Nat.find he
  have hk : N ≤ k ∧ a k ≤ d := Nat.find_spec he
  have hlt : N < k := by
    by_contra! hn
    have hkN : k = N := le_antisymm hn hk.1
    rw [hkN] at hk
    exact (not_le_of_gt hsmall) hk.2
  have hkone : k-1+1 = k := by omega
  have hkn : N ≤ k-1 := by omega
  refine ⟨k-1,hkn,by simpa [hkone] using hk.2,?_⟩
  by_contra! h
  have hk' := Nat.find_min' he ⟨hkn,h⟩
  change k ≤ k-1 at hk'
  omega

private theorem taylor_bound_ball (F : X → Y) (D : X → X →L[ℝ] Y)
    (hF : ∀ z, HasFDerivAt F (D z) z) {x y : X} {r ε : ℝ}
    (hxy : ‖y-x‖ < r) (hD : ∀ z, ‖z-x‖ < r → ‖D z-D x‖ ≤ ε) :
    ‖F y-F x-D x (y-x)‖ ≤ ε*‖y-x‖ := by
  let g := fun z => F z-D x z
  have h := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := fun z => D z - D x)
    (fun z _ => ((hF z).sub (D x).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz => hD z (by simpa only [Metric.mem_ball, dist_eq_norm] using hz))
    (Metric.mem_ball_self ((norm_nonneg _).trans_lt hxy))
    (by simpa only [Metric.mem_ball, dist_eq_norm] using hxy)
  have he : g y-g x = F y-F x-D x (y-x) := by
    dsimp [g]
    rw [(D x).map_sub]
    abel
  rwa [he] at h

private theorem difference_bound (F H : X → Y) (D E : X → X →L[ℝ] Y)
    (hF : ∀ z, HasFDerivAt F (D z) z) (hH : ∀ z, HasFDerivAt H (E z) z)
    {b : ℝ} (hb : ∀ z, ‖D z - E z‖ ≤ b) (x y : X) :
    ‖(F y-H y)-(F x-H x)‖ ≤ b*‖y-x‖ :=
  (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => F z-H z) (f' := fun z => D z-E z)
    (fun z _ => ((hF z).sub (hH z)).hasFDerivWithinAt)
    (fun z _ => hb z) (mem_univ x) (mem_univ y)

/-- Differentiability criterion with two auxiliary increments at each scale.
The amplitudes start at the increment from `F n` to `F (n+1)`. -/
theorem hasFDerivAt_of_scaled_approximations
    (F : ℕ → X → Y) (D : ℕ → X → X →L[ℝ] Y) (f : X → Y) (Dlim : X → X →L[ℝ] Y)
    (a b c : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hR : Tendsto (fun n => a (n+1)/a n) atTop (𝓝 0))
    (hb0 : Tendsto b atTop (𝓝 0)) (hc0 : Tendsto c atTop (𝓝 0))
    (hF : ∀ n x, HasFDerivAt (F n) (D n x) x)
    (hIncD : ∀ n x, ‖D (n+1) x - D n x‖ ≤ b n)
    (hOsc : ∀ n x y, ‖y-x‖ < a n → ‖D n y - D n x‖ ≤ c n)
    (hTail : ∀ n x, ‖f x - F n x‖ ≤ 2*a n)
    (hDlim : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (Dlim x))) :
    ∀ x, HasFDerivAt f (Dlim x) x := by
  intro x
  have hshift := tendsto_add_atTop_nat 1
  have hG : Tendsto (fun n => ‖D n x - Dlim x‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hDlim x).sub (tendsto_const_nhds (x := Dlim x))).norm
  have hRs : Tendsto (fun n => a (n+2)/a (n+1)) atTop (𝓝 0) := hR.comp hshift
  have hBs : Tendsto (fun n => b (n+1)) atTop (𝓝 0) := hb0.comp hshift
  have hTotal : Tendsto (fun n => c n + b n + b (n+1) +
      4*(a (n+2)/a (n+1)) + ‖D n x - Dlim x‖) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((((hc0.add hb0).add hBs).add (hRs.const_mul 4)).add hG)
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hTotal (Iio_mem_nhds hε))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨a N, ha N, ?_⟩
  intro y hy
  have hsmall : ‖y-x‖ < a N := by simpa only [dist_eq_norm] using hy
  by_cases heq : y = x
  · simp [heq]
  have hd : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  obtain ⟨n,hn,hdlow,hdhigh⟩ := find_adjacent_scales ha0 hd hsmall
  have h0 := taylor_bound_ball (F n) (D n) (hF n) hdhigh (fun z hz => hOsc n x z hz)
  have h1 := difference_bound (F (n+1)) (F n) (D (n+1)) (D n) (hF (n+1)) (hF n)
    (hIncD n) x y
  have h2 := difference_bound (F (n+2)) (F (n+1)) (D (n+2)) (D (n+1))
    (hF (n+2)) (hF (n+1)) (hIncD (n+1)) x y
  have ht : ‖(f y-F (n+2) y)-(f x-F (n+2) x)‖ ≤ 4*a (n+2) :=
    (norm_sub_le _ _).trans (by linarith [hTail (n+2) y,hTail (n+2) x])
  have hT : 4*a (n+2) ≤ (4*(a (n+2)/a (n+1)))*‖y-x‖ := by
    calc
      4*a (n+2) = (4*(a (n+2)/a (n+1)))*a (n+1) := by
        rw [mul_assoc, div_mul_cancel₀ _ (ha _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hdlow
        (mul_nonneg (by norm_num) (div_nonneg (ha _).le (ha _).le))
  have hv := (D n x-Dlim x).le_opNorm (y-x)
  let q0 := F n y-F n x-D n x (y-x)
  let q1 := (F (n+1) y-F n y)-(F (n+1) x-F n x)
  let q2 := (F (n+2) y-F (n+1) y)-(F (n+2) x-F (n+1) x)
  let q3 := (f y-F (n+2) y)-(f x-F (n+2) x)
  let q4 := (D n x-Dlim x) (y-x)
  have he : f y-f x-Dlim x (y-x) = q0+q1+q2+q3+q4 := by
    dsimp [q0,q1,q2,q3,q4]
    rw [sub_apply]
    abel
  rw [he]
  calc
    ‖q0+q1+q2+q3+q4‖ ≤ ‖q0‖+‖q1‖+‖q2‖+‖q3‖+‖q4‖ := by
      apply (norm_add_le _ _).trans
      gcongr
      apply (norm_add_le _ _).trans
      gcongr
      apply (norm_add_le _ _).trans
      gcongr
      exact norm_add_le _ _
    _ ≤ c n*‖y-x‖+b n*‖y-x‖+b (n+1)*‖y-x‖+
        (4*(a (n+2)/a (n+1)))*‖y-x‖+‖D n x-Dlim x‖*‖y-x‖ := by
      exact add_le_add (add_le_add (add_le_add (add_le_add h0 h1) h2) (ht.trans hT)) hv
    _ = (c n+b n+b (n+1)+4*(a (n+2)/a (n+1))+‖D n x-Dlim x‖)*‖y-x‖ := by ring
    _ ≤ ε*‖y-x‖ := mul_le_mul_of_nonneg_right (le_of_lt (hN n hn)) (norm_nonneg _)

/-- An amplitude sequence bounded by geometric decrease tends to zero. -/
theorem tendsto_amplitude_of_geometric_decrease (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hHalf : ∀ n, a (n+1) ≤ a n / 2) : Tendsto a atTop (𝓝 0) := by
  have hBound (n : ℕ) : a n ≤ a 0 * (1/2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      linarith [hHalf n]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1)).const_mul (a 0)) ha hBound

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Uniform limit of functions with geometrically decreasing increments. -/
theorem exists_uniform_limit_of_geometric_increments [CompleteSpace Y]
    (F : ℕ → X → Y) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hHalf : ∀ n, a (n+1) ≤ a n / 2)
    (hInc : ∀ n x, ‖F (n+1) x - F n x‖ ≤ a n) :
    ∃ f : X → Y, (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ∀ n x, ‖f x - F n x‖ ≤ 2*a n := by
  have ha0 := tendsto_amplitude_of_geometric_decrease a ha hHalf
  have hTel (x : X) {n m : ℕ} (h : n ≤ m) : ‖F m x - F n x‖ ≤ 2*(a n-a m) := by
    induction m,h using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [show F (m+1) x-F n x = (F (m+1) x-F m x)+(F m x-F n x) by abel]
      exact (norm_add_le _ _).trans (by linarith [hInc m x,hHalf m])
  have hlim (x : X) : ∃ y : Y, Tendsto (fun n => F n x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ha0 (Iio_mem_nhds (show 0 < ε/4 by positivity)))
    have hAN : a N < ε/4 := hN N le_rfl
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [dist_eq_norm, show F m x-F n x = (F m x-F N x)-(F n x-F N x) by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith [hTel x hm,hTel x hn,ha m,ha n,hAN])
  choose f hf using hlim
  refine ⟨f,hf,fun n x => ?_⟩
  apply le_of_tendsto (((hf x).sub tendsto_const_nhds).norm)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (hTel x hm).trans (by linarith [ha m])

/-- The geometric limit is differentiable when the derivative increments and
local oscillations tend to zero and the amplitudes decrease at the displayed
rate. -/
theorem exists_differentiable_limit_of_scaled_increments [CompleteSpace Y]
    (F : ℕ → X → Y) (D : ℕ → X → X →L[ℝ] Y) (Dlim : X → X →L[ℝ] Y)
    (a b c : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hFast : ∀ n, a (n+1) ≤ a n / ((n+2 : ℕ) : ℝ))
    (hb0 : Tendsto b atTop (𝓝 0)) (hc0 : Tendsto c atTop (𝓝 0))
    (hInc : ∀ n x, ‖F (n+1) x - F n x‖ ≤ a n)
    (hF : ∀ n x, HasFDerivAt (F n) (D n x) x)
    (hIncD : ∀ n x, ‖D (n+1) x - D n x‖ ≤ b n)
    (hOsc : ∀ n x y, ‖y-x‖ < a n → ‖D n y - D n x‖ ≤ c n)
    (hDlim : ∀ x, Tendsto (fun n => D n x) atTop (𝓝 (Dlim x))) :
    ∃ f : X → Y, (∀ x, HasFDerivAt f (Dlim x) x) ∧
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ∀ n x, ‖f x - F n x‖ ≤ 2*a n := by
  have hHalf (n : ℕ) : a (n+1) ≤ a n/2 :=
    (hFast n).trans (div_le_div_of_nonneg_left (ha n).le (by norm_num)
      (by exact_mod_cast (by omega : 2 ≤ n+2)))
  have hR : Tendsto (fun n => a (n+1)/a n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2))
    · exact fun n => div_nonneg (ha _).le (ha _).le
    · intro n
      apply (div_le_iff₀ (ha n)).2
      change a (n+1) ≤ (1 / ((n+2 : ℕ) : ℝ)) * a n
      simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hFast n
  obtain ⟨f,hf,ht⟩ := exists_uniform_limit_of_geometric_increments F a (fun n => (ha n).le) hHalf hInc
  have ha0 := tendsto_amplitude_of_geometric_decrease a (fun n => (ha n).le) hHalf
  exact ⟨f, hasFDerivAt_of_scaled_approximations F D f Dlim a b c ha ha0 hR hb0 hc0 hF hIncD hOsc ht hDlim,
    hf,ht⟩

end MO483107

end

/- Saturation.lean -/
section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace MO483107

/-- If a subsequence approaches the unit sphere off exceptional sets with
summable measures, its pointwise limit has norm one almost everywhere. -/
theorem ae_norm_eq_one_of_summable_deficiency {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (s : ℕ → X → E) (g : X → E)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hconv : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (g x)))
    (hupper : ∀ x n, ‖s n x‖ ≤ 1)
    (hsum : (∑' n, μ {x | ‖s n x‖ < 1 - ε n}) ≠ ∞) :
    ∀ᵐ x ∂μ, ‖g x‖ = 1 := by
  filter_upwards [ae_eventually_notMem hsum] with x hx
  have hlim := (hconv x).norm
  have h₁ : Tendsto (fun n => (1 : ℝ) - ε n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hε
  exact le_antisymm
    (le_of_tendsto hlim (Eventually.of_forall (hupper x)))
    (le_of_tendsto_of_tendsto h₁ hlim (hx.mono fun _ hn => le_of_not_gt hn))

/-- On a finite measure space, a pointwise convergent sequence cannot
keep making increments of uniform size on sets of uniformly positive measure. -/
theorem measure_large_steps_tendsto_zero {X E : Type*} [MeasurableSpace X]
    [PseudoMetricSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] (s : ℕ → X → E) (g : X → E)
    (hm : ∀ n, Measurable (fun x => dist (s (n+1) x) (s n x)))
    (hconv : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (g x)))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => μ {x | a ≤ dist (s (n+1) x) (s n x)}) atTop (𝓝 0) := by
  let step : ℕ → X → ℝ := fun n x => dist (s (n+1) x) (s n x)
  have hstep : ∀ x, Tendsto (fun n => step n x) atTop (𝓝 0) := by
    intro x
    have ht := ((hconv x).comp (tendsto_add_atTop_nat 1)).dist (hconv x)
    simpa only [step, Function.comp_def, dist_self] using ht
  have hμ : TendstoInMeasure μ step atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae_of_measurable_edist
      (fun n => (hm n).edist measurable_const)
      (Eventually.of_forall hstep)
  have he := hμ (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha)
  convert he using 2 with n
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, step, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ dist (s (n+1) x) (s n x) from dist_nonneg)).symm

/-- An epoch ends if every unsuccessful step must make a uniform change
on a uniformly positive measure set. -/
theorem exists_successful_epoch {X E : Type*} [MeasurableSpace X]
    [PseudoMetricSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] (s : ℕ → X → E) (g : X → E)
    (hm : ∀ n, Measurable (fun x => dist (s (n+1) x) (s n x)))
    (hconv : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (g x)))
    (a : ℝ) (b : ℝ≥0∞) (ha : 0 < a) (hb : 0 < b)
    (good : ℕ → Prop) (start : ℕ)
    (hf : ∀ n ≥ start, ¬good n → b ≤ μ {x | a ≤ dist (s (n+1) x) (s n x)}) :
    ∃ n ≥ start, good n := by
  have ht := measure_large_steps_tendsto_zero μ s g hm hconv a ha
  have he : ∀ᶠ n : ℕ in atTop, start ≤ n ∧ μ {x | a ≤ dist (s (n+1) x) (s n x)} < b :=
    (eventually_ge_atTop start).and (ht (gt_mem_nhds hb))
  obtain ⟨n,hn,hμ⟩ := he.exists
  exact ⟨n,hn,by_contra (fun h => (not_le_of_gt hμ) (hf n hn h))⟩

end MO483107

end

/- StrictLimit.lean -/
section

open Filter Topology
open scoped NNReal

namespace MO483107

/-- A limit is strictly contracting if, relative to the gap of a Lipschitz
approximant, its uniform error tends to zero. -/
theorem strict_of_uniform_gap {X : Type*} [MetricSpace X]
    (f : X → ℝ) (u : ℕ → X → ℝ) (L : ℕ → ℝ≥0) (ε : ℕ → ℝ)
    (hL : ∀ n, (L n : ℝ) < 1) (hLip : ∀ n, LipschitzWith (L n) (u n))
    (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n x, dist (f x) (u n x) ≤ (1 - (L n : ℝ)) * ε n) :
    ∀ x y : X, x ≠ y → |f x - f y| < dist x y := by
  intro x y hxy
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have he : ∀ᶠ n in atTop, ε n < dist x y / 2 :=
    hε (gt_mem_nhds (half_pos hd))
  obtain ⟨n,hn⟩ := he.exists
  rw [← Real.dist_eq]
  calc
    dist (f x) (f y) ≤ dist (f x) (u n x) +
        dist (u n x) (u n y) + dist (u n y) (f y) := by
      exact (dist_triangle (f x) (u n y) (f y)).trans
        (add_le_add (dist_triangle (f x) (u n x) (u n y)) le_rfl)
    _ ≤ ((1 - (L n : ℝ)) * ε n + (L n : ℝ) * dist x y) +
        (1 - (L n : ℝ)) * ε n := by
      rw [dist_comm (u n y) (f y)]
      exact add_le_add (add_le_add (herr n x) ((hLip n).dist_le_mul x y)) (herr n y)
    _ < dist x y := by
      have hgap : 0 < (1-(L n : ℝ)) * (dist x y - 2*ε n) :=
        mul_pos (sub_pos.mpr (hL n)) (by linarith)
      nlinarith only [hgap]

/-- A geometric bound on each further increment gives a uniform tail bound. -/
theorem geometric_tail_dist {X Y : Type*} [MetricSpace Y]
    (f : X → Y) (u : ℕ → X → Y) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hhalf : ∀ n, a (n+1) ≤ a n / 2)
    (hstep : ∀ n x, dist (u (n+1) x) (u n x) ≤ a n)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    ∀ n x, dist (f x) (u n x) ≤ 2 * a n := by
  have ht (n k : ℕ) (x : X) : dist (u (n+k) x) (u n x) ≤ 2 * a n - 2 * a (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ]
      calc
        dist (u (n+k+1) x) (u n x) ≤
            dist (u (n+k+1) x) (u (n+k) x) + dist (u (n+k) x) (u n x) := dist_triangle _ _ _
        _ ≤ a (n+k) + (2*a n - 2*a (n+k)) := add_le_add (hstep _ _) ih
        _ ≤ 2*a n - 2*a (n+k+1) := by linarith [hhalf (n+k)]
  intro n x
  apply le_of_tendsto ((hlim x).dist tendsto_const_nhds)
  refine eventually_atTop.mpr ⟨n, ?_⟩
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (ht n k x).trans (by linarith [ha (n+k)])

/-- Contradiction with exact distance persists for the limit of an iteration
whose next amplitude is adapted to the current Lipschitz gap. -/
theorem strict_of_geometric_steps {X : Type*} [MetricSpace X]
    (f : X → ℝ) (u : ℕ → X → ℝ) (a : ℕ → ℝ) (L : ℕ → ℝ≥0) (ε : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hhalf : ∀ n, a (n+1) ≤ a n / 2)
    (hstep : ∀ n x, dist (u (n+1) x) (u n x) ≤ a n)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hL : ∀ n, (L n : ℝ) < 1) (hLip : ∀ n, LipschitzWith (L n) (u n))
    (hε : Tendsto ε atTop (𝓝 0)) (hbudget : ∀ n, 2*a n ≤ (1-(L n : ℝ))*ε n) :
    ∀ x y : X, x ≠ y → |f x - f y| < dist x y :=
  strict_of_uniform_gap f u L ε hL hLip hε
    (fun n x => (geometric_tail_dist f u a ha hhalf hstep hlim n x).trans (hbudget n))

end MO483107

end

/- LimitConstruction.lean -/
section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace MO483107

/-- Quantitative assumptions on the smooth approximants used in the
strictly contracting eikonal construction. -/
structure EikonalApproximation (n : ℕ) where
  value : ℕ → Euclid n → ℝ
  gradient : ℕ → Euclid n → Euclid n →L[ℝ] ℝ
  gradientLimit : Euclid n → Euclid n →L[ℝ] ℝ
  amplitude : ℕ → ℝ
  incrementBound : ℕ → ℝ
  oscillationBound : ℕ → ℝ
  stageLipschitz : ℕ → ℝ≥0
  strictError : ℕ → ℝ
  sampled : ℕ → ℕ
  deficiency : ℕ → ℝ
  amplitude_pos : ∀ j, 0 < amplitude j
  amplitude_decreases : ∀ j, amplitude (j+1) ≤ amplitude j / ((j+2 : ℕ) : ℝ)
  amplitude_bound : ∀ j x, ‖value (j+1) x - value j x‖ ≤ amplitude j
  differentiable_stage : ∀ j x, HasFDerivAt (value j) (gradient j x) x
  gradient_increment : ∀ j x, ‖gradient (j+1) x - gradient j x‖ ≤ incrementBound j
  gradient_oscillation : ∀ j x y, ‖y-x‖ < amplitude j →
    ‖gradient j y - gradient j x‖ ≤ oscillationBound j
  gradient_bound : ∀ j x, ‖gradient j x‖₊ ≤ stageLipschitz j
  below_one : ∀ j, (stageLipschitz j : ℝ) < 1
  gradient_periodic : ∀ j x z, gradient j (x - integerVector z) = gradient j x
  gradient_converges : ∀ x, Tendsto (fun j => gradient j x) atTop (𝓝 (gradientLimit x))
  increments_vanish : Tendsto incrementBound atTop (𝓝 0)
  oscillation_vanishes : Tendsto oscillationBound atTop (𝓝 0)
  strictError_vanishes : Tendsto strictError atTop (𝓝 0)
  strict_budget : ∀ j, 2*amplitude j ≤ (1-(stageLipschitz j : ℝ))*strictError j
  sampled_unbounded : Tendsto sampled atTop atTop
  deficiency_vanishes : Tendsto deficiency atTop (𝓝 0)
  summable_bad_measure :
    (∑' j, volume.restrict (unitCell n) {x | ‖gradient (sampled j) x‖ < 1 - deficiency j}) ≠ ∞

theorem EikonalApproximation.exists_eikonal_strict {n : ℕ} (u : EikonalApproximation n) :
    ∃ f : Euclid n → ℝ, Differentiable ℝ f ∧
      (∀ᵐ x : Euclid n, ‖fderiv ℝ f x‖ = 1) ∧
      ∀ x y : Euclid n, x ≠ y → |f x - f y| < dist x y := by
  obtain ⟨f,hD,hf,hTail⟩ := exists_differentiable_limit_of_scaled_increments
    u.value u.gradient u.gradientLimit u.amplitude u.incrementBound u.oscillationBound
    u.amplitude_pos u.amplitude_decreases u.increments_vanish u.oscillation_vanishes
    u.amplitude_bound u.differentiable_stage u.gradient_increment u.gradient_oscillation
    u.gradient_converges
  have hperiodic (x : Euclid n) (z : Fin n → ℤ) :
      u.gradientLimit (x - integerVector z) = u.gradientLimit x := by
    refine tendsto_nhds_unique (u.gradient_converges (x - integerVector z)) ?_
    simpa only [u.gradient_periodic] using u.gradient_converges x
  have hOnCell : ∀ᵐ x ∂volume.restrict (unitCell n), ‖u.gradientLimit x‖ = 1 := by
    refine ae_norm_eq_one_of_summable_deficiency _ (fun j => u.gradient (u.sampled j))
      u.gradientLimit u.deficiency u.deficiency_vanishes
      (fun x => (u.gradient_converges x).comp u.sampled_unbounded) ?_ u.summable_bad_measure
    intro x j
    exact (show ‖u.gradient (u.sampled j) x‖ ≤ (u.stageLipschitz (u.sampled j) : ℝ) from
      u.gradient_bound _ _).trans (u.below_one _).le
  have hGlobal := ae_of_periodic_restrict
    (p := fun x => ‖u.gradientLimit x‖ = 1) (fun x z h => hperiodic x z ▸ h) hOnCell
  refine ⟨f, fun x => (hD x).differentiableAt, ?_, ?_⟩
  · exact hGlobal.mono fun x hx => by rw [(hD x).fderiv]; exact hx
  · have hLip (j : ℕ) : LipschitzWith (u.stageLipschitz j) (u.value j) :=
      lipschitzWith_of_nnnorm_fderiv_le
        (fun x => (u.differentiable_stage j x).differentiableAt)
        (fun x => by rw [(u.differentiable_stage j x).fderiv]; exact u.gradient_bound j x)
    exact strict_of_uniform_gap f u.value u.stageLipschitz u.strictError u.below_one hLip
      u.strictError_vanishes fun j x => (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hTail j x :
        dist (f x) (u.value j x) ≤ 2*u.amplitude j).trans (u.strict_budget j)

end MO483107

end

/- EpochProgress.lean -/
section

open Filter Topology
open scoped Classical

namespace MO483107

/-- Epochs are advanced only after a good stage. If each epoch is
eventually forced to succeed while still current, all epochs succeed. -/
theorem exists_successful_samples (epoch : ℕ → ℕ) (good : ℕ → ℕ → Prop)
    (hstart : epoch 0 = 0)
    (hstep : ∀ n, epoch (n+1) = if good (epoch n) n then epoch n+1 else epoch n)
    (hforce : ∀ k, ∀ᶠ n in atTop, epoch n = k → good k n) :
    Tendsto epoch atTop atTop ∧
      ∃ sample : ℕ → ℕ, Tendsto sample atTop atTop ∧ ∀ k, good k (sample k) := by
  classical
  have hmono : Monotone epoch := monotone_nat_of_le_succ fun n => by
    rw [hstep]
    split <;> omega
  have hle (n : ℕ) : epoch n ≤ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hstep]
      split <;> omega
  have hreach (k : ℕ) : ∃ n, k ≤ epoch n := by
    induction k with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ k ih =>
      by_contra! hm
      obtain ⟨n,hn⟩ := ih
      obtain ⟨M,hM⟩ := eventually_atTop.mp (hforce k)
      let t := max n M
      have ht : epoch t = k := by
        have h₁ : epoch n ≤ epoch t := hmono (le_max_left n M)
        have h₂ := hm t
        omega
      have hg : good (epoch t) t := by
        rw [ht]
        exact hM t (le_max_right _ _) ht
      have hnext := hm (t+1)
      rw [hstep, if_pos hg, ht] at hnext
      omega
  have hSample (k : ℕ) : ∃ n, k ≤ n ∧ good k n := by
    let N := Nat.find (hreach (k+1))
    have hN : k+1 ≤ epoch N := Nat.find_spec (hreach (k+1))
    have hNpos : 0 < N := by
      by_contra! hz
      have he : N = 0 := by omega
      rw [he,hstart] at hN
      omega
    let n := N - 1
    have hnn : n+1 = N := by dsimp [n]; omega
    have hsmall : epoch n < k+1 := by
      by_contra! h
      have hf := Nat.find_min' (hreach (k+1)) h
      change N ≤ n at hf
      omega
    rw [← hnn,hstep] at hN
    by_cases hg : good (epoch n) n
    · rw [if_pos hg] at hN
      have he : epoch n = k := by omega
      refine ⟨n,?_,he ▸ hg⟩
      rw [← he]
      exact hle n
    · rw [if_neg hg] at hN
      omega
  choose sample hs using hSample
  refine ⟨tendsto_atTop.mpr (fun k => ?_),sample,
    tendsto_atTop_mono (fun k => (hs k).1) tendsto_id,fun k => (hs k).2⟩
  obtain ⟨j,hj⟩ := hreach k
  exact (eventually_ge_atTop j).mono fun _ h => hj.trans (hmono h)

end MO483107

end

/- IterationCriterion.lean -/
section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal Classical

namespace MO483107

abbrev Gradient (n : ℕ) := Euclid n →L[ℝ] ℝ

def smallDeficiency {n : ℕ} (D : ℕ → Euclid n → Gradient n) (width : ℕ → ℝ)
    (k j : ℕ) : Prop :=
  volume.restrict (unitCell n) {x | ‖D j x‖ < 1 - width k} ≤ (2⁻¹ : ℝ≥0∞)^k

/-- Properties of the smooth iteration, before proving termination of each
epoch. A summably accurate tracker controls the pointwise gradient limit. -/
structure EikonalIteration (n : ℕ) where
  value : ℕ → Euclid n → ℝ
  gradient : ℕ → Euclid n → Gradient n
  tracker : ℕ → Euclid n → Gradient n
  amplitude : ℕ → ℝ
  trackingError : ℕ → ℝ
  epoch : ℕ → ℕ
  width : ℕ → ℝ
  stageLipschitz : ℕ → ℝ≥0
  strictError : ℕ → ℝ
  minimumChangeMass : ℕ → ℝ≥0∞
  amplitude_pos : ∀ j, 0 < amplitude j
  amplitude_decreases : ∀ j, amplitude (j+1) ≤ amplitude j / ((j+2 : ℕ) : ℝ)
  amplitude_bound : ∀ j x, ‖value (j+1) x - value j x‖ ≤ amplitude j
  differentiable_stage : ∀ j x, HasFDerivAt (value j) (gradient j x) x
  gradient_increment : ∀ j x, ‖gradient (j+1) x - gradient j x‖ ≤ width (epoch j) + trackingError j
  gradient_oscillation : ∀ j x y, ‖y-x‖ < amplitude j →
    ‖gradient j y - gradient j x‖ ≤ width (epoch j)
  gradient_bound : ∀ j x, ‖gradient j x‖₊ ≤ stageLipschitz j
  below_one : ∀ j, (stageLipschitz j : ℝ) < 1
  gradient_periodic : ∀ j x z, gradient j (x - integerVector z) = gradient j x
  gradient_continuous : ∀ j, Continuous (gradient j)
  gradient_tracked : ∀ j x, ‖(gradient (j+1) x - gradient j x) -
    (tracker (j+1) x - tracker j x)‖ ≤ trackingError j
  tracker_converges : ∀ x, CauchySeq (fun j => tracker j x)
  error_summable : Summable trackingError
  width_pos : ∀ k, 0 < width k
  width_vanishes : Tendsto width atTop (𝓝 0)
  strictError_vanishes : Tendsto strictError atTop (𝓝 0)
  strict_budget : ∀ j, 2*amplitude j ≤ (1-(stageLipschitz j : ℝ))*strictError j
  initial_epoch : epoch 0 = 0
  next_epoch : ∀ j, epoch (j+1) =
    if smallDeficiency gradient width (epoch j) j then epoch j+1 else epoch j
  mass_pos : ∀ k, 0 < minimumChangeMass k
  change_if_bad : ∀ j, ¬ smallDeficiency gradient width (epoch j) j →
    minimumChangeMass (epoch j) ≤ volume.restrict (unitCell n)
      {x | width (epoch j) / 4 ≤ dist (gradient (j+1) x) (gradient j x)}

theorem EikonalIteration.exists_eikonal_strict {n : ℕ}
    [IsFiniteMeasure ((volume : Measure (Euclid n)).restrict (unitCell n))]
    (u : EikonalIteration n) :
    ∃ f : Euclid n → ℝ, Differentiable ℝ f ∧
      (∀ᵐ x : Euclid n, ‖fderiv ℝ f x‖ = 1) ∧
      ∀ x y : Euclid n, x ≠ y → |f x - f y| < dist x y := by
  have hC (x : Euclid n) := cauchy_of_summable_tracking_error
    (fun j => u.gradient j x) (fun j => u.tracker j x) u.trackingError
    (u.tracker_converges x) u.error_summable (fun j => u.gradient_tracked j x)
  choose limit hLim using fun x => cauchySeq_tendsto_of_complete (hC x)
  let μ := volume.restrict (unitCell n)
  have hforce (k : ℕ) : ∀ᶠ j : ℕ in atTop, u.epoch j = k → smallDeficiency u.gradient u.width k j := by
    have hw : 0 < u.width k / 4 := div_pos (u.width_pos _) (by norm_num)
    have hμ := measure_large_steps_tendsto_zero μ u.gradient limit
      (fun j => ((u.gradient_continuous (j+1)).dist (u.gradient_continuous j)).measurable)
      hLim _ hw
    filter_upwards [hμ (gt_mem_nhds (u.mass_pos k))] with j hj hkj
    by_contra hbad
    have h := u.change_if_bad j (by rw [hkj]; exact hbad)
    rw [hkj] at h
    exact (not_le_of_gt hj) h
  obtain ⟨hEpoch,sample,hSample,hgood⟩ := exists_successful_samples u.epoch
    (smallDeficiency u.gradient u.width) u.initial_epoch u.next_epoch hforce
  have hwidth := u.width_vanishes.comp hEpoch
  have hErr := u.error_summable.tendsto_atTop_zero
  have hBad : (∑' j, μ {x | ‖u.gradient (sample j) x‖ < 1 - u.width j}) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := (∑' j : ℕ, (2⁻¹ : ℝ≥0∞)^j))
    · rw [ENNReal.tsum_geometric_two]
      exact ENNReal.ofNat_ne_top
    · exact ENNReal.tsum_le_tsum hgood
  exact EikonalApproximation.exists_eikonal_strict {
    value := u.value
    gradient := u.gradient
    gradientLimit := limit
    amplitude := u.amplitude
    incrementBound := fun j => u.width (u.epoch j) + u.trackingError j
    oscillationBound := fun j => u.width (u.epoch j)
    stageLipschitz := u.stageLipschitz
    strictError := u.strictError
    sampled := sample
    deficiency := u.width
    amplitude_pos := u.amplitude_pos
    amplitude_decreases := u.amplitude_decreases
    amplitude_bound := u.amplitude_bound
    differentiable_stage := u.differentiable_stage
    gradient_increment := u.gradient_increment
    gradient_oscillation := u.gradient_oscillation
    gradient_bound := u.gradient_bound
    below_one := u.below_one
    gradient_periodic := u.gradient_periodic
    gradient_converges := hLim
    increments_vanish := by simpa only [add_zero,Function.comp_def] using hwidth.add hErr
    oscillation_vanishes := hwidth
    strictError_vanishes := u.strictError_vanishes
    strict_budget := u.strict_budget
    sampled_unbounded := hSample
    deficiency_vanishes := u.width_vanishes
    summable_bad_measure := hBad
  }

end MO483107

end

/- SliceTactic.lean -/
section

open Set Metric
open scoped InnerProductSpace

namespace MO483107

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem projection_support {F : Set E} (hF : IsCompact F)
    (hFc : Convex ℝ F) (hne : F.Nonempty) (x : E) :
    ∃ p ∈ F, ‖x - p‖ = infDist x F ∧ ∀ y : E,
      infDist x F ^ 2 + 2 * ⟪x - p, y - x⟫_ℝ ≤ infDist y F ^ 2 := by
  obtain ⟨p,hp,hpx⟩ := exists_norm_eq_iInf_of_complete_convex hne hF.isComplete hFc x
  have hpx' : ‖x-p‖ = infDist x F := by
    simpa only [infDist_eq_iInf, dist_eq_norm] using hpx
  have hnormal := (norm_eq_iInf_iff_real_inner_le_zero hFc hp).mp hpx
  refine ⟨p,hp,hpx',?_⟩
  intro y
  obtain ⟨q,hq,hqy⟩ := hF.exists_infDist_eq_dist hne y
  rw [← hpx', hqy, dist_eq_norm]
  have hdiff : y-q = (x-p) + ((y-x)-(q-p)) := by abel
  rw [hdiff, norm_add_sq_real, inner_sub_right (x-p) (y-x) (q-p)]
  linarith [hnormal q hq, sq_nonneg ‖y-x-(q-p)‖]

private theorem cap_halfspace_convex (v x : E) (a : ℝ) :
    Convex ℝ {y : E | ⟪v, y - x⟫_ℝ ≤ a} := by
  intro y hy z hz k l hk hl hkl
  have he : k • x + l • x = x := by rw [← add_smul,hkl,one_smul]
  have heq : k • y + l • z - x = k • (y-x) + l • (z-x) := by
    rw [smul_sub,smul_sub]
    calc
      k • y + l • z - x = k • y + l • z - (k • x + l • x) := by rw [he]
      _ = _ := by abel
  change ⟪v, k • y + l • z - x⟫_ℝ ≤ a
  rw [heq,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc
    _ ≤ k*a + l*a :=
      add_le_add (mul_le_mul_of_nonneg_left hy hk) (mul_le_mul_of_nonneg_left hz hl)
    _ = a := by rw [← add_mul,hkl,one_mul]

/-- Removes a small cap from a compact convex set while retaining a prescribed
compact convex subset. Separation from the remaining set is quantitative. -/
theorem peel_protected_convex
    {F K : Set E} (hF : IsCompact F) (hFc : Convex ℝ F) (hne : F.Nonempty)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hFK : F ⊆ K)
    {R δ coef a : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hcoef : 0 < coef) (ha : 0 < a)
    (hbudget : a + coef*R^2 ≤ δ^2)
    (hRbound : K ⊆ closedBall 0 R) (hgap : ∃ y ∈ K, δ ≤ infDist y F) :
    ∃ (K' : Set E) (x : E),
      IsCompact K' ∧ Convex ℝ K' ∧ F ⊆ K' ∧ K' ⊆ K ∧ x ∈ K \ K' ∧
      (∀ y ∈ K \ K', dist y x ^ 2 ≤ a / coef) ∧
      (∀ y ∈ K', a / ((4+2*coef)*R) ≤ dist y x) := by
  let Φ : E → ℝ := fun y => infDist y F ^ 2 + coef * ‖y‖ ^ 2
  have hc : Continuous (fun y : E => infDist y F) := continuous_infDist_pt F
  have hΦ : Continuous Φ := (hc.pow 2).add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨w,hw,hwδ⟩ := hgap
  obtain ⟨x,hx,hxmax⟩ := hK.exists_isMaxOn ⟨w,hw⟩ hΦ.continuousOn
  obtain ⟨p,hp,hpd,hproj⟩ := projection_support hF hFc hne x
  let v : E := (2 : ℝ) • (x-p+coef • x)
  have hv : ‖v‖ ≤ (4 + 2*coef) * R := by
    have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hRbound hx
    have hpR : ‖p‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hRbound (hFK hp)
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ))]
    calc
      _ ≤ 2 * (‖x-p‖ + ‖coef • x‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 2 * (R + R + coef * R) := by
        rw [norm_smul, Real.norm_of_nonneg hcoef.le]
        exact mul_le_mul_of_nonneg_left
          (add_le_add ((norm_sub_le x p).trans (add_le_add hxR hpR))
            (mul_le_mul_of_nonneg_left hxR hcoef.le)) (by norm_num)
      _ = _ := by ring
  have hsupport (y : E) : Φ x + ⟪v,y-x⟫_ℝ + coef * ‖y-x‖ ^ 2 ≤ Φ y := by
    have hnorm := norm_add_sq_real x (y-x)
    have he : x+(y-x)=y := by abel
    have hi := hproj y
    have hrew : ⟪v,y-x⟫_ℝ = 2*⟪x-p,y-x⟫_ℝ + 2*coef*⟪x,y-x⟫_ℝ := by
      dsimp [v]
      rw [real_inner_smul_left,inner_add_left,real_inner_smul_left]
      ring
    rw [he] at hnorm
    unfold Φ
    rw [hrew, hnorm]
    linarith
  have hΦx : δ^2 ≤ Φ x := by
    have hwx : Φ w ≤ Φ x := hxmax hw
    have hsq := pow_le_pow_left₀ hδ.le hwδ 2
    have hnonneg : 0 ≤ coef * ‖w‖^2 := by positivity
    dsimp [Φ] at hwx ⊢
    linarith
  let cut : Set E := {y | ⟪v,y-x⟫_ℝ ≤ -a}
  have hcut : IsClosed cut :=
    isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  refine ⟨K ∩ cut,x,hK.inter_right hcut,hKc.inter (cap_halfspace_convex _ _ _),
    ?_,inter_subset_left,?_,?_,?_⟩
  · intro y hy
    refine ⟨hFK hy,?_⟩
    change ⟪v,y-x⟫_ℝ ≤ -a
    have hnorm : ‖y‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hRbound (hFK hy)
    have hΦy : Φ y ≤ coef * R^2 := by
      have hi : infDist y F = 0 := infDist_zero_of_mem hy
      simpa [Φ,hi] using mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg y) hnorm 2) hcoef.le
    linarith [hsupport y, mul_nonneg hcoef.le (sq_nonneg ‖y-x‖)]
  · refine ⟨hx,?_⟩
    intro hh
    have hc := hh.2
    change ⟪v,x-x⟫_ℝ ≤ -a at hc
    simp at hc
    linarith
  · intro y hy
    have hni : -a < ⟪v,y-x⟫_ℝ :=
      lt_of_not_ge (fun h => hy.2 ⟨hy.1,h⟩)
    have hmy : Φ y ≤ Φ x := hxmax hy.1
    rw [dist_eq_norm,le_div_iff₀ hcoef]
    linarith [hsupport y]
  · intro y hy
    have hden : 0 < (4 + 2*coef) * R := by positivity
    rw [div_le_iff₀ hden, dist_eq_norm]
    have hhy := hy.2
    change ⟪v,y-x⟫_ℝ ≤ -a at hhy
    have hh := real_inner_le_norm v (x-y)
    have he : x-y = -(y-x) := by abel
    rw [he, inner_neg_right, norm_neg] at hh
    have hf := mul_le_mul_of_nonneg_right hv (norm_nonneg (y-x))
    linarith

/-- A point outside a compact convex set admits a closed halfspace through it
disjoint from that set. -/
theorem exists_avoiding_inner_halfspace {F : Set E} (hF : IsCompact F) (hc : Convex ℝ F)
    (hne : F.Nonempty) {x : E} (hx : x ∉ F) :
    ∃ v : E, ∀ y ∈ F, ⟪v,y-x⟫_ℝ < 0 := by
  obtain ⟨p,hp,hd,hs⟩ := projection_support hF hc hne x
  refine ⟨x-p,?_⟩
  intro y hy
  have hh := hs y
  rw [infDist_zero_of_mem hy, zero_pow (by decide)] at hh
  have hpos := (hF.isClosed.notMem_iff_infDist_pos hne).mp hx
  nlinarith [pow_pos hpos 2]

end MO483107

end

/- SliceChain.lean -/
section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MO483107

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure SliceCore (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  carrier : Set E
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  nonempty : carrier.Nonempty

private theorem exists_peel_core (F K : SliceCore E) (hFK : F.carrier ⊆ K.carrier)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hbound : K.carrier ⊆ closedBall 0 R) :
    ∃ L : SliceCore E, ∃ z : E,
      F.carrier ⊆ L.carrier ∧ L.carrier ⊆ K.carrier ∧
      (∀ x ∈ K.carrier \ L.carrier, ∀ y ∈ K.carrier \ L.carrier, dist x y ≤ ε / 2) ∧
      (∀ x ∈ K.carrier \ F.carrier,
        z ∈ K.carrier ∧ ∀ y ∈ L.carrier,
          min (ε^2/16) 1 * (infDist x F.carrier)^2 / (16*R*(R^2+1)) ≤ dist y z) := by
  by_cases heq : K.carrier = F.carrier
  · refine ⟨K,0,hFK,Subset.rfl,?_,?_⟩
    · intro x hx
      exact (hx.2 hx.1).elim
    · intro x hx
      exact (hx.2 (heq ▸ hx.1)).elim
  have hd : ∃ x ∈ K.carrier, x ∉ F.carrier := by
    by_contra! hh
    exact heq (Subset.antisymm hh hFK)
  obtain ⟨x₀,hx₀K,hx₀F⟩ := hd
  have hcont : Continuous (fun x : E => infDist x F.carrier) := continuous_infDist_pt F.carrier
  obtain ⟨w,hw,hwm⟩ := K.compact.exists_isMaxOn K.nonempty hcont.continuousOn
  let d := infDist w F.carrier
  have hmax (x) (hx : x ∈ K.carrier) : infDist x F.carrier ≤ d := hwm hx
  have hdpos : 0 < d := ((F.compact.isClosed.notMem_iff_infDist_pos F.nonempty).mp hx₀F).trans_le
    (hmax _ hx₀K)
  have hdle : d ≤ 2*R := by
    obtain ⟨p,hp⟩ := F.nonempty
    have h₁ : ‖w‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hbound hw
    have h₂ : ‖p‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using hbound (hFK hp)
    exact (infDist_le_dist_of_mem hp).trans (by rw [dist_eq_norm]; linarith [norm_sub_le w p])
  let coef := d^2/(2*(R^2+1))
  let θ := min (ε^2/16) 1
  let a := coef*θ
  have hcoef : 0 < coef := by dsimp [coef]; positivity
  have hcoefMax : coef ≤ 2 := by
    dsimp [coef]
    refine (div_le_iff₀ (by positivity)).2 ?_
    nlinarith [pow_le_pow_left₀ hdpos.le hdle 2]
  have hθ : 0 < θ := by
    apply lt_min <;> positivity
  have ha : 0 < a := mul_pos hcoef hθ
  have hb : a + coef*R^2 ≤ d^2 := by
    have hθle : θ ≤ 1 := min_le_right _ _
    calc
      a + coef * R^2 ≤ coef * 1 + coef * R^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hθle hcoef.le) le_rfl
      _ = d^2/2 := by dsimp [coef]; field_simp; ring
      _ ≤ d^2 := by nlinarith [sq_nonneg d]
  obtain ⟨L,z,hLc,hLv,hFL,hLK,hz,hrad,hsep⟩ :=
    peel_protected_convex F.compact F.convex F.nonempty K.compact K.convex hFK
      hR hdpos hcoef ha hb hbound ⟨w,hw,le_rfl⟩
  refine ⟨⟨L,hLc,hLv,F.nonempty.mono hFL⟩,z,hFL,hLK,?_,?_⟩
  · intro x hx y hy
    have hθle : θ ≤ ε^2/16 := min_le_left _ _
    have hr (v : E) (hv : v ∈ K.carrier \ L) : dist v z ≤ ε/4 := by
      have h := hrad v hv
      rw [show a/coef = θ by dsimp [a]; field_simp] at h
      apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ ε/4)).mp
      nlinarith only [h.trans hθle]
    calc
      dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (hr x hx) (by simpa [dist_comm] using hr y hy)
      _ = ε/2 := by ring
  · intro x hx
    refine ⟨hz.1, fun y hy => ?_⟩
    have hden : 0 < (4+2*coef)*R := by positivity
    have hden' : (4+2*coef)*R ≤ 8*R := by nlinarith [mul_le_mul_of_nonneg_right hcoefMax hR.le]
    calc
      θ * infDist x F.carrier ^ 2 / (16*R*(R^2+1)) ≤ θ*d^2 / (16*R*(R^2+1)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ infDist_nonneg (hmax _ hx.1) 2) hθ.le
      _ = a/(8*R) := by dsimp [a,coef]; field_simp; ring
      _ ≤ a/((4+2*coef)*R) := div_le_div_of_nonneg_left ha.le hden hden'
      _ ≤ dist y z := hsep y hy

private abbrev CoreAbove (F K : SliceCore E) :=
  {L : SliceCore E // F.carrier ⊆ L.carrier ∧ L.carrier ⊆ K.carrier}

private theorem exists_step (F K : SliceCore E)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hbound : K.carrier ⊆ closedBall 0 R)
    (P : CoreAbove F K) :
    ∃ Q : CoreAbove F K, ∃ z : E, Q.val.carrier ⊆ P.val.carrier ∧
      (∀ x ∈ P.val.carrier \ Q.val.carrier, ∀ y ∈ P.val.carrier \ Q.val.carrier,
        dist x y ≤ ε / 2) ∧
      ∀ x ∈ P.val.carrier \ F.carrier, z ∈ P.val.carrier ∧ ∀ y ∈ Q.val.carrier,
        min (ε^2/16) 1 * (infDist x F.carrier)^2 / (16*R*(R^2+1)) ≤ dist y z := by
  obtain ⟨L,z,hFL,hLP,hdiam,hsep⟩ :=
    exists_peel_core F P.val P.property.1 hR hε (P.property.2.trans hbound)
  exact ⟨⟨L,hFL,hLP.trans P.property.2⟩,z,hLP,hdiam,hsep⟩

/-- Countably many nested compact convex shells of arbitrarily small diameter
exhaust the region outside a prescribed compact convex core. -/
theorem exists_slice_chain (F K : SliceCore E) (hFK : F.carrier ⊆ K.carrier)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hbound : K.carrier ⊆ closedBall 0 R) :
    ∃ cells : ℕ → SliceCore E, cells 0 = K ∧ Antitone (fun n => (cells n).carrier) ∧
      (⋂ n, (cells n).carrier) = F.carrier ∧
      ∀ (n : ℕ) (x y : E), x ∈ (cells n).carrier \ (cells (n+1)).carrier →
        y ∈ (cells n).carrier \ (cells (n+1)).carrier → dist x y ≤ ε / 2 := by
  let step (P : CoreAbove F K) := Classical.choose (exists_step F K hR hε hbound P)
  let P : ℕ → CoreAbove F K := Nat.rec ⟨K,hFK,Subset.rfl⟩ (fun _ v => step v)
  have hP (n : ℕ) : P (n+1) = step (P n) := rfl
  have hnext (n : ℕ) := Classical.choose_spec (exists_step F K hR hε hbound (P n))
  have hAll (n : ℕ) : ∃ z : E, (P (n+1)).val.carrier ⊆ (P n).val.carrier ∧
      (∀ x ∈ (P n).val.carrier \ (P (n+1)).val.carrier,
        ∀ y ∈ (P n).val.carrier \ (P (n+1)).val.carrier, dist x y ≤ ε/2) ∧
      (∀ x ∈ (P n).val.carrier \ F.carrier, z ∈ (P n).val.carrier ∧
        ∀ y ∈ (P (n+1)).val.carrier,
          min (ε^2/16) 1 * (infDist x F.carrier)^2 / (16*R*(R^2+1)) ≤ dist y z) := by
    rw [hP]
    exact hnext n
  choose z hanti hdiam hsep using hAll
  have hanti' : Antitone (fun n => (P n).val.carrier) := antitone_nat_of_succ_le hanti
  refine ⟨fun n => (P n).val, rfl, hanti', ?_,fun n x y hx hy => hdiam n x hx y hy⟩
  ext x
  constructor
  · intro hx
    by_contra hnot
    have hxP (n : ℕ) : x ∈ (P n).val.carrier := mem_iInter.1 hx n
    let gap := min (ε^2/16) 1 * (infDist x F.carrier)^2 / (16*R*(R^2+1))
    have hg : 0 < gap := by
      have hdist := (F.compact.isClosed.notMem_iff_infDist_pos F.nonempty).mp hnot
      dsimp [gap]
      positivity
    have hzK (n : ℕ) : z n ∈ K.carrier := (P n).property.2 (hsep n x ⟨hxP n,hnot⟩).1
    have hzsep {i j : ℕ} (hij : i < j) : gap ≤ dist (z j) (z i) :=
      (hsep i x ⟨hxP i,hnot⟩).2 _ (hanti' (Nat.succ_le_of_lt hij) (hsep j x ⟨hxP j,hnot⟩).1)
    obtain ⟨p,_,φ,hmono,hlim⟩ := K.compact.isSeqCompact hzK
    have hc := (Metric.cauchySeq_iff.1 hlim.cauchySeq) (gap / 2) (by positivity)
    obtain ⟨N,hN⟩ := hc
    have hlt := hN (N+1) (by omega) N (by omega)
    have hge := hzsep (hmono (show N < N+1 by omega))
    change dist (z (φ (N+1))) (z (φ N)) < gap / 2 at hlt
    exact (not_lt_of_ge hge) (hlt.trans (half_lt_self hg))
  · intro hx
    exact mem_iInter.2 fun n => (P n).property.1 hx

end MO483107

end

/- PeelingGame.lean -/
section

open Set Filter
open scoped Topology Classical

namespace MO483107

variable {X : Type*} [MetricSpace X]

/-- The outer set can be peeled down to the inner set with small layers. -/
def PeelingProperty (good : Set X → Prop) : Prop :=
  ∀ K F, good K → good F → F ⊆ K → ∀ ε > (0 : ℝ),
    ∃ C : ℕ → Set X, Antitone C ∧ C 0 = K ∧ (∀ j, good (C j)) ∧ (⋂ j, C j) = F ∧
      ∀ j x, x ∈ C j \ C (j+1) → ∀ y, y ∈ C j \ C (j+1) → dist x y < ε

private structure PeelNode (good : Set X → Prop) where
  outer : Set X
  inner : Set X
  outer_good : good outer
  inner_good : good inner
  subset : inner ⊆ outer

private def PeelNode.region {good : Set X → Prop} (N : PeelNode good) : Set X :=
  N.outer \ N.inner

private structure PeelSequence {good : Set X → Prop} (N : PeelNode good) (ε : ℝ) where
  chain : ℕ → Set X
  anti : Antitone chain
  start : chain 0 = N.outer
  good_chain : ∀ j, good (chain j)
  intersection : (⋂ j, chain j) = N.inner
  small : ∀ j x, x ∈ chain j \ chain (j+1) → ∀ y, y ∈ chain j \ chain (j+1) → dist x y < ε

private noncomputable def scale (d : ℕ) : ℝ := 1/((d+1 : ℕ) : ℝ)

private theorem scale_pos (d : ℕ) : 0 < scale d := by unfold scale; positivity

private noncomputable def choosePeeling {good : Set X → Prop} (h : PeelingProperty good)
    (d : ℕ) (N : PeelNode good) : PeelSequence N (scale d) := by
  let hN := h N.outer N.inner N.outer_good N.inner_good N.subset (scale d) (scale_pos d)
  exact ⟨Classical.choose hN, (Classical.choose_spec hN).1, (Classical.choose_spec hN).2.1,
    (Classical.choose_spec hN).2.2.1, (Classical.choose_spec hN).2.2.2.1,
    (Classical.choose_spec hN).2.2.2.2⟩

private def peelChild {good : Set X → Prop} {N : PeelNode good} {ε : ℝ}
    (P : PeelSequence N ε) (j : ℕ) : PeelNode good :=
  ⟨P.chain j, P.chain (j+1), P.good_chain j, P.good_chain (j+1), P.anti (Nat.le_succ j)⟩

private theorem inner_subset_child {good : Set X → Prop} {N : PeelNode good} {ε : ℝ}
    (P : PeelSequence N ε) (j : ℕ) : N.inner ⊆ (peelChild P j).inner := by
  intro x hx
  have hx' : x ∈ ⋂ k, P.chain k := P.intersection.symm ▸ hx
  exact mem_iInter.mp hx' (j+1)

private theorem exists_missing {good : Set X → Prop} {N : PeelNode good} {ε : ℝ}
    (P : PeelSequence N ε) (x : X) (hx : x ∉ N.inner) : ∃ j, x ∉ P.chain (j+1) := by
  by_contra! hall
  apply hx
  rw [← P.intersection]
  apply mem_iInter.mpr
  intro j
  exact P.anti (Nat.le_succ j) (hall j)

private noncomputable def firstLayer {good : Set X → Prop} {N : PeelNode good} {ε : ℝ}
    (P : PeelSequence N ε) (x : X) : ℕ :=
  if hx : x ∉ N.inner then Nat.find (exists_missing P x hx) else 0

private theorem firstLayer_min {good : Set X → Prop} {N : PeelNode good} {ε : ℝ}
    (P : PeelSequence N ε) {x : X} (hx : x ∉ N.inner) {j : ℕ} (hj : x ∉ P.chain (j+1)) :
    firstLayer P x ≤ j := by
  simpa only [firstLayer, dif_pos hx] using Nat.find_min' (exists_missing P x hx) hj

private theorem firstLayer_mem {good : Set X → Prop} {N : PeelNode good} {ε : ℝ}
    (P : PeelSequence N ε) {x : X} (hx : x ∈ N.region) :
    x ∈ (peelChild P (firstLayer P x)).region := by
  change x ∈ P.chain (firstLayer P x) \ P.chain (firstLayer P x + 1)
  have hnot : x ∉ N.inner := hx.2
  rw [firstLayer, dif_pos hnot]
  let j := Nat.find (exists_missing P x hnot)
  change x ∈ P.chain j \ P.chain (j+1)
  refine ⟨?_,Nat.find_spec (exists_missing P x hnot)⟩
  by_cases h0 : j = 0
  · rw [h0,P.start]
    exact hx.1
  · by_contra! hmiss
    have hminus : j - 1 + 1 = j := by omega
    have hlate : x ∉ P.chain (j-1+1) := hminus.symm ▸ hmiss
    have hmin := Nat.find_min' (exists_missing P x hnot) hlate
    change j ≤ j-1 at hmin
    omega

private noncomputable def branchNode {good : Set X → Prop} (h : PeelingProperty good)
    (root : PeelNode good) : ℕ → X → PeelNode good
  | 0, _ => root
  | d+1, x =>
    let P := choosePeeling h d (branchNode h root d x)
    peelChild P (firstLayer P x)

private theorem branch_mem {good : Set X → Prop} (h : PeelingProperty good)
    (root : PeelNode good) (d : ℕ) (x : X) (hx : x ∈ root.region) :
    x ∈ (branchNode h root d x).region := by
  induction d with
  | zero => exact hx
  | succ d ih => exact firstLayer_mem (choosePeeling h d (branchNode h root d x)) ih

private theorem branch_inner_mono {good : Set X → Prop} (h : PeelingProperty good)
    (root : PeelNode good) (x : X) :
    Monotone (fun d => (branchNode h root d x).inner) := by
  apply monotone_nat_of_le_succ
  intro d
  exact inner_subset_child (choosePeeling h d (branchNode h root d x)) _

private theorem branch_region_small {good : Set X → Prop} (h : PeelingProperty good)
    (root : PeelNode good) (d : ℕ) (x : X) {u v : X}
    (hu : u ∈ (branchNode h root (d+1) x).region)
    (hv : v ∈ (branchNode h root (d+1) x).region) : dist u v < scale d :=
  (choosePeeling h d (branchNode h root d x)).small _ u hu v hv

private theorem nat_tail_constant (j : ℕ → ℕ) {N : ℕ}
    (h : ∀ i ≥ N, j (i+1) ≤ j i) :
    ∃ k ≥ N, ∀ i ≥ k, j i = j k := by
  let R := fun r => ∃ i ≥ N, j i = r
  have hR : ∃ r, R r := ⟨j N,N,le_rfl,rfl⟩
  obtain ⟨k,hk,he⟩ := Nat.find_spec hR
  refine ⟨k,hk,fun i hi => le_antisymm ?_ ?_⟩
  · induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (h i (hk.trans hi)).trans ih
  · rw [he]
    exact Nat.find_min' hR ⟨i,hk.trans hi,rfl⟩

private theorem branch_stabilizes {good : Set X → Prop} (h : PeelingProperty good)
    (root : PeelNode good) (path : ℕ → X) (hregion : ∀ n, path n ∈ root.region)
    (hmoves : ∀ n, path (n+1) ∉ (branchNode h root n (path n)).inner) (d : ℕ) :
    ∃ (N : PeelNode good) (i₀ : ℕ), ∀ i ≥ i₀, branchNode h root d (path i) = N := by
  induction d with
  | zero => exact ⟨root,0,fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨N,i₀,hN⟩ := ih
    let P := choosePeeling h d N
    let j := fun i => firstLayer P (path i)
    let i₁ := max i₀ (d+1)
    have hfixed (i : ℕ) (hi : i₀ ≤ i) :
        branchNode h root (d+1) (path i) = peelChild P (j i) := by
      exact congrArg (fun M : PeelNode good =>
        let Q := choosePeeling h d M
        peelChild Q (firstLayer Q (path i))) (hN i hi)
    have hdown (i : ℕ) (hi : i₁ ≤ i) : j (i+1) ≤ j i := by
      have hi₀ : i₀ ≤ i := (le_max_left _ _).trans hi
      have hdeep : d+1 ≤ i := (le_max_right _ _).trans hi
      have hprot : path (i+1) ∉ (branchNode h root (d+1) (path i)).inner :=
        fun hm => hmoves i ((branch_inner_mono h root (path i) hdeep) hm)
      rw [hfixed i hi₀] at hprot
      have hmem := branch_mem h root d (path (i+1)) (hregion (i+1))
      rw [hN (i+1) (by omega)] at hmem
      exact firstLayer_min P hmem.2 hprot
    obtain ⟨k,hk,he⟩ := nat_tail_constant j hdown
    refine ⟨peelChild P (j k), k, fun i hi => ?_⟩
    rw [hfixed i (by omega), he i hi]

/-- A countable hierarchy of small peel layers gives a stage-dependent
avoidance strategy in an outer set with a prescribed inner exclusion. The
protected sets contain the exclusion and increase with the stage. -/
theorem exists_relative_avoiding_strategy (good : Set X → Prop) (D F₀ : Set X)
    (hD : good D) (hF : good F₀) (hFD : F₀ ⊆ D) (hPeel : PeelingProperty good) :
    ∃ avoid : ℕ → X → Set X,
      (∀ x, Monotone (fun n => avoid n x)) ∧
      (∀ n x, good (avoid n x) ∧ F₀ ⊆ avoid n x) ∧
      (∀ n x, x ∈ D \ F₀ → x ∉ avoid n x) ∧
      ∀ path : ℕ → X, (∀ n, path n ∈ D \ F₀) →
        (∀ n, path (n+1) ∉ avoid n (path n)) → CauchySeq path := by
  let root : PeelNode good := ⟨D,F₀,hD,hF,hFD⟩
  refine ⟨fun n x => (branchNode hPeel root n x).inner,
    fun x => branch_inner_mono hPeel root x,
    fun n x => ⟨(branchNode hPeel root n x).inner_good,
      branch_inner_mono hPeel root x (Nat.zero_le n)⟩,
    fun n x hx => (branch_mem hPeel root n x hx).2, ?_⟩
  intro path hregion hpath
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hlim : Tendsto scale atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hef : ∀ᶠ d in atTop, scale d < ε := hlim (Iio_mem_nhds hε)
  obtain ⟨d,hd⟩ := hef.exists
  obtain ⟨N,k,hk⟩ := branch_stabilizes hPeel root path hregion hpath (d+1)
  refine ⟨k, fun m hm n hn => ?_⟩
  have hmn : path m ∈ (branchNode hPeel root (d+1) (path k)).region := by
    rw [hk k le_rfl, ← hk m hm]
    exact branch_mem hPeel root _ _ (hregion m)
  have hnn : path n ∈ (branchNode hPeel root (d+1) (path k)).region := by
    rw [hk k le_rfl, ← hk n hn]
    exact branch_mem hPeel root _ _ (hregion n)
  exact (branch_region_small hPeel root d (path k) hmn hnn).trans hd

/-- With an empty inner exclusion, every admissible trajectory is Cauchy. -/
theorem exists_countable_avoiding_strategy (good : Set X → Prop)
    (hUniv : good univ) (hEmpty : good ∅) (hPeel : PeelingProperty good) :
    ∃ avoid : ℕ → X → Set X,
      (∀ n x, good (avoid n x) ∧ x ∉ avoid n x) ∧
      ∀ path : ℕ → X, (∀ n, path (n+1) ∉ avoid n (path n)) → CauchySeq path := by
  obtain ⟨avoid, -, hGood, hOut, hPath⟩ :=
    exists_relative_avoiding_strategy good univ ∅ hUniv hEmpty (empty_subset _) hPeel
  exact ⟨avoid,fun n x => ⟨(hGood n x).1,hOut n x (by simp)⟩,
    fun path hp => hPath path (fun n => by simp) hp⟩

end MO483107

end

/- InnerSliceGame.lean -/
section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MO483107

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def ballCore (R : ℝ) (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧ K ⊆ closedBall 0 R

private theorem ball_peeling {R : ℝ} (hR : 0 < R) :
    PeelingProperty (ballCore (E := E) R) := by
  intro K F hK hF hFK ε hε
  let inner : SliceCore E := ⟨F,hF.1,hF.2.1,hF.2.2.1⟩
  let outer : SliceCore E := ⟨K,hK.1,hK.2.1,hK.2.2.1⟩
  obtain ⟨cells,hzero,hanti,hinter,hdiam⟩ :=
    exists_slice_chain inner outer hFK hR hε hK.2.2.2
  refine ⟨fun n => (cells n).carrier,hanti,congrArg SliceCore.carrier hzero,?_,hinter,?_⟩
  · intro n
    have hn : (cells n).carrier ⊆ K := by
      simpa only [hzero] using hanti (Nat.zero_le n)
    exact ⟨(cells n).compact,(cells n).convex,(cells n).nonempty,hn.trans hK.2.2.2⟩
  · intro n x hx y hy
    exact (hdiam n x y hx hy).trans_lt (half_lt_self hε)

/-- Every bounded trajectory following the chosen closed slices converges. -/
theorem exists_convergent_ball_tactic [ProperSpace E] {R : ℝ} (hR : 0 < R) :
    ∃ t : ℕ → E → E, ∀ σ : ℕ → E,
      (∀ n, ‖σ n‖ ≤ R) →
      (∀ n, 0 ≤ ⟪t n (σ n), σ (n+1) - σ n⟫_ℝ) →
      ∃ x : E, ‖x‖ ≤ R ∧ Tendsto σ atTop (𝓝 x) := by
  let D : Set E := closedBall 0 R
  let Z : Set E := {0}
  have hDc : IsCompact D := isCompact_closedBall 0 R
  have hZsub : Z ⊆ D := by simpa [Z,D] using hR.le
  have hD : ballCore R D := ⟨hDc,convex_closedBall 0 R,
    ⟨0,hZsub (mem_singleton 0)⟩,Subset.rfl⟩
  have hZ : ballCore R Z :=
    ⟨isCompact_singleton,convex_singleton 0,singleton_nonempty 0,hZsub⟩
  obtain ⟨avoid,hmono,hcore,havoid,hCauchy⟩ :=
    exists_relative_avoiding_strategy (ballCore R) D Z hD hZ hZsub (ball_peeling hR)
  classical
  have hexist (n : ℕ) (x : E) (hx : x ∈ D \ Z) :
      ∃ v : E, ∀ y ∈ avoid n x, ⟪v,y-x⟫_ℝ < 0 :=
    exists_avoiding_inner_halfspace (hcore n x).1.1 (hcore n x).1.2.1
      (hcore n x).1.2.2.1 (havoid n x hx)
  let t : ℕ → E → E :=
    fun n x => if hx : x ∈ D \ Z then Classical.choose (hexist n x hx) else 0
  have ht (n : ℕ) (x y : E) (hx : x ∈ D \ Z)
      (hy : 0 ≤ ⟪t n x,y-x⟫_ℝ) : y ∉ avoid n x := by
    intro hm
    have hh := Classical.choose_spec (hexist n x hx) y hm
    rw [show t n x = Classical.choose (hexist n x hx) by simp only [t,dif_pos hx]] at hy
    exact (not_lt_of_ge hy) hh
  refine ⟨t,fun σ hb horth => ?_⟩
  have hσD (n) : σ n ∈ D := by simpa [D,mem_closedBall,dist_eq_norm] using hb n
  by_cases hzero : ∀ n, σ n = 0
  · refine ⟨0,by simpa using hR.le,?_⟩
    exact ((tendsto_const_nhds (x := (0 : E))).congr (fun n => (hzero n).symm))
  push Not at hzero
  obtain ⟨k,hk⟩ := hzero
  have htreg (n : ℕ) : σ (n+k) ∈ D \ Z := by
    induction n with
    | zero => exact ⟨hσD _,by simpa [Z] using hk⟩
    | succ n ih =>
      have hh := ht (n+k) (σ (n+k)) (σ (n+k+1)) ih (horth (n+k))
      have hh' : σ (n+k+1) ∉ Z := fun hz => hh ((hcore (n+k) (σ (n+k))).2 hz)
      simpa [Nat.succ_add, Nat.add_assoc] using And.intro (hσD (n+k+1)) hh'
  have hc : CauchySeq (fun n => σ (n+k)) := by
    apply hCauchy _ htreg
    intro n hn
    have hmain := ht (n+k) (σ (n+k)) (σ (n+k+1)) (htreg n) (horth (n+k))
    have hm := hmono (σ (n+k)) (Nat.le_add_right n k) hn
    apply hmain
    simpa [Nat.succ_add,Nat.add_assoc] using hm
  obtain ⟨x,hx,hlim⟩ := cauchySeq_tendsto_of_isComplete hDc.isComplete (fun n => (htreg n).1) hc
  exact ⟨x,by simpa [D,mem_closedBall,dist_eq_norm] using hx,
    (tendsto_add_atTop_iff_nat k).1 hlim⟩

end MO483107

end

/- TrackingBound.lean -/
section

open scoped BigOperators

namespace MO483107

/-- A bound on the accumulated increment discrepancies controls the
norm of the tracker independently of its convergence. -/
theorem norm_tracker_le_of_initial_eq {E : Type*} [NormedAddCommGroup E]
    (s σ : ℕ → E) (err : ℕ → ℝ) (hinit : s 0 = σ 0)
    (herr : ∀ n, ‖(s (n+1) - s n) - (σ (n+1) - σ n)‖ ≤ err n)
    (n : ℕ) :
    ‖σ n‖ ≤ ‖s n‖ + ∑ i ∈ Finset.range n, err i := by
  have hsum (k : ℕ) : ‖σ k - s k‖ ≤ ∑ i ∈ Finset.range k, err i := by
    induction k with
    | zero => simp [hinit]
    | succ k ih =>
      rw [show σ (k+1)-s (k+1) =
        (σ k-s k) - ((s (k+1)-s k) - (σ (k+1)-σ k)) by abel,
        Finset.sum_range_succ]
      exact (norm_sub_le _ _).trans (add_le_add ih (herr k))
  calc
    ‖σ n‖ = ‖s n + (σ n - s n)‖ := by congr 1; abel
    _ ≤ ‖s n‖ + ‖σ n - s n‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (hsum n)

end MO483107

end

/- IterationRates.lean -/
section

open Filter
open scoped Topology ENNReal BigOperators

namespace MO483107

noncomputable def iterationWidth (j : ℕ) : ℝ := (1/2)^j

noncomputable def iterationError (j : ℕ) : ℝ := (1/2)^(j+1)

noncomputable def iterationMass (j : ℕ) : ℝ≥0∞ := (2⁻¹)^j

theorem iterationWidth_pos (j : ℕ) : 0 < iterationWidth j := by
  unfold iterationWidth
  positivity

theorem iterationWidth_vanishes : Tendsto iterationWidth atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem iterationError_pos (j : ℕ) : 0 < iterationError j := by
  unfold iterationError
  positivity

theorem iterationError_hasSum : HasSum iterationError 1 := by
  have h := hasSum_geometric_two.mul_right (1/2)
  have h' := h.congr_fun (g := iterationError) fun j => by rw [iterationError, pow_succ]
  norm_num at h' ⊢
  exact h'

theorem iterationError_partial_sum_le (j : ℕ) :
    ∑ i ∈ Finset.range j, iterationError i ≤ 1 :=
  iterationError_hasSum.tsum_eq ▸ iterationError_hasSum.summable.sum_le_tsum _
    (fun i _ => (iterationError_pos i).le)

theorem iterationMass_ne_zero (j : ℕ) : iterationMass j ≠ 0 :=
  pow_ne_zero j (ENNReal.inv_ne_zero.2 (by simp : (2 : ℝ≥0∞) ≠ ⊤))

theorem iterationHalfMass_pos (j : ℕ) : 0 < iterationMass j / 2 :=
  ENNReal.div_pos (iterationMass_ne_zero j) (by simp)

end MO483107

end

/- IterationDriver.lean -/
section

open Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace NNReal ENNReal Classical BigOperators

namespace MO483107

private noncomputable abbrev stageGradient {n : ℕ} (S : SmoothStage n) : Euclid n → Gradient n :=
  fderiv ℝ S.value

private def zeroSmoothStage (n : ℕ) : SmoothStage n where
  value := 0
  smooth := contDiff_const
  periodic := fun _ _ => rfl
  derivative_lt_one := by intro x; simp
  depth := 0
  tracker := 0
  tracker_periodic := fun _ _ => rfl
  tracker_on_grid := fun _ _ _ => rfl

/-- One stage, with a uniform strict derivative bound and a positive budget
for the next change in function values. -/
private structure ControlledStage (n j : ℕ) where
  stage : SmoothStage n
  epoch : ℕ
  amplitude : ℝ
  amplitude_pos : 0 < amplitude
  lipschitz : ℝ≥0
  lipschitz_lt_one : (lipschitz : ℝ) < 1
  gradient_bound : ∀ x, ‖stageGradient stage x‖₊ ≤ lipschitz
  strict_budget : 2*amplitude ≤ (1-(lipschitz : ℝ))*iterationWidth j
  oscillation : ∀ x y, ‖y-x‖ < amplitude →
    ‖stageGradient stage y - stageGradient stage x‖ ≤ iterationWidth epoch

private theorem stageGradient_continuous {n : ℕ} (S : SmoothStage n) :
    Continuous (stageGradient S) :=
  S.smooth.continuous_fderiv (by simp)

private theorem stageGradient_periodic {n : ℕ} (S : SmoothStage n)
    (x : Euclid n) (z : Fin n → ℤ) :
    stageGradient S (x - integerVector z) = stageGradient S x :=
  fderiv_of_periodic (S.smooth.differentiable (by simp)) S.periodic x z

private theorem exists_controlled_stage {n j : ℕ} (S : SmoothStage n)
    (e : ℕ) (cap : ℝ) (hcap : 0 < cap) :
    ∃ C : ControlledStage n j, C.stage = S ∧ C.epoch = e ∧ C.amplitude ≤ cap := by
  let D := stageGradient S
  have hD : Continuous D := stageGradient_continuous S
  have hperiodic := stageGradient_periodic S
  obtain ⟨L,hL,hbound⟩ := exists_global_strict_bound hD hperiodic S.derivative_lt_one
  have hU := uniformContinuous_of_integerPeriod hD hperiodic
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuous_iff.mp hU
    (iterationWidth e) (iterationWidth_pos e)
  let strict := (1 - (L : ℝ)) * iterationWidth j / 2
  have hstrict : 0 < strict :=
    div_pos (mul_pos (sub_pos.mpr hL) (iterationWidth_pos _)) (by norm_num)
  let a := min cap (min d strict)
  have ha : 0 < a := lt_min hcap (lt_min hd hstrict)
  have ha₁ : a ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have ha₂ : a ≤ strict := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨S,e,a,ha,L,hL,hbound,?_,?_⟩,rfl,rfl,min_le_left _ _⟩
  · change a ≤ (1 - (L : ℝ)) * iterationWidth j / 2 at ha₂
    linarith
  · intro x y hxy
    have hdist : dist y x < d := by
      rw [dist_eq_norm]
      exact hxy.trans_le ha₁
    simpa only [dist_eq_norm] using (hclose hdist).le

private def goodControlledStage {n j : ℕ} (C : ControlledStage n j) : Prop :=
  unitMeasure n {x | ‖stageGradient C.stage x‖ < 1 - iterationWidth C.epoch} ≤ iterationMass C.epoch

private noncomputable def nextControlledEpoch {n j : ℕ} (C : ControlledStage n j) : ℕ :=
  if goodControlledStage C then C.epoch + 1 else C.epoch

private structure ControlledSuccessor {n j : ℕ} (t : Euclid n → Euclid n)
    (C : ControlledStage n j) (T : ControlledStage n (j+1)) : Prop where
  epoch_schedule : T.epoch = nextControlledEpoch C
  amplitude_decreases : T.amplitude ≤ C.amplitude / ((j+2 : ℕ) : ℝ)
  amplitude_bound : ∀ x, ‖T.stage.value x - C.stage.value x‖ ≤ C.amplitude
  gradient_increment : ∀ x, ‖stageGradient T.stage x - stageGradient C.stage x‖ ≤ iterationWidth C.epoch
  tracking : ∀ x, ‖(stageGradient T.stage x - stageGradient C.stage x) -
    innerSL ℝ (T.stage.tracker x - C.stage.tracker x)‖ ≤ iterationError j
  follows_tactic : ∀ x, ⟪t (C.stage.tracker x), T.stage.tracker x - C.stage.tracker x⟫ = 0
  bad_forces_change : ¬goodControlledStage C →
    iterationMass C.epoch / 2 <
      unitMeasure n {x | iterationWidth C.epoch / 4 ≤
        dist (stageGradient T.stage x) (stageGradient C.stage x)}

private theorem exists_controlled_successor {n j : ℕ} (hn : 2 ≤ n) (t : Euclid n → Euclid n)
    (C : ControlledStage n j) : ∃ T, ControlledSuccessor t C T := by
  obtain ⟨S,hamp,hinc,htrack,ht,hchange⟩ :=
    exists_stage_update hn C.stage t (iterationWidth_pos C.epoch) C.amplitude_pos
      (iterationError_pos j) (iterationMass_ne_zero C.epoch)
  have hcap : 0 < C.amplitude / ((j+2 : ℕ) : ℝ) :=
    div_pos C.amplitude_pos (by positivity)
  obtain ⟨T,hT,he,ha⟩ := exists_controlled_stage (j := j+1) S
    (nextControlledEpoch C) _ hcap
  refine ⟨T, ⟨he,ha,?_,?_,?_,?_,?_⟩⟩
  · simpa only [hT] using hamp
  · simpa only [hT] using hinc
  · simpa only [hT] using htrack
  · simpa only [hT] using ht
  · intro hb
    rw [hT]
    exact hchange (lt_of_not_ge hb)

private noncomputable def initialControlledStage (n : ℕ) : ControlledStage n 0 :=
  Classical.choose (exists_controlled_stage (j := 0) (zeroSmoothStage n) 0 1 zero_lt_one)

private theorem initialControlledStage_spec (n : ℕ) :
    (initialControlledStage n).stage = zeroSmoothStage n ∧ (initialControlledStage n).epoch = 0 :=
  let h := Classical.choose_spec (exists_controlled_stage (j := 0) (zeroSmoothStage n) 0 1 zero_lt_one)
  ⟨h.1,h.2.1⟩

private noncomputable def controlledStages {n : ℕ} (hn : 2 ≤ n)
    (t : ℕ → Euclid n → Euclid n) : (j : ℕ) → ControlledStage n j
  | 0 => initialControlledStage n
  | j+1 => Classical.choose (exists_controlled_successor hn (t j) (controlledStages hn t j))

private theorem controlledStages_step {n : ℕ} (hn : 2 ≤ n) (t : ℕ → Euclid n → Euclid n)
    (j : ℕ) : ControlledSuccessor (t j) (controlledStages hn t j) (controlledStages hn t (j+1)) :=
  Classical.choose_spec (exists_controlled_successor hn (t j) (controlledStages hn t j))

theorem exists_eikonal_iteration {n : ℕ} (hn : 2 ≤ n) : Nonempty (EikonalIteration n) := by
  obtain ⟨t,ht⟩ := exists_convergent_ball_tactic (E := Euclid n) (R := 2) (by norm_num)
  let C := controlledStages hn t
  let u (j : ℕ) := (C j).stage
  let D (j : ℕ) := stageGradient (u j)
  let σ (j : ℕ) (x : Euclid n) := innerSL ℝ ((u j).tracker x)
  have hnext (j : ℕ) : ControlledSuccessor (t j) (C j) (C (j+1)) :=
    controlledStages_step hn t j
  have hzero : u 0 = zeroSmoothStage n := (initialControlledStage_spec n).1
  have htrack (j : ℕ) (x : Euclid n) :
      ‖(D (j+1) x - D j x) - (σ (j+1) x - σ j x)‖ ≤ iterationError j := by
    have h := (hnext j).tracking x
    rw [map_sub] at h
    exact h
  have hRad (x : Euclid n) (j : ℕ) : ‖(u j).tracker x‖ ≤ 2 := by
    have hi : D 0 x = σ 0 x := by simp [D, σ, hzero, zeroSmoothStage]
    have hb := norm_tracker_le_of_initial_eq (fun j => D j x) (fun j => σ j x)
      iterationError hi (fun j => htrack j x) j
    change ‖innerSL ℝ ((u j).tracker x)‖ ≤ _ at hb
    rw [innerSL_apply_norm] at hb
    have hsum := iterationError_partial_sum_le j
    have hD : ‖D j x‖ < 1 := (u j).derivative_lt_one x
    linarith
  have hCauchy (x : Euclid n) : CauchySeq fun j => σ j x := by
    obtain ⟨l,_,hl⟩ := ht (fun j => (u j).tracker x) (hRad x) (fun j =>
      le_of_eq ((hnext j).follows_tactic x).symm)
    exact ((innerSL ℝ).continuous.continuousAt.tendsto.comp hl).cauchySeq
  refine ⟨{
    value := fun j => (u j).value
    gradient := D
    tracker := σ
    amplitude := fun j => (C j).amplitude
    trackingError := iterationError
    epoch := fun j => (C j).epoch
    width := iterationWidth
    stageLipschitz := fun j => (C j).lipschitz
    strictError := iterationWidth
    minimumChangeMass := fun k => iterationMass k / 2
    amplitude_pos := fun j => (C j).amplitude_pos
    amplitude_decreases := fun j => (hnext j).amplitude_decreases
    amplitude_bound := fun j => (hnext j).amplitude_bound
    differentiable_stage := fun j x => ((u j).smooth.differentiable (by simp) x).hasFDerivAt
    gradient_increment := ?_
    gradient_oscillation := fun j => (C j).oscillation
    gradient_bound := fun j => (C j).gradient_bound
    below_one := fun j => (C j).lipschitz_lt_one
    gradient_periodic := fun j => stageGradient_periodic (u j)
    gradient_continuous := fun j => stageGradient_continuous (u j)
    gradient_tracked := htrack
    tracker_converges := hCauchy
    error_summable := iterationError_hasSum.summable
    width_pos := iterationWidth_pos
    width_vanishes := iterationWidth_vanishes
    strictError_vanishes := iterationWidth_vanishes
    strict_budget := fun j => (C j).strict_budget
    initial_epoch := (initialControlledStage_spec n).2
    next_epoch := fun j => (hnext j).epoch_schedule
    mass_pos := iterationHalfMass_pos
    change_if_bad := ?_ }⟩
  · intro j x
    exact ((hnext j).gradient_increment x).trans
      (le_add_of_nonneg_right (iterationError_pos j).le)
  · intro j hb
    exact ((hnext j).bad_forces_change hb).le

/-- Every Euclidean dimension from two onward admits an everywhere differentiable
strict contraction whose derivative has norm one Lebesgue-almost everywhere. -/
theorem exists_eikonal_strict (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : Euclid n → ℝ, Differentiable ℝ f ∧
      (∀ᵐ x : Euclid n, ‖fderiv ℝ f x‖ = 1) ∧
      ∀ x y : Euclid n, x ≠ y → |f x - f y| < dist x y := by
  let _ := finiteMeasure_restrict_unitCell n
  obtain ⟨I⟩ := exists_eikonal_iteration hn
  exact I.exists_eikonal_strict

end MO483107

end

theorem OMA.solution : type_of% @OMA.S_mo_483107.main :=
  _root_.MO483107.exists_eikonal_strict
