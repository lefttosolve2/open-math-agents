import OMAStatements.S_mo_207503

namespace OMA.X_mo_207503

open OMA.S_mo_207503 MeasureTheory Metric Set Filter Topology
open scoped BigOperators ENNReal

instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev Q := ℚ_[3]
abbrev Tests := TestSpace 3
abbrev Dist := Tests →ₗ[ℝ] ℝ

noncomputable instance : MeasurableSpace Q := borel Q
instance : BorelSpace Q := ⟨rfl⟩

noncomputable def B (k : ℕ) : Set Q := closedBall 0 ((3 : ℝ)^k)

theorem mem_B (k : ℕ) (x : Q) : x ∈ B k ↔ ‖x‖ ≤ (3 : ℝ)^k := by
  simp [B, Metric.mem_closedBall, dist_zero_right]

theorem ball_compact (k : ℕ) : IsCompact (B k) := isCompact_closedBall _ _

theorem ball_measurable (k : ℕ) : MeasurableSet (B k) := isClosed_closedBall.measurableSet

theorem ball_mono : Monotone B := fun _ _ h => closedBall_subset_closedBall (pow_le_pow_right₀ (by norm_num) h)

theorem ball_add {k : ℕ} {x y : Q} (hx : x ∈ B k) (hy : y ∈ B k) : x+y ∈ B k := by
  exact (mem_B _ _).mpr ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((mem_B _ _).mp hx) ((mem_B _ _).mp hy)))

theorem ball_neg {k : ℕ} {x : Q} (hx : x ∈ B k) : -x ∈ B k := by
  simpa only [mem_B, norm_neg] using hx

theorem ball_translate {k : ℕ} {x : Q} (hx : x ∈ B k) (y : Q) : x+y ∈ B k ↔ y ∈ B k := by
  refine ⟨fun h => ?_, ball_add hx⟩
  simpa using ball_add (ball_neg hx) h

noncomputable def unitBall : TopologicalSpace.PositiveCompacts Q where
  carrier := B 0
  isCompact' := ball_compact 0
  interior_nonempty' := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (IsUltrametricDist.isClopen_closedBall 0 (by norm_num)).isOpen.mem_nhds (by simp)

noncomputable def μ : Measure Q := Measure.addHaarMeasure unitBall

instance : Measure.IsAddHaarMeasure μ := Measure.isAddHaarMeasure_addHaarMeasure _

instance : SigmaFinite μ := Measure.sigmaFinite_addHaarMeasure

theorem μ_unit : μ (B 0) = 1 := Measure.addHaarMeasure_self (K₀ := unitBall)

theorem norm_scale (k : ℕ) : ‖(3 : Q)^k‖ = ((3 : ℝ)^k)⁻¹ := by
  rw [norm_pow, show ‖(3 : Q)‖ = (3 : ℝ)⁻¹ from Padic.norm_p (p := 3), inv_pow]

noncomputable def center (k : ℕ) (i : Fin 3) : Q := (i.val : Q) / (3 : Q)^(k+1)

theorem scale_difference (k : ℕ) (i : Fin 3) (x : Q) :
    x ∈ closedBall (center k i) ((3 : ℝ)^k) ↔ ‖(3 : Q)^(k+1)*x - (i.val : Q)‖ ≤ (3 : ℝ)⁻¹ := by
  have hne : (3 : Q)^(k+1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have heq : (3 : Q)^(k+1)*x - (i.val : Q) = ((3 : Q)^(k+1))*(x - center k i) := by
    simp only [center, mul_sub, div_eq_mul_inv, mul_comm (i.val : Q), ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
  rw [Metric.mem_closedBall, dist_eq_norm, heq, norm_mul, norm_scale, inv_mul_le_iff₀ (by positivity)]
  rw [pow_succ]
  ring_nf

theorem center_mem (k : ℕ) (i : Fin 3) : center k i ∈ B (k+1) := by
  have hn : ‖(i.val : Q)‖ ≤ 1 := by
    simpa only [← PadicInt.coe_natCast, PadicInt.norm_def] using (PadicInt.norm_le_one (i.val : ℤ_[3]))
  rw [mem_B, center, norm_div, norm_scale, div_inv_eq_mul]
  exact mul_le_of_le_one_left (by positivity) hn

theorem scaled_int (k : ℕ) (x : Q) (hx : x ∈ B (k+1)) : ‖(3 : Q)^(k+1)*x‖ ≤ 1 := by
  rw [norm_mul, norm_scale, inv_mul_le_iff₀ (by positivity), mul_one]
  exact (mem_B _ _).mp hx

theorem ball_partition (k : ℕ) : B (k+1) = ⋃ i : Fin 3, closedBall (center k i) ((3 : ℝ)^k) := by
  ext x
  constructor
  · intro hx
    let z : ℤ_[3] := ⟨(3 : Q)^(k+1)*x, scaled_int k x hx⟩
    let i : Fin 3 := ⟨z.zmodRepr, z.zmodRepr_lt_p⟩
    have hd : (3 : ℤ_[3]) ∣ z - (i.val : ℤ_[3]) := by
      have h := z.sub_zmodRepr_mem
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
    obtain ⟨u, hu⟩ := hd
    have hsmall : ‖z - (i.val : ℤ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      rw [hu, norm_mul, show ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ from PadicInt.norm_p (p := 3)]
      exact mul_le_of_le_one_right (by positivity) u.norm_le_one
    have hsmall' : ‖(3 : Q)^(k+1)*x - (i.val : Q)‖ ≤ (3 : ℝ)⁻¹ := by
      simpa only [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] using hsmall
    exact mem_iUnion.mpr ⟨i, (scale_difference k i x).mpr hsmall'⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hB : x - center k i ∈ B k := by
      exact (mem_B _ _).mpr (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hi)
    have hAdd := ball_add (ball_mono (Nat.le_succ k) hB) (center_mem k i)
    simpa only [sub_add_cancel] using hAdd

theorem ball_partition_disjoint (k : ℕ) :
    Pairwise (fun i j : Fin 3 => Disjoint (closedBall (center k i) ((3 : ℝ)^k)) (closedBall (center k j) ((3 : ℝ)^k))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  have hx : x ∈ B (k+1) := by
    rw [ball_partition]
    exact mem_iUnion.mpr ⟨i, hi⟩
  let z : ℤ_[3] := ⟨(3 : Q)^(k+1)*x, scaled_int k x hx⟩
  have hz (l : Fin 3) (hl : x ∈ closedBall (center k l) ((3 : ℝ)^k)) : z.zmodRepr = l.val := by
    apply z.zmodRepr_unique l.val l.isLt
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    have h := (scale_difference k l x).mp hl
    have h' : ‖z - (l.val : ℤ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      simpa only [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] using h
    exact h'.trans_lt (by norm_num)
  exact hij (Fin.ext ((hz i hi).symm.trans (hz j hj)))

theorem measure_ball_center (k : ℕ) (x : Q) : μ (closedBall x ((3 : ℝ)^k)) = μ (B k) := by
  have he : B k = (x + ·) ⁻¹' closedBall x ((3 : ℝ)^k) := by
    ext y
    simp [B, Metric.mem_closedBall, dist_eq_norm]
  rw [he, measure_preimage_add]

theorem haar_ball (k : ℕ) : μ (B k) = (3 : ℝ≥0∞)^k := by
  induction k with
  | zero => simpa using μ_unit
  | succ k ih =>
    rw [ball_partition k, measure_iUnion (ball_partition_disjoint k)
      (fun _ => isClosed_closedBall.measurableSet)]
    simp_rw [measure_ball_center, ih]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    norm_num [mul_comm]

def Supported (k : ℕ) (φ : Tests) : Prop := ∀ x ∉ B k, φ.val x = 0

theorem supported_mono {i j : ℕ} (hij : i ≤ j) {φ : Tests} (hi : Supported i φ) :
    Supported j φ := fun x hx => hi x (fun h => hx (ball_mono hij h))

theorem exists_supported (φ : Tests) : ∃ k : ℕ, Supported k φ := by
  obtain ⟨R, hR⟩ := φ.prop.2.isBounded.subset_closedBall (0 : Q)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 3)
  exact ⟨k, fun x hx => image_eq_zero_of_notMem_tsupport
    (fun h => hx (closedBall_subset_closedBall hk.le (hR h)))⟩

noncomputable def integralDist (ν : Measure Q) [IsLocallyFiniteMeasure ν] : Dist where
  toFun φ := ∫ x, φ.val x ∂ν
  map_add' f g := by
    apply integral_add
    · exact f.prop.1.continuous.integrable_of_hasCompactSupport f.prop.2
    · exact g.prop.1.continuous.integrable_of_hasCompactSupport g.prop.2
  map_smul' c f := integral_const_mul c f.val

noncomputable def I : Dist := integralDist μ

noncomputable def L (k : ℕ) : Dist := ((3 : ℝ)^k)⁻¹ • integralDist (μ.restrict (B k))

theorem L_apply (k : ℕ) (φ : Tests) : L k φ = ((3 : ℝ)^k)⁻¹ * ∫ x in B k, φ.val x ∂μ := rfl

theorem L_supported {k : ℕ} {φ : Tests} (h : Supported k φ) :
    L k φ = ((3 : ℝ)^k)⁻¹ * I φ := by
  rw [L_apply, setIntegral_eq_integral_of_forall_compl_eq_zero h]
  rfl

theorem inner_supported (k : ℕ) (φ : Tests) (x : Q) :
    Supported k (innerTest k φ x) := by
  intro y hy
  exact indicator_of_notMem hy (fun z : Q => φ.val (x+z))

noncomputable def A (j : ℕ) (φ : Tests) : Tests := outerTest (L j) j φ

theorem L_inner {i k : ℕ} (hik : i ≤ k) (φ : Tests) (x : Q) :
    L i (innerTest k φ x) = ((3 : ℝ)^i)⁻¹ * ∫ y in B i, φ.val (x+y) ∂μ := by
  rw [L_apply]
  congr 1
  apply setIntegral_congr_fun (ball_measurable i)
  intro y hy
  exact indicator_of_mem (ball_mono hik hy) (fun z : Q => φ.val (x+z))

theorem A_apply (i : ℕ) (φ : Tests) (x : Q) :
    (A i φ).val x = ((3 : ℝ)^i)⁻¹ * ∫ y in B i, φ.val (x+y) ∂μ :=
  L_inner le_rfl φ x

theorem A_supported {i k : ℕ} {φ : Tests} (h : Supported k φ) :
    Supported (max i k) (A i φ) := by
  intro x hx
  rw [A_apply]
  have hz : (∫ y in B i, φ.val (x+y) ∂μ) = 0 := by
    have he : (∫ y in B i, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← he]
    apply setIntegral_congr_fun (ball_measurable i)
    intro y hy
    apply h
    intro hxy
    have hxy' := ball_mono (le_max_right i k) hxy
    have hy' := ball_mono (le_max_left i k) hy
    apply hx
    simpa using ball_add hxy' (ball_neg hy')
  rw [hz, mul_zero]

theorem shift_integral {j : ℕ} {a : Q} (ha : a ∈ B j) (f : Q → ℝ) :
    ∫ y in B j, f (a+y) ∂μ = ∫ y in B j, f y ∂μ := by
  rw [← integral_indicator (ball_measurable j), ← integral_indicator (ball_measurable j)]
  have h : (B j).indicator (fun y => f (a+y)) = fun y => (B j).indicator f (a+y) := by
    funext y
    by_cases hy : y ∈ B j
    · rw [indicator_of_mem hy, indicator_of_mem ((ball_translate ha y).mpr hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt (ball_translate ha y).mp hy)]
  rw [h, integral_add_left_eq_self]

theorem raw_average_le {i j : ℕ} (hij : i ≤ j) (φ : Tests) :
    (∫ x in B i, ∫ y in B j, φ.val (x+y) ∂μ ∂μ) =
      (3 : ℝ)^i * ∫ y in B j, φ.val y ∂μ := by
  calc
    _ = ∫ _x in B i, ∫ y in B j, φ.val y ∂μ ∂μ := by
      apply setIntegral_congr_fun (ball_measurable i)
      exact fun x hx => shift_integral (ball_mono hij hx) φ.val
    _ = _ := by
      rw [integral_const, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        haar_ball, ENNReal.toReal_pow]
      simp [smul_eq_mul]

theorem raw_average_swap (i j : ℕ) (φ : Tests) :
    (∫ x in B i, ∫ y in B j, φ.val (x+y) ∂μ ∂μ) =
      ∫ y in B j, ∫ x in B i, φ.val (y+x) ∂μ ∂μ := by
  have hi : Integrable (fun xy : Q × Q => φ.val (xy.1+xy.2))
      ((μ.restrict (B i)).prod (μ.restrict (B j))) := by
    rw [Measure.prod_restrict]
    exact (φ.prop.1.continuous.comp (continuous_fst.add continuous_snd)).continuousOn.integrableOn_compact
      ((ball_compact i).prod (ball_compact j))
  simpa only [add_comm] using integral_integral_swap (f := fun x y : Q => φ.val (x+y)) hi

theorem L_average (i j : ℕ) (φ : Tests) : L i (A j φ) = L (max i j) φ := by
  rw [L_apply, L_apply]
  simp_rw [A_apply, integral_const_mul]
  by_cases h : i ≤ j
  · rw [raw_average_le h, max_eq_right h]
    field_simp
  · rw [raw_average_swap, raw_average_le (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    field_simp

theorem I_average (j : ℕ) (φ : Tests) : I (A j φ) = I φ := by
  obtain ⟨k, hk⟩ := exists_supported φ
  let m := max j k
  have h := L_average m j φ
  rw [max_eq_left (le_max_left j k), L_supported (A_supported (i := j) hk),
    L_supported (supported_mono (le_max_right j k) hk)] at h
  exact mul_left_cancel₀ (by positivity) h

noncomputable def D (j : ℕ) : Dist := L j - L (j+1)

noncomputable def tailCoeff (r : ℝ) : ℝ := 2 / (3-r)

noncomputable def approx (r : ℝ) (k : ℕ) : Dist :=
  (∑ j ∈ Finset.range k, r^j • D j) + (tailCoeff r * r^k) • L k

theorem L_succ_supported {k : ℕ} {φ : Tests} (h : Supported k φ) :
    L (k+1) φ = L k φ / 3 := by
  rw [L_supported (supported_mono (Nat.le_succ k) h), L_supported h, pow_succ]
  field_simp

theorem partial_step (r : ℝ) (hr : r ≠ 3) {k : ℕ} {φ : Tests} (h : Supported k φ) :
    approx r (k+1) φ = approx r k φ := by
  simp only [approx, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    D, LinearMap.sub_apply, pow_succ, L_succ_supported h]
  have hne : (3 : ℝ) - r ≠ 0 := sub_ne_zero.mpr hr.symm
  unfold tailCoeff
  field_simp; ring

theorem partial_stable (r : ℝ) (hr : r ≠ 3) {i j : ℕ} (hij : i ≤ j)
    {φ : Tests} (hi : Supported i φ) : approx r j φ = approx r i φ := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (partial_step r hr (supported_mono hj hi)).trans ih

noncomputable def weightedValue (r : ℝ) (φ : Tests) : ℝ := by
  classical
  exact approx r (Nat.find (exists_supported φ)) φ

theorem weightedValue_at {r : ℝ} (hr : r ≠ 3) {k : ℕ} {φ : Tests} (h : Supported k φ) :
    weightedValue r φ = approx r k φ := by
  classical
  unfold weightedValue
  exact (partial_stable r hr (Nat.find_min' (exists_supported φ) h) (Nat.find_spec (exists_supported φ))).symm

noncomputable def weighted (r : ℝ) (hr : r ≠ 3) : Dist where
  toFun := weightedValue r
  map_add' f g := by
    obtain ⟨i, hi⟩ := exists_supported f
    obtain ⟨j, hj⟩ := exists_supported g
    let k := max i j
    have hf : Supported k f := supported_mono (le_max_left i j) hi
    have hg : Supported k g := supported_mono (le_max_right i j) hj
    have hfg : Supported k (f + g) := by
      intro x hx
      change f.val x + g.val x = 0
      rw [hf x hx, hg x hx, add_zero]
    rw [weightedValue_at hr hfg, weightedValue_at hr hf, weightedValue_at hr hg, map_add]
  map_smul' c f := by
    obtain ⟨k, hk⟩ := exists_supported f
    have hcf : Supported k (c • f) := by
      intro x hx
      change c * f.val x = 0
      rw [hk x hx, mul_zero]
    rw [weightedValue_at hr hcf, weightedValue_at hr hk, map_smul]
    rfl

set_option maxHeartbeats 800000 in
theorem weighted_at {r : ℝ} (hr : r ≠ 3) {k : ℕ} {φ : Tests} (h : Supported k φ) :
    weighted r hr φ = approx r k φ := by
  change weightedValue r φ = approx r k φ
  exact weightedValue_at hr h

def eval (x : Q) : Dist where
  toFun φ := φ.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_apply (x : Q) (φ : Tests) : eval x φ = φ.val x := rfl

theorem outer_weighted (r : ℝ) (hr : r ≠ 3) (k : ℕ) (φ : Tests) :
    outerTest (weighted r hr) k φ =
      (∑ j ∈ Finset.range k, r^j • (A j φ - A (j+1) φ)) + (tailCoeff r * r^k) • A k φ := by
  apply Subtype.ext
  funext x
  change weighted r hr (innerTest k φ x) =
    eval x ((∑ j ∈ Finset.range k, r^j • (A j φ - A (j+1) φ)) + (tailCoeff r * r^k) • A k φ)
  rw [weighted_at hr (inner_supported k φ x)]
  simp only [approx, map_add, map_sum, map_smul, map_sub, eval_apply, smul_eq_mul,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, D]
  have he (j : ℕ) (hj : j ≤ k) : L j (innerTest k φ x) = (A j φ).val x :=
    (L_inner hj φ x).trans (A_apply j φ x).symm
  rw [he k le_rfl]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hk := Finset.mem_range.mp hj
  rw [he j hk.le, he (j+1) (Nat.succ_le_of_lt hk)]

theorem D_average_diff (i j : ℕ) (φ : Tests) :
    D i (A j φ - A (j+1) φ) = if i = j then D j φ else 0 := by
  simp only [D, LinearMap.sub_apply, map_sub, L_average]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne,
      max_eq_right h.le, max_eq_right (by omega : i ≤ j+1),
      max_eq_right (by omega : i+1 ≤ j), max_eq_right (by omega : i+1 ≤ j+1)]
    ring
  · simp
  · rw [if_neg h.ne', max_eq_left h.le, max_eq_left (by omega : j+1 ≤ i),
      max_eq_left (by omega : j ≤ i+1), max_eq_left (by omega : j+1 ≤ i+1)]
    ring

theorem weighted_average_diff {r : ℝ} (hr : r ≠ 3) {j k : ℕ} (hj : j < k)
    {φ : Tests} (hφ : Supported k φ) :
    weighted r hr (A j φ - A (j+1) φ) = r^j * D j φ := by
  have ha : Supported k (A j φ) := supported_mono (max_le hj.le le_rfl) (A_supported hφ)
  have hb : Supported k (A (j+1) φ) :=
    supported_mono (max_le (Nat.succ_le_of_lt hj) le_rfl) (A_supported hφ)
  have hdiff : Supported k (A j φ - A (j+1) φ) := by
    intro x hx
    change (A j φ).val x - (A (j+1) φ).val x = 0
    rw [ha x hx, hb x hx, sub_self]
  rw [weighted_at hr hdiff]
  simp only [approx, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [map_sub, L_average, L_average, max_eq_left hj.le, max_eq_left (Nat.succ_le_of_lt hj),
    sub_self, mul_zero, add_zero]
  simp_rw [D_average_diff, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq', Finset.mem_range.mpr hj]

theorem weighted_last_average {r : ℝ} (hr : r ≠ 3) {k : ℕ}
    {φ : Tests} (hφ : Supported k φ) :
    weighted r hr (A k φ) = (tailCoeff r * r^k) * L k φ := by
  have hA : Supported k (A k φ) := by simpa only [max_self] using A_supported (i := k) hφ
  rw [weighted_at hr hA]
  simp only [approx, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    D, LinearMap.sub_apply, L_average, max_self]
  rw [Finset.sum_eq_zero, zero_add]
  intro i hi
  have hik := Finset.mem_range.mp hi
  rw [max_eq_right hik.le, max_eq_right (Nat.succ_le_of_lt hik), sub_self, mul_zero]

theorem sum_D (k : ℕ) (φ : Tests) :
    (∑ j ∈ Finset.range k, D j φ) = L 0 φ - L k φ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, D, LinearMap.sub_apply]; ring

theorem weighted_composition {r s : ℝ} (hr : r ≠ 3) (hs : s ≠ 3) (hrs : r*s = 1)
    {k : ℕ} {φ : Tests} (hφ : Supported k φ) :
    weighted s hs (outerTest (weighted r hr) k φ) =
      L 0 φ + (tailCoeff r * tailCoeff s - 1) * L k φ := by
  rw [outer_weighted, map_add, map_sum, map_smul, smul_eq_mul, weighted_last_average hs hφ]
  have hh : (∑ j ∈ Finset.range k, weighted s hs (r^j • (A j φ - A (j+1) φ))) =
      ∑ j ∈ Finset.range k, D j φ := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [map_smul, smul_eq_mul, weighted_average_diff hs (Finset.mem_range.mp hj) hφ,
      ← mul_assoc, ← mul_pow, hrs, one_pow, one_mul]
  rw [hh, sum_D]
  have hpow : r^k * s^k = 1 := by rw [← mul_pow, hrs, one_pow]
  calc
    _ = L 0 φ - L k φ + (tailCoeff r * tailCoeff s) * (r^k*s^k) * L k φ := by ring
    _ = _ := by rw [hpow]; ring

theorem I_outer_weighted (r : ℝ) (hr : r ≠ 3) (k : ℕ) (φ : Tests) :
    I (outerTest (weighted r hr) k φ) = (tailCoeff r * r^k) * I φ := by
  rw [outer_weighted, map_add, map_sum, map_smul, smul_eq_mul, I_average,
    Finset.sum_eq_zero, zero_add]
  intro j hj
  rw [map_smul, smul_eq_mul, map_sub, I_average, I_average, sub_self, mul_zero]

theorem conv_I_weighted : IsConv I (weighted (1/2) (by norm_num)) 0 := by
  intro φ
  simp_rw [I_outer_weighted, LinearMap.zero_apply]
  have h : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  simpa using (h.const_mul (tailCoeff (1/2))).mul_const (I φ)

theorem conv_zero (g : Dist) : IsConv 0 g 0 := by
  intro φ
  simp only [LinearMap.zero_apply, tendsto_const_nhds]

theorem conv_weighted : IsConv (weighted (1/2) (by norm_num)) (weighted 2 (by norm_num)) (L 0) := by
  intro φ
  have hpow : Tendsto (fun k : ℕ => (1/3 : ℝ)^k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hprod : Tendsto
      (fun k => L 0 φ + (tailCoeff 2 * tailCoeff (1/2) - 1) * ((1/3 : ℝ)^k * I φ))
      atTop (nhds (L 0 φ)) := by
    simpa using tendsto_const_nhds.add
      ((hpow.mul_const (I φ)).const_mul (tailCoeff 2 * tailCoeff (1/2) - 1))
  apply hprod.congr'
  obtain ⟨j, hj⟩ := exists_supported φ
  filter_upwards [eventually_ge_atTop j] with k hk
  have hφ := supported_mono hk hj
  rw [weighted_composition (by norm_num) (by norm_num) (by norm_num) hφ,
    L_supported hφ, ← inv_pow]
  simp only [one_div]

theorem conv_I_L : IsConv I (L 0) I := by
  intro φ
  have h (k : ℕ) : outerTest (L 0) k φ = A 0 φ := by
    apply Subtype.ext
    funext x
    exact (L_inner (Nat.zero_le k) φ x).trans (A_apply 0 φ x).symm
  simp only [h, I_average, tendsto_const_nhds]

noncomputable def unitTest : Tests :=
  ⟨(B 0).indicator (fun _ : Q => (1 : ℝ)), by
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hc : IsClopen (B 0) := IsUltrametricDist.isClopen_closedBall _ (by norm_num)
      by_cases hx : x ∈ B 0
      · filter_upwards [hc.isOpen.mem_nhds hx] with y hy
        rw [indicator_of_mem hy, indicator_of_mem hx]
      · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
        rw [indicator_of_notMem hy, indicator_of_notMem hx]
    · exact HasCompactSupport.of_support_subset_isCompact (ball_compact 0) support_indicator_subset⟩

theorem I_ne_zero : I ≠ 0 := by
  have h : I unitTest = 1 := by
    change ∫ x, (B 0).indicator (1 : Q → ℝ) x ∂μ = _
    rw [integral_indicator_one (ball_measurable 0), measureReal_def, μ_unit, ENNReal.toReal_one]
  intro he
  rw [he, LinearMap.zero_apply] at h
  norm_num at h

end OMA.X_mo_207503

theorem OMA.solution : type_of% @OMA.S_mo_207503.main := by
  intro h
  open OMA.X_mo_207503 in
  exact I_ne_zero (h 3 I (weighted (1/2) (by norm_num)) (weighted 2 (by norm_num))
    0 (L 0) 0 I conv_I_weighted (conv_zero _) conv_weighted conv_I_L).symm
