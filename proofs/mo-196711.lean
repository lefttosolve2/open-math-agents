import OMAStatements.S_mo_196711

-- Credit: @skycreeper233
namespace OMA.OneSidedBrownian

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

lemma normal_nonnegative {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    1 ≤ 2 * P {ω | 0 ≤ X ω} := by
  have heq : P {ω | X ω ≤ 0} = P {ω | 0 ≤ X ω} := by
    have hn := (gaussianReal_neg hX).measure_eq (p := fun x => 0 ≤ x) measurableSet_Ici
    have hp := hX.measure_eq (p := fun x => 0 ≤ x) measurableSet_Ici
    simpa using hn.trans (by simpa using hp.symm)
  have hcov : {ω | X ω ≤ 0} ∪ {ω | 0 ≤ X ω} = univ := by
    ext ω
    simp [le_total (X ω) 0]
  have h := measure_union_le (μ := P) {ω | X ω ≤ 0} {ω | 0 ≤ X ω}
  simpa [hcov, heq, two_mul] using h

omit [IsProbabilityMeasure P] in
lemma gaussian_upper {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a)
    (hB : IsPreBrownianReal B P) :
    P {ω | a < B T ω} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2) / (2 * T))) := by
  have hv : 0 < (T : ℝ) := by exact_mod_cast hT
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 T) (X := id) a
    (div_nonneg ha hv.le) (integrable_exp_mul_gaussianReal (a / T))
  rw [mgf_id_gaussianReal, ← Real.exp_add] at h
  have he : -(a / (T : ℝ)) * a + T * (a / T) ^ 2 / 2 = -(a ^ 2) / (2 * T) := by
    field_simp
    ring
  simp only [zero_mul, zero_add] at h
  rw [he] at h
  refine (measure_mono (show {ω | a < B T ω} ⊆ {ω | a ≤ B T ω} from fun ω hx => le_of_lt (show a < B T ω from hx))).trans ?_
  rw [(hB.hasLaw_eval T).measure_eq (p := fun x => a ≤ x) measurableSet_Ici,
    ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

/-- A first crossing on a finite time set costs at most twice the terminal tail. -/
lemma maximal_finite (hB : IsPreBrownianReal B P) (T : ℝ≥0) (a : ℝ)
    (S : Finset ℝ≥0) (hS : ∀ t ∈ S, t ≤ T) :
    P {ω | ∃ t ∈ S, a < B t ω} ≤ 2 * P {ω | a < B T ω} := by
  classical
  let hit (t : ℝ≥0) : Set Ω := {ω | a < B t ω ∧
    ∀ s : S, (s : ℝ≥0) < t → B s ω ≤ a}
  let keep (t : ℝ≥0) := hit t ∩ {ω | 0 ≤ B T ω - B t ω}
  have split (t : ℝ≥0) (ht : t ∈ S) :
      P (keep t) = P (hit t) * P {ω | 0 ≤ B T ω - B t ω} := by
    let A : Set (Iic t → ℝ) := {x | a < x ⟨t, mem_Iic.mpr le_rfl⟩ ∧
      ∀ s : S, ∀ hs : (s : ℝ≥0) < t, x ⟨s, hs.le⟩ ≤ a}
    let D : Set (ℝ≥0 → ℝ) := {x | 0 ≤ x (T - t)}
    have hA : MeasurableSet A := by
      apply (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
      change MeasurableSet {x : Iic t → ℝ | ∀ s : S, ∀ hs : (s : ℝ≥0) < t, x ⟨s, hs.le⟩ ≤ a}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs =>
        measurableSet_le (measurable_pi_apply _) measurable_const
    have hD : MeasurableSet D := measurableSet_le measurable_const (measurable_pi_apply _)
    have h := (hB.indepFun_shift t).symm.measure_inter_preimage_eq_mul A D hA hD
    have he : t + (T - t) = T := by exact add_tsub_cancel_of_le (hS t ht)
    change P (hit t ∩ {ω | 0 ≤ B (t + (T - t)) ω - B t ω}) =
      P (hit t) * P {ω | 0 ≤ B (t + (T - t)) ω - B t ω} at h
    simpa only [keep, he] using h
  have hit_meas (t : ℝ≥0) : NullMeasurableSet (hit t) P := by
    apply (nullMeasurableSet_lt aemeasurable_const (hB.aemeasurable t)).inter
    change NullMeasurableSet {ω | ∀ s : S, (s : ℝ≥0) < t → B s ω ≤ a} P
    simp only [Set.ofPred_forall]
    exact NullMeasurableSet.iInter fun s => NullMeasurableSet.iInter fun _ =>
      nullMeasurableSet_le (hB.aemeasurable _) aemeasurable_const
  have keep_meas (t : ℝ≥0) : NullMeasurableSet (keep t) P :=
    (hit_meas t).inter (nullMeasurableSet_le aemeasurable_const
      ((hB.aemeasurable T).sub (hB.aemeasurable t)))
  have disj : Set.PairwiseDisjoint (S : Set ℝ≥0) keep := by
    intro s hs t ht hne
    apply Set.disjoint_left.mpr
    intro ω hws hwt
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge (hwt.1.2 ⟨s, hs⟩ h)) hws.1.1
    · exact (not_lt_of_ge (hws.1.2 ⟨t, ht⟩ h)) hwt.1.1
  have hcover : {ω | ∃ t ∈ S, a < B t ω} ⊆ ⋃ t ∈ S, hit t := by
    rintro ω ⟨t, ht, hgt⟩
    let J := S.filter fun s => a < B s ω
    have hj : J.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hgt⟩⟩
    have hm := Finset.mem_filter.mp (J.min'_mem hj)
    refine mem_iUnion₂.mpr ⟨_, hm.1, hm.2, fun s hs => ?_⟩
    by_contra! h
    exact (not_lt_of_ge (J.min'_le s (Finset.mem_filter.mpr ⟨s.property, h⟩))) hs
  calc
    _ ≤ ∑ t ∈ S, P (hit t) := (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ t ∈ S, 2 * P (keep t) := by
      apply Finset.sum_le_sum
      intro t ht
      have hp := normal_nonnegative (hB.hasLaw_sub T t)
      rw [split t ht]
      calc
        P (hit t) = P (hit t) * 1 := (mul_one _).symm
        _ ≤ P (hit t) * (2 * P {ω | 0 ≤ B T ω - B t ω}) := mul_le_mul_right hp _
        _ = _ := by ac_rfl
    _ = 2 * P (⋃ t ∈ S, keep t) := by
      rw [measure_biUnion_finset₀ (fun _i hi _j hj hij => (disj hi hj hij).aedisjoint)
        (fun t _ => keep_meas t), Finset.mul_sum]
    _ ≤ _ := by
      gcongr
      rintro ω hw
      obtain ⟨t, _, h⟩ := mem_iUnion₂.mp hw
      exact lt_of_lt_of_le h.1.1 (sub_nonneg.mp h.2)

lemma maximal_compact (hB : IsBrownianReal B P) (T : ℝ≥0) (a : ℝ) :
    P {ω | ∃ t ≤ T, a < B t ω} ≤ 2 * P {ω | a < B T ω} := by
  classical
  let : Nonempty (Iic T) := ⟨⟨T, mem_Iic.mpr le_rfl⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (Iic T)
  let G (n : ℕ) := (Finset.range n).image fun k => (q k : ℝ≥0)
  let E (n : ℕ) := {ω | ∃ t ∈ G n, a < B t ω}
  have inc : Monotone E := by
    rintro i j hij ω ⟨t, ht, h⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨_, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hij), rfl⟩, h⟩
  have cov : {ω | ∃ t ≤ T, a < B t ω} ≤ᵐ[P] ⋃ n, E n := by
    filter_upwards [hB.cont] with ω hc
    rintro ⟨t, ht, ha⟩
    by_contra h
    have hle (i : ℕ) : B (q i) ω ≤ a := by
      by_contra! hi
      exact h (mem_iUnion.mpr ⟨i+1, _, Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩, hi⟩)
    exact (not_lt_of_ge (hq.induction_on (p := fun s => B s ω ≤ a) ⟨t, ht⟩
      (isClosed_le (hc.comp continuous_subtype_val) continuous_const) hle)) ha
  refine (measure_mono_ae cov).trans ?_
  rw [inc.measure_iUnion]
  apply iSup_le
  intro n
  apply maximal_finite hB.toIsPreBrownianReal T a (G n)
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  exact (q i).property

lemma maximal_tail (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | ∃ t ≤ T, a < B t ω} ≤ 2 * ENNReal.ofReal (Real.exp (-(a ^ 2) / (2 * T))) :=
  (maximal_compact hB T a).trans (mul_le_mul_right (gaussian_upper hT ha hB.toIsPreBrownianReal) _)

/-- The fast increment scale. -/
noncomputable def gauge (h : ℝ≥0) : ℝ :=
  Real.sqrt (2 * (h : ℝ) * Real.log (1 / (h : ℝ)))

lemma gauge_pos {h : ℝ≥0} (h0 : 0 < h) (h1 : h < 1) : 0 < gauge h := by
  have hp : (0 : ℝ) < h := by exact_mod_cast h0
  have hl : (h : ℝ) < 1 := by exact_mod_cast h1
  exact Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) hp)
    (Real.log_pos ((one_lt_div hp).2 hl)))

lemma gauge_shell {q h : ℝ≥0} (hq : 0 < q) (hq1 : q ≤ 1) (k : ℕ)
    (hl : q ^ (k + 1) ≤ h) (hu : h ≤ q ^ k) :
    Real.sqrt (q : ℝ) * gauge (q ^ k) ≤ gauge h := by
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  have q1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have lo : (q : ℝ) ^ k * q ≤ h := by exact_mod_cast (show q ^ k * q ≤ h by simpa [pow_succ] using hl)
  have hi : (h : ℝ) ≤ (q : ℝ) ^ k := by exact_mod_cast hu
  have hp : (0 : ℝ) < h := (mul_pos (pow_pos qp _) qp).trans_le lo
  have qk := pow_pos qp k
  have ln0 : 0 ≤ Real.log (1 / (q : ℝ) ^ k) :=
    Real.log_nonneg ((one_le_div qk).2 (pow_le_one₀ qp.le q1))
  have lnle : Real.log (1 / (q : ℝ) ^ k) ≤ Real.log (1 / (h : ℝ)) :=
    Real.log_le_log (div_pos one_pos qk) (one_div_le_one_div_of_le hp hi)
  simp only [gauge, NNReal.coe_pow, ← Real.sqrt_mul qp.le]
  apply Real.sqrt_le_sqrt
  calc
    (q : ℝ) * (2 * (q : ℝ) ^ k * Real.log (1 / (q : ℝ) ^ k)) =
      (2 * ((q : ℝ) ^ k * q)) * Real.log (1 / (q : ℝ) ^ k) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left lo (by norm_num)) lnle ln0 (by positivity)

lemma scaled_tail (hB : IsBrownianReal B P) {q c : ℝ≥0} (hq : 0 < q) (hq1 : q ≤ 1)
    (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    P {ω | ∃ s ≤ c * q ^ k, A * gauge (q ^ k) < B s ω} ≤
      2 * (ENNReal.ofReal (Real.exp (Real.log (q : ℝ) * A ^ 2 / (c : ℝ)))) ^ k := by
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  have q1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have cp : (0 : ℝ) < c := by exact_mod_cast hc
  have qk := pow_pos qp k
  have ln0 : 0 ≤ Real.log (1 / (q : ℝ) ^ k) :=
    Real.log_nonneg ((one_le_div qk).2 (pow_le_one₀ qp.le q1))
  have hb := maximal_tail hB (a := A * gauge (q ^ k)) (mul_pos hc (pow_pos hq k))
    (mul_nonneg hA (Real.sqrt_nonneg _))
  apply hb.trans_eq
  congr 1
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  simp only [gauge, NNReal.coe_pow, NNReal.coe_mul, mul_pow]
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) qk.le) ln0)]
  rw [one_div, Real.log_inv, Real.log_pow]
  field_simp

lemma origin_down_control (hB : IsBrownianReal B P) (η : ℝ≥0) (hη : 0 < η) :
    ∃ r ∈ Ioo (0 : ℝ≥0) 1,
      P {ω | ∃ h ∈ Ioo 0 r, ratio B ω 0 h < -(1 / 2 : ℝ)} ≤ (η : ℝ≥0∞) := by
  let q : ℝ≥0 := 1 / 2
  have hq : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  let A := Real.sqrt (q : ℝ) / 2
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have ha : 0 < A := half_pos (Real.sqrt_pos.2 hp)
  let p := ENNReal.ofReal (Real.exp (Real.log (q : ℝ) * A ^ 2))
  have hp1 : p < 1 := by
    have hln := Real.log_neg hp (show (q : ℝ) < 1 by exact_mod_cast hq1)
    exact ENNReal.ofReal_lt_one.2
      (show Real.exp (Real.log (q : ℝ) * A ^ 2) < 1 by
        rw [Real.exp_lt_one_iff]
        exact mul_neg_of_neg_of_pos hln (sq_pos_of_pos ha))
  let E (k : ℕ) : Set Ω := {ω | ∃ s ≤ q ^ k, A * gauge (q ^ k) < -(B (0 + s) ω - B 0 ω)}
  have hE (k : ℕ) : P (E k) ≤ 2 * p ^ k := by
    simpa [E, p] using scaled_tail (hB.shift 0).neg hq hq1.le
      (c := (1 : ℝ≥0)) one_pos ha.le k
  have hfin : (∑' k : ℕ, 2 * p ^ k) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) (tsum_geometric_lt_top.mpr hp1).ne
  have ht := ENNReal.tendsto_sum_nat_add (fun k : ℕ => 2 * p ^ k) hfin
  have hη' : (0 : ℝ≥0∞) < η := by exact_mod_cast hη
  obtain ⟨K, hK, htail⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hη'))).exists
  have hr1 : q ^ K < 1 := pow_lt_one₀ hq.le hq1 (by omega)
  refine ⟨q ^ K, ⟨pow_pos hq _, hr1⟩, ?_⟩
  have cover : {ω | ∃ h ∈ Ioo 0 (q ^ K), ratio B ω 0 h < -(1 / 2 : ℝ)} ⊆ ⋃ j : ℕ, E (j + K) := by
    rintro ω ⟨h, hh, hbad⟩
    obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hh.1 (hh.2.trans hr1).le hq hq1
    have hk : K ≤ k := by
      by_contra! hn
      have H : q ^ K ≤ q ^ (k+1) := pow_le_pow_of_le_one hq.le hq1.le (by omega)
      exact (not_lt_of_ge (H.trans hlo.le)) hh.2
    have hg := gauge_shell hq hq1.le k hlo.le hhi
    have hb := (div_lt_iff₀ (gauge_pos hh.1 (hh.2.trans hr1))).mp hbad
    apply mem_iUnion.mpr
    refine ⟨k - K, ?_⟩
    rw [Nat.sub_add_cancel hk]
    exact ⟨h, hhi, by dsimp [A]; linarith⟩
  exact (measure_mono cover).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (fun j => hE (j+K))).trans htail.le))

private noncomputable def gridSize (b q : ℝ≥0) (k : ℕ) : ℕ :=
  ⌊1 / (b * q ^ k)⌋₊ + 1

private lemma gridSize_bound {q : ℝ≥0} (hq : 0 < q) (hq1 : q ≤ 1) (b : ℝ≥0) (k : ℕ) :
    (gridSize b q k : ℝ≥0) ≤ (1 / b + 1) * (1 / q) ^ k := by
  have hg := one_le_pow₀ (a := 1 / q) ((one_le_div hq).2 hq1) (n := k)
  calc
    (gridSize b q k : ℝ≥0) ≤ 1 / (b * q ^ k) + 1 := by
      simp only [gridSize, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (zero_le : 0 ≤ 1 / (b * q ^ k))) _
    _ = (1 / b) * (1 / q) ^ k + 1 := by simp [div_eq_mul_inv, mul_comm]
    _ ≤ _ := by simpa [add_mul] using add_le_add_left hg ((1 / b) * (1 / q) ^ k)

private lemma good_windows (X : ℝ≥0 → ℝ≥0 → Ω → ℝ) (hX : ∀ x, IsBrownianReal (X x) P)
    {q b c : ℝ≥0} (hq : 0 < q) (hq1 : q < 1) (hc : 0 < c) {A : ℝ} (hA : 0 ≤ A)
    (hcost : (c : ℝ) < A ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ j < gridSize b q k, ∀ s ≤ c * q ^ k,
      X (j * (b * q ^ k)) s ω ≤ A * gauge (q ^ k) := by
  classical
  let p : ℝ≥0 := ⟨Real.exp (Real.log (q : ℝ) * A ^ 2 / (c : ℝ)), (Real.exp_pos _).le⟩
  have cr : (0 : ℝ) < c := by exact_mod_cast hc
  have qr : (0 : ℝ) < q := by exact_mod_cast hq
  have logq := Real.log_neg qr (show (q : ℝ) < 1 by exact_mod_cast hq1)
  have hp : p < q := by
    change Real.exp _ < (q : ℝ)
    exact (Real.exp_lt_exp.mpr ((div_lt_iff₀ cr).2
      (mul_lt_mul_of_neg_left hcost logq))).trans_eq (Real.exp_log qr)
  let V (k j : ℕ) := {ω | ∃ s ≤ c * q ^ k, A * gauge (q ^ k) < X (j * (b * q ^ k)) s ω}
  let U (k : ℕ) := ⋃ j ∈ Finset.range (gridSize b q k), V k j
  have hv (k j : ℕ) : P (V k j) ≤ 2 * (p : ℝ≥0∞) ^ k := by
    have he : ENNReal.ofReal (p : ℝ) = (p : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    exact (scaled_tail (hX _) hq hq1.le hc hA k).trans_eq (by rw [← he]; rfl)
  let C : ℝ≥0 := (1 / b + 1) * 2
  have cru (k : ℕ) : P (U k) ≤ (C : ℝ≥0∞) * ((p / q : ℝ≥0) : ℝ≥0∞) ^ k := by
    calc
      P (U k) ≤ ∑ j ∈ Finset.range (gridSize b q k), P (V k j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (gridSize b q k), 2 * (p : ℝ≥0∞) ^ k :=
        Finset.sum_le_sum fun j _ => hv k j
      _ = (gridSize b q k : ℝ≥0∞) * (2 * (p : ℝ≥0∞) ^ k) := by simp
      _ ≤ _ := by
        norm_cast
        calc
          (gridSize b q k : ℝ≥0) * (2 * p ^ k) ≤
              ((1 / b + 1) * (1 / q) ^ k) * (2 * p ^ k) :=
            mul_le_mul_of_nonneg_right (gridSize_bound hq hq1.le b k) (zero_le)
          _ = C * (p / q) ^ k := by simp only [C, div_eq_mul_inv, one_mul, mul_pow]; ring
  have hpq : ((p / q : ℝ≥0) : ℝ≥0∞) < 1 := by exact_mod_cast (div_lt_one hq).2 hp
  have fin : (∑' k : ℕ, P (U k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum cru)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (tsum_geometric_lt_top.mpr hpq).ne
  filter_upwards [ae_eventually_notMem fin] with ω hw
  filter_upwards [hw] with k hk
  intro j hj s hs
  by_contra! h
  exact hk (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, s, hs, h⟩)

lemma uniform_upper_fixed (hB : IsBrownianReal B P) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), ratio B ω t h ≤ 1 + ε := by
  let e := min (ε / 16) (1 / 8)
  have ep : 0 < e := lt_min (by positivity) (by norm_num)
  have es : e ≤ 1 / 8 := min_le_right _ _
  have ee : e ≤ ε / 16 := min_le_left _ _
  let q : ℝ≥0 := ⟨(1-e)^2, sq_nonneg _⟩
  let b : ℝ≥0 := ⟨e^2, sq_nonneg _⟩
  have eqp : 0 < 1-e := by linarith
  have hq : 0 < q := by exact_mod_cast (sq_pos_of_pos eqp)
  have hq1 : q < 1 := by
    change (1-e)^2 < (1 : ℝ)
    nlinarith [mul_pos ep eqp]
  have hb : 0 < b := by exact_mod_cast (sq_pos_of_pos ep)
  have A : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ j < gridSize b q k, ∀ s ≤ (1+b) * q ^ k,
      B (j * (b * q ^ k) + s) ω - B (j * (b * q ^ k)) ω ≤ (1+e) * gauge (q ^ k) := by
    apply good_windows _ hB.shift hq hq1 (by positivity) (by linarith)
    change 1 + e^2 < (1+e)^2
    nlinarith
  have D : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ j < gridSize b q k, ∀ s ≤ b * q ^ k,
      -(B (j * (b * q ^ k) + s) ω - B (j * (b * q ^ k)) ω) ≤ (2*e) * gauge (q ^ k) := by
    apply good_windows _ (fun x => (hB.shift x).neg) hq hq1 hb (by positivity)
    change e^2 < (2*e)^2
    nlinarith [sq_pos_of_pos ep]
  have coeff : 1 + 3*e ≤ (1+ε) * Real.sqrt (q : ℝ) := by
    change 1 + 3*e ≤ (1+ε) * Real.sqrt ((1-e)^2)
    rw [Real.sqrt_sq eqp.le]
    calc
      1 + 3*e ≤ (1+16*e)*(1-e) := by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr es)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) eqp.le
  filter_upwards [A, D] with ω ha hd
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ha.and hd)
  intro t ht
  apply mem_of_superset (Ioo_mem_nhdsGT (pow_pos hq (K+1)))
  rintro h ⟨hp, hlt⟩
  have h1 : h < 1 := hlt.trans_le (pow_le_one₀ hq.le hq1.le)
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one hp h1.le hq hq1
  have hk : K ≤ k := by
    by_contra! hn
    exact (not_lt_of_ge ((pow_le_pow_of_le_one hq.le hq1.le (show k+1 ≤ K+1 by omega)).trans hlo.le)) hlt
  let w := b * q ^ k
  have wp : 0 < w := mul_pos hb (pow_pos hq _)
  let j : ℕ := ⌊t / w⌋₊
  have hj : j < gridSize b q k := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht wp.le))
  let x : ℝ≥0 := j * w
  have hx : x ≤ t := (le_div_iff₀ wp).mp (Nat.floor_le zero_le)
  have hx' : t ≤ x+w := by
    have hh := (div_lt_iff₀ wp).mp (Nat.lt_floor_add_one (t / w))
    simpa [x, j, add_mul] using hh.le
  have hs : t-x ≤ w := tsub_le_iff_right.mpr (by simpa [add_comm] using hx')
  have hs' : t-x+h ≤ (1+b)*q^k := by
    simpa [add_mul, add_comm, w] using add_le_add hs hhi
  have H := (hK k hk).1 j hj _ hs'
  have L := (hK k hk).2 j hj _ hs
  change B (x+(t-x+h)) ω - B x ω ≤ _ at H
  change -(B (x+(t-x)) ω - B x ω) ≤ _ at L
  rw [← add_assoc, add_tsub_cancel_of_le hx] at H
  rw [add_tsub_cancel_of_le hx] at L
  apply (div_le_iff₀ (gauge_pos hp h1)).2
  calc
    B (t+h) ω - B t ω ≤ (1+3*e) * gauge (q^k) := by linarith
    _ ≤ ((1+ε)*Real.sqrt (q : ℝ)) * gauge (q^k) :=
      mul_le_mul_of_nonneg_right coeff (Real.sqrt_nonneg _)
    _ ≤ (1+ε)*gauge h := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (gauge_shell hq hq1.le k hlo.le hhi) (by linarith)

lemma uniform_upper (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), ratio B ω t h ≤ 1 + ε := by
  have hall := ae_all_iff.2 (fun n : ℕ =>
    uniform_upper_fixed hB (1 / ((n : ℝ) + 1)) (by positivity))
  filter_upwards [hall] with ω hw
  intro t ht ε hε
  obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε) |>.exists
  exact (hw n t ht).mono fun h hh => hh.trans (add_le_add_right hn.le 1)

/-- Measurable test functions taking values in the unit interval. -/
private def UnitTest {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1

private lemma UnitTest.integrable {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : UnitTest f)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable 1
    (ae_of_all μ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1] using (hf.2 x).2)

private lemma UnitTest.mul {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : UnitTest f) (hg : UnitTest g) : UnitTest (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun x => ⟨mul_nonneg (hf.2 x).1 (hg.2 x).1,
    mul_le_one₀ (hf.2 x).2 (hg.2 x).1 (hg.2 x).2⟩⟩

private lemma UnitTest.comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → ℝ} (hf : UnitTest f) {g : Y → X} (hg : Measurable g) : UnitTest (f ∘ g) :=
  ⟨hf.1.comp hg, fun x => hf.2 (g x)⟩

private lemma UnitTest.average {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : UnitTest f) (ν : Measure Y) [IsProbabilityMeasure ν] :
    UnitTest (fun x => ∫ y, f (x,y) ∂ν) := by
  refine ⟨hf.1.stronglyMeasurable.integral_prod_right'.measurable, fun x => ⟨?_, ?_⟩⟩
  · exact integral_nonneg fun y => (hf.2 (x,y)).1
  · have hx : Integrable (fun y => f (x,y)) ν := (hf.comp (measurable_const.prodMk measurable_id)).integrable ν
    simpa using integral_mono (f := fun y => f (x,y)) (g := fun _ => (1 : ℝ))
      hx (integrable_const _) (fun y => (hf.2 (x,y)).2)

private def Associated {X : Type*} [MeasurableSpace X] [Preorder X] (μ : Measure X) : Prop :=
  ∀ (f g : X → ℝ), UnitTest f → UnitTest g → Monotone f → Antitone g →
    (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ

private lemma associated_real (μ : Measure ℝ) [IsProbabilityMeasure μ] : Associated μ := by
  intro f g hf hg mf mg
  let I := ∫ x, f x * g x ∂μ
  let F := ∫ x, f x ∂μ
  let G := ∫ x, g x ∂μ
  have fi := hf.integrable μ
  have gi := hg.integrable μ
  have fg := (hf.mul hg).integrable μ
  have step (x : ℝ) : f x * g x + I ≤ f x * G + F * g x := by
    have hp (y : ℝ) : f x*g x + f y*g y ≤ f x*g y + f y*g x := by
      rcases le_total x y with h | h
      · nlinarith [mul_nonneg (sub_nonneg.mpr (mf h)) (sub_nonneg.mpr (mg h))]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (mf h)) (sub_nonneg.mpr (mg h))]
    have h := integral_mono ((integrable_const _).add fg)
      ((gi.const_mul (f x)).add (fi.mul_const (g x))) hp
    simpa [I, F, G, integral_add (integrable_const _) fg,
      integral_add (gi.const_mul _) (fi.mul_const _), integral_const_mul, integral_mul_const] using h
  have h := integral_mono (fg.add (integrable_const I)) ((fi.mul_const G).add (gi.const_mul F)) step
  change (∫ x, f x*g x + I ∂μ) ≤ ∫ x, f x*G + F*g x ∂μ at h
  simp only [integral_add fg (integrable_const I), integral_add (fi.mul_const G) (gi.const_mul F),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul] at h
  change I + I ≤ F * G + F * G at h
  change I ≤ F * G
  linarith

private lemma Associated.prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Preorder X] [Preorder Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hx : Associated μ) (hy : Associated ν) :
    Associated (μ.prod ν) := by
  intro f g hf hg mf mg
  let F x := ∫ y, f (x,y) ∂ν
  let G x := ∫ y, g (x,y) ∂ν
  have hf' (x : X) : UnitTest (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  have hg' (x : X) : UnitTest (fun y => g (x,y)) := hg.comp (measurable_const.prodMk measurable_id)
  have tF : UnitTest F := hf.average ν
  have tG : UnitTest G := hg.average ν
  have mF : Monotone F := fun x z h => integral_mono ((hf' x).integrable ν) ((hf' z).integrable ν)
    (fun y => mf (show (x,y) ≤ (z,y) from ⟨h,le_rfl⟩))
  have mG : Antitone G := fun x z h => integral_mono ((hg' z).integrable ν) ((hg' x).integrable ν)
    (fun y => mg (show (x,y) ≤ (z,y) from ⟨h,le_rfl⟩))
  rw [integral_prod _ ((hf.mul hg).integrable _), integral_prod _ (hf.integrable _),
    integral_prod _ (hg.integrable _)]
  apply (integral_mono (((hf.mul hg).average ν).integrable μ) ((tF.mul tG).integrable μ) ?_).trans
    (hx F G tF tG mF mG)
  intro x
  exact hy _ _ (hf' x) (hg' x) (fun _ _ h => mf ⟨le_rfl, h⟩) (fun _ _ h => mg ⟨le_rfl, h⟩)

private lemma associated_pi (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    Associated (Measure.pi μ) := by
  induction n with
  | zero =>
    intro f g hf hg mf mg
    have here (x : Fin 0 → ℝ) : x = 0 := Subsingleton.elim _ _
    have avg (v : (Fin 0 → ℝ) → ℝ) : (∫ x, v x ∂Measure.pi μ) = v 0 := by
      calc
        _ = ∫ _ : Fin 0 → ℝ, v 0 ∂Measure.pi μ := integral_congr_ae
          (ae_of_all _ fun x => congrArg v (here x))
        _ = _ := by simp
    rw [avg, avg, avg]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hp := (measurePreserving_piFinSuccAbove μ 0).symm
    have he : Monotone e := by
      rintro ⟨a,u⟩ ⟨b,v⟩ huv i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero] using huv.1
      · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
          using huv.2 j
    intro f g hf hg mf mg
    have h := (associated_real (μ 0)).prod (ih (fun j => μ ((0 : Fin (n+1)).succAbove j)))
      (f ∘ e) (g ∘ e) (hf.comp e.measurable) (hg.comp e.measurable) (mf.comp he) (mg.comp_monotone he)
    simpa only [Function.comp_apply, hp.integral_comp' (fun z => f z*g z), hp.integral_comp' f,
      hp.integral_comp' g, e] using h

private lemma Associated.events {X : Type*} [MeasurableSpace X] [Preorder X] {μ : Measure X}
    [IsProbabilityMeasure μ] (H : Associated μ) {A D : Set X} (hA : MeasurableSet A)
    (hD : MeasurableSet D) (mA : IsUpperSet A) (mD : IsLowerSet D) :
    μ (A ∩ D) ≤ μ A * μ D := by
  classical
  let f (S : Set X) := S.indicator (fun _ => (1 : ℝ))
  have ht (S : Set X) (hS : MeasurableSet S) : UnitTest (f S) := by
    refine ⟨measurable_const.indicator hS, fun x => ?_⟩
    by_cases hx : x ∈ S <;> simp [f, hx]
  have hf : Monotone (f A) := by
    intro x y h
    by_cases hx : x ∈ A
    · simp [f, hx, mA h hx]
    · simpa [f, hx] using (ht A hA).2 y |>.1
  have hg : Antitone (f D) := by
    intro x y h
    by_cases hy : y ∈ D
    · simp [f, hy, mD h hy]
    · simpa [f, hy] using (ht D hD).2 x |>.1
  have eq (x : X) : f A x * f D x = f (A ∩ D) x := by
    by_cases ha : x ∈ A <;> by_cases hd : x ∈ D <;> simp [f, ha, hd]
  have r := H _ _ (ht A hA) (ht D hD) hf hg
  have avg (S : Set X) (hs : MeasurableSet S) : (∫ x, f S x ∂μ) = μ.real S :=
    integral_indicator_one hs
  simp only [eq, avg A hA, avg D hD, avg (A ∩ D) (hA.inter hD)] at r
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  simpa only [measureReal_def, ENNReal.toReal_mul] using r

omit [IsProbabilityMeasure P] in
/-- Association for any finite family of forward Brownian increments, including overlapping ones. -/
private lemma increment_harris {ι : Type*} [Fintype ι] (hB : IsPreBrownianReal B P)
    (u d : ι → ℝ≥0) {A D : Set (ι → ℝ)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (mA : IsUpperSet A) (mD : IsLowerSet D) :
    let X := fun ω i => B (u i + d i) ω - B (u i) ω
    P (X ⁻¹' (A ∩ D)) ≤ P (X ⁻¹' A) * P (X ⁻¹' D) := by
  classical
  let S := Finset.univ.image u ∪ Finset.univ.image (fun i => u i + d i)
  let n := S.card
  let e := S.orderIsoOfFin (show S.card = n from rfl)
  let τ : Fin (n+1) → ℝ≥0 := Fin.cons 0 (fun j => (e j : ℝ≥0))
  have mτ : Monotone τ := by
    intro i
    refine Fin.cases (fun j _ => (zero_le : 0 ≤ τ j)) (fun a j h => ?_) i
    revert h
    refine Fin.cases (by simp) (fun z hz => ?_) j
    exact e.monotone (Fin.succ_le_succ_iff.mp hz)
  let T (k : ℕ) := τ ⟨min k n, by omega⟩
  let Y (j : Fin n) (ω : Ω) := B (τ j.succ) ω - B (τ j.castSucc) ω
  let ν (j : Fin n) := gaussianReal 0 (nndist (τ j.succ : ℝ) (τ j.castSucc : ℝ))
  have law : HasLaw (fun ω j => Y j ω) (Measure.pi ν) P :=
    (hB.hasIndepIncrements n τ mτ).hasLaw_pi (fun j => hB.hasLaw_sub _ _)
  let rank (z : S) := ((e.symm z : Fin n) : ℕ) + 1
  have key (z : S) : T (rank z) = z := by
    have hb : rank z ≤ n := (e.symm z).isLt
    simp only [T, min_eq_left hb]
    change ((e (e.symm z) : S) : ℝ≥0) = _
    simp
  let l (i : ι) : S := ⟨u i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let r (i : ι) : S := ⟨u i+d i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have lr (i : ι) : rank (l i) ≤ rank (r i) :=
    Nat.succ_le_succ (e.symm.monotone (show (l i : ℝ≥0) ≤ (r i : ℝ≥0) from (show u i ≤ u i+d i from le_self_add)))
  let read (x : Fin n → ℝ) (i : ι) := ∑ k ∈ Finset.Ico (rank (l i)) (rank (r i)),
    if h : k < n then x ⟨k,h⟩ else 0
  have mr : Monotone read := by
    intro x y h i
    exact Finset.sum_le_sum fun k _ => by split <;> first | exact h _ | rfl
  have hr : Measurable read := by
    apply measurable_pi_lambda
    intro i
    apply Finset.measurable_fun_sum
    intro k _
    split <;> first | exact measurable_pi_apply _ | exact measurable_const
  have eq (ω : Ω) (i : ι) : read (fun j => Y j ω) i = B (u i+d i) ω - B (u i) ω := by
    unfold read
    calc
      _ = ∑ k ∈ Finset.Ico (rank (l i)) (rank (r i)), (B (T (k+1)) ω - B (T k) ω) := by
        apply Finset.sum_congr rfl
        intro k hk
        have upper : rank (r i) ≤ n := (e.symm (r i)).isLt
        have hk' : k < n := (Finset.mem_Ico.mp hk).2.trans_le upper
        simp only [dif_pos hk', T, min_eq_left hk'.le, min_eq_left (Nat.succ_le_of_lt hk')]
        rfl
      _ = _ := by rw [Finset.sum_Ico_eq_sub _ (lr i), Finset.sum_range_sub (fun k => B (T k) ω),
        Finset.sum_range_sub (fun k => B (T k) ω),
        sub_sub_sub_cancel_right, key, key]
  have pull (Z : Set (ι → ℝ)) (hZ : MeasurableSet Z) :
      P ((fun ω i => B (u i+d i) ω - B (u i) ω) ⁻¹' Z) = Measure.pi ν (read ⁻¹' Z) := by
    change P {ω | (fun i => B (u i+d i) ω - B (u i) ω) ∈ Z} = _
    have H := law.measure_eq (p := fun x => read x ∈ Z) (hr hZ)
    change P {ω | read (fun j => Y j ω) ∈ Z} = Measure.pi ν (read ⁻¹' Z) at H
    simpa only [show ∀ ω, read (fun j => Y j ω) = fun i => B (u i+d i) ω - B (u i) ω from
      fun ω => funext (eq ω)] using H
  dsimp only
  rw [pull _ (hA.inter hD), pull _ hA, pull _ hD]
  exact (associated_pi n ν).events (hr hA) (hr hD) (by intro x y h hx; exact mA (mr h) hx)
    (by intro x y h hx; exact mD (mr h) hx)

private structure Trial where
  start : ℝ≥0
  len : ℝ≥0
  cut : ℝ

private def Trial.hit (v : Trial) (z : ℝ≥0 → ℝ) : Prop := v.cut < z (v.start + v.len) - z v.start

private structure Branch where
  site : ℝ≥0
  past : Finset Trial
  future : Finset Trial

private def Branch.event (b : Branch) (B : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | (∀ v ∈ b.past, ¬ v.hit (B · ω)) ∧ ∀ v ∈ b.future, v.hit (B · ω)}

private def downEvent (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (F : Finset ℝ≥0) : Set Ω :=
  {ω | ∃ h ∈ F, ratio B ω t h < -(1 / 2 : ℝ)}

omit [IsProbabilityMeasure P] in
private lemma branch_meas (hB : IsPreBrownianReal B P) (s : Branch) : NullMeasurableSet (s.event B) P := by
  have ev : s.event B = {ω | (∀ v : s.past, ¬ v.val.hit (B · ω)) ∧
      ∀ v : s.future, v.val.hit (B · ω)} := by ext ω; simp [Branch.event]
  rw [ev, Set.ofPred_and]
  apply NullMeasurableSet.inter
  · simp only [Set.ofPred_forall, Trial.hit, not_lt]
    exact NullMeasurableSet.iInter fun v => nullMeasurableSet_le
      ((hB.aemeasurable (v.val.start+v.val.len)).sub (hB.aemeasurable v.val.start)) aemeasurable_const
  · simp only [Set.ofPred_forall, Trial.hit]
    exact NullMeasurableSet.iInter fun v => nullMeasurableSet_lt aemeasurable_const
      ((hB.aemeasurable (v.val.start+v.val.len)).sub (hB.aemeasurable v.val.start))

omit [IsProbabilityMeasure P] in
private lemma down_stationary (hB : IsPreBrownianReal B P) (t : ℝ≥0) (F : Finset ℝ≥0) :
    P (downEvent B t F) = P (downEvent B 0 F) := by
  let A : Set (F → ℝ) := {z | ∃ h : F, z h / gauge h < -(1 / 2 : ℝ)}
  have hm : MeasurableSet A := by
    simp only [A, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun h =>
      measurableSet_lt ((measurable_pi_apply h).div_const _) measurable_const
  have eq (s : ℝ≥0) : P (downEvent B s F) = BrownianReal.projectiveFamily F A := by
    convert ((hB.shift s).hasLaw F).measure_eq (p := fun x => x ∈ A) hm using 2
    ext ω
    change (∃ h ∈ F, ratio B ω s h < _) ↔ ∃ h : F, (B (s + h) ω - B s ω) / gauge h < _
    simp [ratio, gauge]
    rfl
  exact (eq t).trans (eq 0).symm

omit [IsProbabilityMeasure P] in
private lemma up_bad_bound (hB : IsPreBrownianReal B P) (t : ℝ≥0) (W : Finset Trial) (F : Finset ℝ≥0) :
    P ({ω | ∀ v ∈ W, v.hit (B · ω)} ∩ downEvent B t F) ≤
      P {ω | ∀ v ∈ W, v.hit (B · ω)} * P (downEvent B t F) := by
  let A : Set (W ⊕ F → ℝ) := {z | ∀ v : W, v.val.cut < z (.inl v)}
  let D : Set (W ⊕ F → ℝ) := {z | ∃ h : F, z (.inr h) / gauge h < -(1/2 : ℝ)}
  have mA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun v => measurableSet_lt measurable_const (measurable_pi_apply _)
  have mD : MeasurableSet D := by
    simp only [D, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun h => measurableSet_lt ((measurable_pi_apply _).div_const _) measurable_const
  have aA : IsUpperSet A := by
    intro x y xy hx v
    exact (hx v).trans_le (xy _)
  have aD : IsLowerSet D := by
    rintro x y xy ⟨h, hh⟩
    exact ⟨h, (div_le_div_of_nonneg_right (xy _) (Real.sqrt_nonneg _)).trans_lt hh⟩
  let u : W ⊕ F → ℝ≥0 := Sum.elim (fun v => v.val.start) (fun _ => t)
  let d : W ⊕ F → ℝ≥0 := Sum.elim (fun v => v.val.len) Subtype.val
  have res := increment_harris hB u d mA mD aA aD
  simpa [u, d, A, D, Set.preimage_inter, Set.preimage, Set.ofPred_and, downEvent, ratio, gauge, Trial.hit] using res

omit [IsProbabilityMeasure P] in
private lemma branch_down_bound (hB : IsPreBrownianReal B P) (b : Branch)
    (hp : ∀ v ∈ b.past, v.start+v.len ≤ b.site)
    (hf : ∀ v ∈ b.future, b.site ≤ v.start) (F : Finset ℝ≥0) :
    P (b.event B ∩ downEvent B b.site F) ≤ P (b.event B) * P (downEvent B 0 F) := by
  let t := b.site
  let L := {ω | ∀ v ∈ b.past, ¬ v.hit (B · ω)}
  let U := {ω | ∀ v ∈ b.future, v.hit (B · ω)}
  let past : Set (Iic t → ℝ) := {z | ∀ v : b.past,
    ¬ v.val.cut < z ⟨v.val.start+v.val.len, hp _ v.property⟩ -
      z ⟨v.val.start, le_self_add.trans (hp _ v.property)⟩}
  let future : Set (ℝ≥0 → ℝ) := {z | ∀ v : b.future, v.val.cut <
    z (v.val.start-t+v.val.len) - z (v.val.start-t)}
  let down : Set (ℝ≥0 → ℝ) := {z | ∃ h : F, z h / gauge h < -(1/2 : ℝ)}
  have ml : MeasurableSet past := by
    simp only [past, Set.ofPred_forall, not_lt]
    exact MeasurableSet.iInter fun v => measurableSet_le (by fun_prop) measurable_const
  have mu : MeasurableSet future := by
    simp only [future, Set.ofPred_forall]
    exact MeasurableSet.iInter fun v => measurableSet_lt measurable_const (by fun_prop)
  have md : MeasurableSet down := by
    simp only [down, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun h => measurableSet_lt ((measurable_pi_apply _).div_const _) measurable_const
  let X := fun ω (v : Iic t) => B v ω
  let Y := fun ω s => B (t+s) ω - B t ω
  have el : X ⁻¹' past = L := by ext ω; simp [X, past, L, Trial.hit]
  have eu : Y ⁻¹' future = U := by
    ext ω
    simp [Y, future, U, Trial.hit, ← add_assoc]
    constructor <;> intro H v hv <;> simpa [add_tsub_cancel_of_le (show t ≤ v.start from hf v hv)] using H v hv
  have ed : Y ⁻¹' down = downEvent B t F := by ext ω; simp [Y, down, downEvent, ratio, gauge]
  have sep (S : Set (ℝ≥0 → ℝ)) (hs : MeasurableSet S) :
      P (L ∩ (Y ⁻¹' S)) = P L * P (Y ⁻¹' S) := by
    rw [← el]
    exact (hB.indepFun_shift t).symm.measure_inter_preimage_eq_mul past S ml hs
  have su := sep future mu
  have sud := sep (future ∩ down) (mu.inter md)
  rw [eu] at su
  rw [Set.preimage_inter, eu, ed] at sud
  change P ((L ∩ U) ∩ downEvent B t F) ≤ P (L ∩ U) * _
  rw [Set.inter_assoc, sud, su, mul_assoc, ← down_stationary hB t F]
  exact mul_le_mul_right (up_bad_bound hB t b.future F) _

private lemma gaussian_lower_one {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x+1)^2 / 2) ≤ (gaussianReal 0 1).real (Ioi x) := by
  let v := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x+1)^2 / 2)
  have hl : x ≤ x+1 := by linarith
  apply le_trans _ (measureReal_mono (μ := gaussianReal 0 1) (show Ioc x (x+1) ⊆ Ioi x from fun _ h => h.1))
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg _ _ y)]
  calc
    v = ∫ _ in Ioc x (x+1), v := by simp [Real.volume_real_Ioc_of_le hl]
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc
      intro y hy
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, v]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_le_sq' (by linarith [hy.1] : -(x+1) ≤ y) hy.2]

/-- At a subcritical threshold, the one-cell success probability divided by its length
is unbounded as the length decreases. -/
private lemma gaussian_rare_cells {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    {L : ℝ≥0} (hL : 0 < L) (M : ℝ) :
    ∃ d : ℝ≥0, 0 < d ∧ d < L ∧ d < 1 ∧ M * (d : ℝ) <
      (gaussianReal 0 d).real (Ioi (a * gauge d)) := by
  let b := (1+a)/2
  have ab : 0 < b-a := by dsimp [b]; linarith
  have b0 : 0 < b := by dsimp [b]; linarith
  have b1 : b < 1 := by dsimp [b]; linarith
  let C := (Real.sqrt (2 * Real.pi))⁻¹
  have cp : 0 < C := by dsimp [C]; positivity
  have bp : 0 < 1-b^2 := by nlinarith [mul_pos (sub_pos.mpr b1) (show 0 < 1+b by linarith)]
  have grow : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hG : Tendsto (fun x : ℝ => C * Real.exp ((1-b^2)*(x^2/2))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (grow.const_mul_atTop bp)).const_mul_atTop cp
  have hZ := Real.tendsto_exp_neg_atTop_nhds_zero.comp grow
  have Lp : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨x, hx, hxw, hbig, hsmall⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop (1/(b-a))).and ((hG.eventually (eventually_gt_atTop M)).and
      (hZ.eventually (gt_mem_nhds Lp))))).exists
  let d : ℝ≥0 := ⟨Real.exp (-(x^2/2)), (Real.exp_pos _).le⟩
  have dp : (0 : ℝ) < d := Real.exp_pos _
  have de : (d : ℝ) = Real.exp (-(x^2/2)) := rfl
  have dn : 0 < d := by exact_mod_cast dp
  have d1 : d < 1 := by change Real.exp _ < 1; rw [Real.exp_lt_one_iff]; nlinarith [sq_pos_of_pos hx]
  have gs : gauge d = Real.sqrt (d : ℝ) * x := by
    have hlog : Real.log (1/(d : ℝ)) = x^2/2 := by rw [one_div, Real.log_inv, de, Real.log_exp, neg_neg]
    simp only [gauge, hlog]
    rw [show 2*(d : ℝ)*(x^2/2) = d*x^2 by ring, Real.sqrt_mul dp.le, Real.sqrt_sq hx.le]
  have scale := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (d : ℝ))
  have same : (⟨Real.sqrt (d : ℝ)^2, sq_nonneg _⟩ : ℝ≥0) = d := NNReal.eq (Real.sq_sqrt dp.le)
  simp only [mul_zero, mul_one] at scale
  have scale' : (gaussianReal 0 1).map (fun z => Real.sqrt (d : ℝ) * z) = gaussianReal 0 d :=
    scale.trans (congrArg (gaussianReal 0) same)
  have prob : (gaussianReal 0 d).real (Ioi (a*gauge d)) = (gaussianReal 0 1).real (Ioi (a*x)) := by
    rw [measureReal_def, ← scale', Measure.map_apply (by fun_prop) measurableSet_Ioi, gs]
    congr 2
    ext y
    change a*(Real.sqrt (d : ℝ)*x) < Real.sqrt (d : ℝ)*y ↔ a*x < y
    rw [show a*(Real.sqrt (d : ℝ)*x) = Real.sqrt (d : ℝ)*(a*x) by ring,
      mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 dp)]
  refine ⟨d, dn, ?_, d1, ?_⟩
  · exact_mod_cast (show (d : ℝ) < L from hsmall)
  rw [prob]
  apply lt_of_lt_of_le _ (gaussian_lower_one (mul_nonneg ha hx.le))
  have hx' : a*x+1 ≤ b*x := by
    have hw := (div_le_iff₀ ab).mp hxw
    nlinarith
  calc
    M*(d : ℝ) < (C*Real.exp ((1-b^2)*(x^2/2)))*(d : ℝ) := mul_lt_mul_of_pos_right hbig dp
    _ = C*Real.exp (-(b*x)^2/2) := by rw [de, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ cp.le
      apply Real.exp_le_exp.mpr
      have hs := sq_le_sq' (by nlinarith [mul_nonneg (b0.le) hx.le, mul_nonneg ha hx.le] : -(b*x) ≤ a*x+1) hx'
      linarith

private noncomputable def cell (l d : ℝ≥0) (c : ℝ) (j : ℕ) : Trial :=
  ⟨l + (2 * (j : ℝ≥0) + 1) * d, d, c⟩

omit [IsProbabilityMeasure P] in
private lemma miss_all_cells (hB : IsPreBrownianReal B P) (l d : ℝ≥0) (c : ℝ) (m : ℕ) :
    P.real {ω | ∀ j : Fin m, ¬ (cell l d c j).hit (B · ω)} =
      (1 - (gaussianReal 0 d).real (Ioi c)) ^ m := by
  classical
  let T (k : ℕ) := l + k*d
  have hm : Monotone T := fun i j hij => by dsimp [T]; gcongr
  let g (j : Fin m) := 2*j.val+1
  have hg : Function.Injective g := by intro i j h; apply Fin.ext; dsimp [g] at h; omega
  let X (j : Fin m) (ω : Ω) := B (T (g j+1)) ω - B (T (g j)) ω
  have hind : iIndepFun X P := (hB.hasIndepIncrements.nat hm).precomp hg
  have T0 (j : Fin m) : T (g j) = (cell l d c j).start := by simp [T, g, cell]
  have T1 (j : Fin m) : T (g j+1) = (cell l d c j).start + d := by
    simp [T, g, cell, add_mul, add_assoc, two_mul]
  have law (j : Fin m) : HasLaw (X j) (gaussianReal 0 d) P := by
    simpa only [X, T0, T1] using ((hB.shift (cell l d c j).start).hasLaw_eval d)
  have ind := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Iic c) (fun _ _ => measurableSet_Iic)
  have eq : (⋂ j ∈ (Finset.univ : Finset (Fin m)), X j ⁻¹' Iic c) =
      {ω | ∀ j : Fin m, ¬ (cell l d c j).hit (B · ω)} := by
    ext ω
    simp [X, Trial.hit, T0, T1, cell]
  have law' (j : Fin m) : P (X j ⁻¹' Iic c) = gaussianReal 0 d (Iic c) :=
    (law j).measure_eq (p := fun z => z ≤ c) measurableSet_Iic
  rw [eq] at ind
  simp only [law', Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ind
  rw [measureReal_def, ind, ENNReal.toReal_pow]
  have comp := probReal_compl_eq_one_sub (μ := gaussianReal 0 d) (measurableSet_Ioi (a := c))
  rw [compl_Ioi] at comp
  rw [← comp]
  rfl

private lemma choose_cells (hB : IsPreBrownianReal B P) {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    {L R ζ : ℝ≥0} (hL : 0 < L) (hR : 0 < R) (hz : 0 < ζ) :
    ∃ (d : ℝ≥0) (m : ℕ), 0 < d ∧ d < R ∧ d < 1 ∧ 2 * (m : ℝ≥0) * d ≤ L ∧
      ∀ l : ℝ≥0, P {ω | ∀ j : Fin m, ¬ (cell l d (a*gauge d) j).hit (B · ω)} ≤ (ζ : ℝ≥0∞) := by
  have zr : (0 : ℝ) < ζ := by exact_mod_cast hz
  have lr : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨K, hK, heK⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds zr))).exists
  let M := 4*(K+1)/(L : ℝ)
  have mp : 0 < M := by dsimp [M]; positivity
  obtain ⟨d, hd, hds, hd1, hp⟩ := gaussian_rare_cells ha ha1
    (lt_min hR (show 0 < L/4 by positivity)) M
  have ds := lt_min_iff.mp hds
  have dr : (0 : ℝ) < d := by exact_mod_cast hd
  let m := ⌊(L : ℝ) / (2*(d : ℝ))⌋₊
  have mlo : (L : ℝ)/4 ≤ (m : ℝ)*d := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2*(d : ℝ))).mp (Nat.lt_floor_add_one ((L : ℝ)/(2*d)))
    have h4 : (d : ℝ) < (L : ℝ)/4 := by exact_mod_cast ds.2
    dsimp [m]
    nlinarith
  have mhi : 2*(m : ℝ≥0)*d ≤ L := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(d : ℝ))).mp (Nat.floor_le (a := (L : ℝ)/(2*d)) (by positivity))
    have : 2*(m : ℝ)*(d : ℝ) ≤ L := by dsimp [m]; linarith
    exact_mod_cast this
  let p := (gaussianReal 0 d).real (Ioi (a*gauge d))
  have pp : p ≤ 1 := by simp [p]
  have large : K ≤ (m : ℝ)*p := by
    calc
      K ≤ M*((L : ℝ)/4) := by dsimp [M]; field_simp; nlinarith
      _ ≤ M*((m : ℝ)*d) := mul_le_mul_of_nonneg_left mlo mp.le
      _ = (m : ℝ)*(M*d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg _)
  refine ⟨d, m, hd, ds.1, hd1, mhi, fun l => ?_⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
  change P.real _ ≤ (ζ : ℝ)
  rw [miss_all_cells hB]
  calc
    (1 - p)^m ≤ (Real.exp (-p))^m := pow_le_pow_left₀ (sub_nonneg.mpr pp) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (-(m*p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-K) := Real.exp_le_exp.mpr (neg_le_neg large)
    _ ≤ _ := heK.le

private def osc (B : ℝ≥0 → Ω → ℝ) (l w : ℝ≥0) (Z : Finset ℝ≥0) (a : ℝ) : Set Ω :=
  {ω | ∃ z ∈ Z, z ∈ Icc l (l+w) ∧ a < |B z ω - B l ω|}

private lemma osc_bound (hB : IsPreBrownianReal B P) (l : ℝ≥0) {w : ℝ≥0} (hw : 0 < w)
    (Z : Finset ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    P (osc B l w Z a) ≤ 4 * ENNReal.ofReal (Real.exp (-a^2/(2*w))) := by
  classical
  let S := (Z.image (· - l)).filter (· ≤ w)
  let E (X : ℝ≥0 → Ω → ℝ) := {ω | ∃ t ∈ S, a < X t ω}
  have bound {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) :
      P (E X) ≤ 2 * ENNReal.ofReal (Real.exp (-a^2/(2*w))) :=
    (maximal_finite hX w a S (fun _ h => (Finset.mem_filter.mp h).2)).trans
      (mul_le_mul_right (gaussian_upper hw ha hX) _)
  let X := fun t ω => B (l+t) ω - B l ω
  have hf : IsPreBrownianReal X P := hB.shift l
  have sub : osc B l w Z a ⊆ E X ∪ E (-X) := by
    rintro ω ⟨z, hz, ⟨lz,zw⟩, h⟩
    have hs : z-l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,
      tsub_le_iff_right.mpr (by simpa [add_comm] using zw)⟩
    have eq : X (z-l) ω = B z ω-B l ω := by simp [X, add_tsub_cancel_of_le lz]
    rcases lt_abs.mp h with h | h
    · exact Or.inl ⟨_, hs, eq.symm ▸ h⟩
    · exact Or.inr ⟨_, hs, by change a < -X (z-l) ω; rw [eq]; linarith⟩
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add (bound hf) (bound hf.neg)).trans_eq (by ring)))

private def jitter (B : ℝ≥0 → Ω → ℝ) (s d w : ℝ≥0) (a α : ℝ) (Z : Finset ℝ≥0) : Set Ω :=
  {ω | a*gauge d < B (s+d) ω-B s ω ∧
    ∃ z ∈ Z, z ∈ Icc (s-w) s ∧ ratio B ω z d < α}

private lemma choose_buffer (hB : IsPreBrownianReal B P) {d : ℝ≥0} (hd : 0 < d) (hd1 : d < 1)
    {α a : ℝ} (ha : α < a) {ζ : ℝ≥0} (hz : 0 < ζ) :
    ∃ w : ℝ≥0, 0 < w ∧ w ≤ d ∧ ∀ s : ℝ≥0, w ≤ s → ∀ Z : Finset ℝ≥0,
      P (jitter B s d w a α Z) ≤ (ζ : ℝ≥0∞) := by
  classical
  let c := (a-α)*gauge d/4
  have cp : 0 < c := div_pos (mul_pos (sub_pos.mpr ha) (gauge_pos hd hd1)) (by norm_num)
  have zr : 0 < (ζ : ℝ)/8 := by positivity
  obtain ⟨K, kp, hk⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds zr))).exists
  let w : ℝ≥0 := min d ⟨c^2/(2*K), by positivity⟩
  have wp : 0 < w := lt_min hd (show (0 : ℝ) < c^2/(2*K) by positivity)
  have wc : (w : ℝ) ≤ c^2/(2*K) := min_le_right _ _
  have wr : (0 : ℝ) < w := by exact_mod_cast wp
  have small : 8 * ENNReal.ofReal (Real.exp (-c^2/(2*w))) ≤ (ζ : ℝ≥0∞) := by
    have kw := (le_div_iff₀ (by positivity : 0 < 2*K)).mp wc
    have h1 : -c^2/(2*(w : ℝ)) ≤ -K := (div_le_iff₀ (by positivity)).2 (by linarith)
    have h2 := (Real.exp_le_exp.mpr h1).trans hk.le
    have h3 : 8*Real.exp (-c^2/(2*(w : ℝ))) ≤ ζ := by linarith
    simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)] using ENNReal.ofReal_le_ofReal h3
  refine ⟨w, wp, min_le_left _ _, fun s ws Z => ?_⟩
  let l := s-w
  have sl : l+w=s := tsub_add_cancel_of_le ws
  let Z₁ := insert s Z
  let Z₂ := Z₁.image (· + d)
  have sub : jitter B s d w a α Z ⊆ osc B l w Z₁ c ∪ osc B (l+d) w Z₂ c := by
    rintro ω ⟨hit, z, hz, ⟨lz,zs⟩, hb⟩
    by_contra hbad
    have hn := not_or.mp hbad
    have hlow (y : ℝ≥0) (hy : y ∈ Z₁) (lo : l ≤ y) (hi : y ≤ s) :
        |B y ω-B l ω| ≤ c := le_of_not_gt fun hh => hn.1 ⟨y, hy, ⟨lo, sl.symm ▸ hi⟩, hh⟩
    have hupp (y : ℝ≥0) (hy : y ∈ Z₁) (lo : l ≤ y) (hi : y ≤ s) :
        |B (y+d) ω-B (l+d) ω| ≤ c := by
      apply le_of_not_gt
      intro h
      apply hn.2
      refine ⟨y+d, Finset.mem_image_of_mem _ hy, ⟨add_le_add_left lo d, ?_⟩, h⟩
      rw [add_right_comm l d w, sl]
      exact add_le_add_left hi d
    have ls : l ≤ s := tsub_le_self
    have h1 := (abs_le.mp (hlow s (Finset.mem_insert_self _ _) ls le_rfl)).1
    have h2 := (abs_le.mp (hlow z (Finset.mem_insert_of_mem hz) lz zs)).2
    have h3 := (abs_le.mp (hupp s (Finset.mem_insert_self _ _) ls le_rfl)).2
    have h4 := (abs_le.mp (hupp z (Finset.mem_insert_of_mem hz) lz zs)).1
    have h5 := (div_lt_iff₀ (gauge_pos hd hd1)).mp hb
    dsimp [c] at h1 h2 h3 h4
    linarith
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add (osc_bound hB l wp Z₁ cp.le) (osc_bound hB (l+d) wp Z₂ cp.le)).trans
      (le_trans (le_of_eq (by ring)) small)))

private structure Frame where
  J : Type
  finite : Fintype J
  branch : J → Branch
  width : ℝ≥0
  step : ℝ≥0
  tests : Finset (ℝ≥0 × ℝ)
  err : ℝ≥0

private instance (S : Frame) : Fintype S.J := S.finite

private def Frame.quality (S : Frame) (B : ℝ≥0 → Ω → ℝ) (Z : Finset ℝ≥0) : Set Ω :=
  {ω | ∃ j, ω ∈ (S.branch j).event B ∧ ∀ z ∈ Z,
    z ∈ Icc ((S.branch j).site-S.width) (S.branch j).site →
    ∀ p ∈ S.tests, p.2 ≤ ratio B ω z p.1}

private structure Sound (S : Frame) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (η : ℝ≥0) : Prop where
  width_pos : 0 < S.width
  inside (j : S.J) : S.width ≤ (S.branch j).site
  bound (j : S.J) : (S.branch j).site ≤ 1
  past (j : S.J) (v : Trial) : v ∈ (S.branch j).past → v.start+v.len ≤ (S.branch j).site-S.width
  future (j : S.J) (v : Trial) : v ∈ (S.branch j).future → (S.branch j).site ≤ v.start
  disjoint : Pairwise (fun i j => Disjoint ((S.branch i).event B) ((S.branch j).event B))
  budget : S.err < η
  cover (Z : Finset ℝ≥0) : P (S.quality B Z)ᶜ ≤ (S.err : ℝ≥0∞)

private noncomputable def rootFrame : Frame :=
  ⟨Unit, inferInstance, fun _ => ⟨1, ∅, ∅⟩, 1, 1, ∅, 0⟩

omit [IsProbabilityMeasure P] in
private lemma root_sound {η : ℝ≥0} (hp : 0 < η) : Sound rootFrame B P η := by
  classical
  refine ⟨one_pos, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_, hp, ?_⟩
  · simp [rootFrame]
  · simp [rootFrame]
  · intro i j h
    exact False.elim (h (Subsingleton.elim (α := Unit) i j))
  · intro Z
    have eq : (rootFrame.quality B Z)ᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω h
      apply h
      refine ⟨(), by simp [rootFrame, Branch.event], ?_⟩
      intro z hz hr p h
      exact (Finset.notMem_empty p h).elim
    rw [eq, measure_empty]
    rfl

private noncomputable def child (b : Branch) (w d : ℝ≥0) (c : ℝ) (j : ℕ) : Branch := by
  classical
  let v := cell (b.site-w) d c
  exact ⟨(v j).start, b.past ∪ (Finset.range j).image v, insert (v j) b.future⟩

omit [MeasurableSpace Ω] in
private lemma child_event (b : Branch) (w d : ℝ≥0) (c : ℝ) (j : ℕ) (ω : Ω) :
    ω ∈ (child b w d c j).event B ↔ ω ∈ b.event B ∧
      (cell (b.site-w) d c j).hit (B · ω) ∧
      ∀ k < j, ¬ (cell (b.site-w) d c k).hit (B · ω) := by
  classical
  simp only [Branch.event, child, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_image,
    Finset.mem_range, Finset.mem_insert]
  grind

private lemma child_geometry {t w d r : ℝ≥0} (wt : w ≤ t) (rd : r ≤ d)
    {m j : ℕ} (pack : 2*(m : ℝ≥0)*d ≤ w) (hj : j < m) (c : ℝ) :
    let V := cell (t-w) d c
    r ≤ (V j).start ∧ t-w ≤ (V j).start-r ∧ (V j).start ≤ t ∧
    ∀ k < j, (V k).start+(V k).len ≤ (V j).start-r := by
  dsimp only [cell]
  have jm : (j : ℝ≥0)+1 ≤ m := by exact_mod_cast hj
  have lo : t-w+r ≤ t-w+(2*(j : ℝ≥0)+1)*d := by
    apply add_le_add_right
    exact rd.trans (by nlinarith [mul_nonneg (show 0 ≤ (j : ℝ≥0) from zero_le) (show 0 ≤ d from zero_le)])
  have hi : (2*(j : ℝ≥0)+1)*d ≤ w :=
    (mul_le_mul_of_nonneg_right (show 2*(j : ℝ≥0)+1 ≤ 2*m by linarith) zero_le).trans pack
  refine ⟨(show r ≤ t-w+r from le_add_self).trans lo, le_tsub_of_add_le_right lo,
    (add_le_add_right hi (t-w)).trans_eq (tsub_add_cancel_of_le wt), ?_⟩
  intro k hk
  have kj : (k : ℝ≥0)+1 ≤ j := by exact_mod_cast hk
  apply le_tsub_of_add_le_right
  have h := mul_le_mul_of_nonneg_right (show 2*(k : ℝ≥0)+3 ≤ 2*j+1 by linarith) (show 0 ≤ d from zero_le)
  nlinarith

omit [IsProbabilityMeasure P] in
private lemma union_budget {ι : Type*} [Fintype ι] (E : ι → Set Ω) (ζ : ℝ≥0)
    (each : ∀ i, P (E i) ≤ ((ζ / ((Fintype.card ι : ℝ≥0)+1) : ℝ≥0) : ℝ≥0∞)) :
    P (⋃ i, E i) ≤ (ζ : ℝ≥0∞) := by
  apply (measure_iUnion_fintype_le P E).trans
  apply (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => each i)).trans
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_cast
  push_cast
  calc
    (Fintype.card ι : ℝ≥0) * (ζ / (Fintype.card ι + 1)) ≤
        ((Fintype.card ι : ℝ≥0)+1) * (ζ / (Fintype.card ι + 1)) :=
      mul_le_mul_of_nonneg_right le_self_add zero_le
    _ = ζ := by field_simp

private lemma first_true {m : ℕ} (f : Fin m → Prop) (h : ∃ j, f j) :
    ∃ j : Fin m, f j ∧ ∀ k : Fin m, k < j → ¬ f k := by
  classical
  let s := Finset.univ.filter f
  have hn : s.Nonempty := by
    obtain ⟨j, hj⟩ := h
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨s.min' hn, (Finset.mem_filter.mp (s.min'_mem hn)).2, ?_⟩
  intro k hk p
  exact (not_le_of_gt hk) (s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩))

/-- Refine a finite search by testing independent cells from left to right in each buffer.
Only the first successful cell is retained, leaving the preceding buffer for the next level. -/
private lemma advance (hB : IsPreBrownianReal B P) {S : Frame} {η : ℝ≥0}
    (H : Sound S B P η) {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) {R : ℝ≥0} (hR : 0 < R) :
    ∃ T : Frame, Sound T B P η ∧ 0 < T.step ∧ T.step < R ∧
      T.tests = insert (T.step,α) S.tests := by
  classical
  let a := (1+α)/2
  have aa : α < a := by dsimp [a]; linarith
  have a1 : a < 1 := by dsimp [a]; linarith
  let ζ := (η-S.err)/3
  have zp : 0 < ζ := div_pos (tsub_pos_of_lt H.budget) (by norm_num)
  let z₁ := ζ / ((Fintype.card S.J : ℝ≥0)+1)
  have p₁ : 0 < z₁ := by dsimp [z₁]; positivity
  obtain ⟨d, m, dp, dR, d1, pack, small⟩ := choose_cells hB (hα.trans aa.le) a1 H.width_pos hR p₁
  let I := S.J × Fin m
  let z₂ := ζ / ((Fintype.card I : ℝ≥0)+1)
  have p₂ : 0 < z₂ := by dsimp [z₂]; positivity
  obtain ⟨w, wp, wd, jit⟩ := choose_buffer hB dp d1 aa p₂
  let c := a*gauge d
  let V (i : S.J) := cell ((S.branch i).site-S.width) d c
  let T : Frame := ⟨I, inferInstance, fun q => child (S.branch q.1) S.width d c q.2,
    w, d, insert (d,α) S.tests, S.err+2*ζ⟩
  have geo (i : S.J) (j : Fin m) :
      w ≤ (V i j).start ∧ (S.branch i).site-S.width ≤ (V i j).start-w ∧
      (V i j).start ≤ (S.branch i).site ∧
      ∀ k < j.val, (V i k).start+(V i k).len ≤ (V i j).start-w :=
    child_geometry (H.inside i) wd pack j.isLt c
  have ev (i : S.J) (j : Fin m) (ω : Ω) :
      ω ∈ (T.branch (i,j)).event B ↔ ω ∈ (S.branch i).event B ∧
        (V i j).hit (B · ω) ∧ ∀ k < j.val, ¬ (V i k).hit (B · ω) :=
    child_event _ _ _ _ _ _
  refine ⟨T, ?_, dp, dR, rfl⟩
  constructor
  · exact wp
  · rintro ⟨i,j⟩
    exact (geo i j).1
  · rintro ⟨i,j⟩
    exact (geo i j).2.2.1.trans (H.bound i)
  · rintro ⟨i,j⟩ v hv
    change v ∈ (S.branch i).past ∪ (Finset.range j.val).image (V i) at hv
    rcases Finset.mem_union.mp hv with old | new
    · exact (H.past i v old).trans (geo i j).2.1
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp new
      exact (geo i j).2.2.2 k (Finset.mem_range.mp hk)
  · rintro ⟨i,j⟩ v hv
    change v ∈ insert (V i j) (S.branch i).future at hv
    rcases Finset.mem_insert.mp hv with rfl | old
    · exact le_rfl
    · exact (geo i j).2.2.1.trans (H.future i v old)
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    apply Set.disjoint_left.mpr
    intro ω hx hy
    obtain ⟨px, yj, fj⟩ := (ev i j ω).mp hx
    obtain ⟨py, yl, fl⟩ := (ev k l ω).mp hy
    by_cases par : i=k
    · subst k
      have ne : j ≠ l := fun eq => h (eq ▸ rfl)
      rcases lt_or_gt_of_ne ne with jl | lj
      · exact fl _ jl yj
      · exact fj _ lj yl
    · exact Set.disjoint_left.mp (H.disjoint par) px py
  · change S.err+2*ζ < η
    have id := tsub_add_cancel_of_le H.budget.le
    have r : 3*ζ = η-S.err := by dsimp [ζ]; field_simp
    linarith
  · intro Z
    let miss (i : S.J) := {ω | ∀ j : Fin m, ¬(V i j).hit (B · ω)}
    let bad (q : I) := jitter B (V q.1 q.2).start d w a α Z
    have sm : P (⋃ i, miss i) ≤ (ζ : ℝ≥0∞) := union_budget miss ζ
      (fun i => small ((S.branch i).site-S.width))
    have sb : P (⋃ q, bad q) ≤ (ζ : ℝ≥0∞) := union_budget bad ζ
      (fun ⟨i,j⟩ => jit _ (geo i j).1 Z)
    have incl : (T.quality B Z)ᶜ ⊆ ((S.quality B Z)ᶜ ∪ ⋃ i, miss i) ∪ ⋃ q, bad q := by
      intro ω fail
      by_contra absent
      have nb := not_or.mp absent
      have nm := not_or.mp nb.1
      have prev : ω ∈ S.quality B Z := by by_contra hp; exact nm.1 hp
      obtain ⟨i, active, ok⟩ := prev
      have ex : ∃ j : Fin m, (V i j).hit (B · ω) := by
        by_contra! hm
        exact nm.2 (mem_iUnion.mpr ⟨i, hm⟩)
      obtain ⟨j, hit, first⟩ := first_true _ ex
      apply fail
      refine ⟨(i,j), (ev i j ω).mpr ⟨active, hit, fun k hk => first ⟨k, hk.trans j.isLt⟩ hk⟩, ?_⟩
      intro z hz band p hp
      change z ∈ Icc ((V i j).start-w) (V i j).start at band
      change p ∈ insert (d,α) S.tests at hp
      rcases Finset.mem_insert.mp hp with rfl | old
      · by_contra! low
        exact nb.2 (mem_iUnion.mpr ⟨(i,j), hit, z, hz, band, low⟩)
      · exact ok z hz ⟨(geo i j).2.1.trans band.1, band.2.trans (geo i j).2.2.1⟩ p old
    have h := (measure_mono incl).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (H.cover Z) sm)) sb))
    apply h.trans_eq
    change (S.err : ℝ≥0∞)+ζ+ζ = ((S.err+2*ζ : ℝ≥0) : ℝ≥0∞)
    norm_cast
    ring

private lemma finish_frame (hB : IsPreBrownianReal B P) {S : Frame} {η : ℝ≥0}
    (H : Sound S B P η) (F : Finset ℝ≥0) :
    ∃ G : Finset ℝ≥0, P {ω | ¬ ∃ t ∈ G, t ≤ 1 ∧
      (∀ p ∈ S.tests, p.2 ≤ ratio B ω t p.1) ∧ ∀ h ∈ F, -(1/2 : ℝ) ≤ ratio B ω t h} ≤
      (η : ℝ≥0∞) + P (downEvent B 0 F) := by
  classical
  let site (j : S.J) := (S.branch j).site
  let G := Finset.univ.image site
  let D (j : S.J) := (S.branch j).event B ∩ downEvent B (site j) F
  have each (j : S.J) : P (D j) ≤ P ((S.branch j).event B) * P (downEvent B 0 F) :=
    branch_down_bound hB (S.branch j) (fun v hv => (H.past j v hv).trans tsub_le_self)
      (H.future j) F
  have mass : ∑ j, P ((S.branch j).event B) ≤ 1 := by
    have h := measure_iUnion₀ (μ := P) (f := fun j => (S.branch j).event B)
      (fun i j h => (H.disjoint h).aedisjoint) (fun j => branch_meas hB _)
    rw [tsum_fintype] at h
    rw [← h]
    exact prob_le_one
  have bad : P (⋃ j, D j) ≤ P (downEvent B 0 F) := by
    calc
      _ ≤ ∑ j, P (D j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j, P ((S.branch j).event B)*P (downEvent B 0 F) := Finset.sum_le_sum fun j _ => each j
      _ = (∑ j, P ((S.branch j).event B))*P (downEvent B 0 F) := (Finset.sum_mul ..).symm
      _ ≤ _ := by simpa using mul_le_mul_left mass (P (downEvent B 0 F))
  refine ⟨G, ?_⟩
  apply le_trans (measure_mono (t := (S.quality B G)ᶜ ∪ ⋃ j, D j) ?_)
    ((measure_union_le _ _).trans (add_le_add ((H.cover G).trans (by exact_mod_cast H.budget.le)) bad))
  intro ω fail
  by_contra hn
  have absent := not_or.mp hn
  have ok : ω ∈ S.quality B G := by by_contra h; exact absent.1 h
  obtain ⟨j, active, good⟩ := ok
  have mem : site j ∈ G := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  apply fail
  refine ⟨site j, mem, H.bound j, good _ mem ⟨tsub_le_self, le_rfl⟩, ?_⟩
  intro h hh
  by_contra! hbad
  exact absent.2 (mem_iUnion.mpr ⟨j, active, h, hh, hbad⟩)

lemma finite_search (hB : IsPreBrownianReal B P) (η : ℝ≥0) (hη : 0 < η) :
    ∃ d : ℕ → ℝ≥0, Tendsto d atTop (𝓝[>] 0) ∧
      ∀ (n : ℕ) (F : Finset ℝ≥0), ∃ G : Finset ℝ≥0,
        P {ω | ¬ ∃ t ∈ G, t ≤ 1 ∧
          (∀ i ≤ n, 1 - 1 / ((i : ℝ) + 1) ≤ ratio B ω t (d i)) ∧
          ∀ h ∈ F, -(1 / 2 : ℝ) ≤ ratio B ω t h} ≤
          (η : ℝ≥0∞) + P {ω | ∃ h ∈ F, ratio B ω 0 h < -(1 / 2 : ℝ)} := by
  classical
  let α (n : ℕ) := 1 - 1/((n : ℝ)+1)
  let cap (n : ℕ) : ℝ≥0 := 1/((n : ℝ≥0)+1)
  let State := {S : Frame // Sound S B P η}
  have step (n : ℕ) (S : State) : ∃ T : State,
      0 < T.val.step ∧ T.val.step < cap n ∧ T.val.tests = insert (T.val.step,α n) S.val.tests := by
    have hα : 0 ≤ α n := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hα1 : α n < 1 := sub_lt_self _ (by positivity)
    obtain ⟨T, hT, p, cap', e⟩ := advance hB S.property hα hα1 (R := cap n) (by dsimp [cap]; positivity)
    exact ⟨⟨T, hT⟩, p, cap', e⟩
  choose next spec using step
  let frames : ℕ → State := Nat.rec ⟨rootFrame, root_sound hη⟩ next
  let d (n : ℕ) := (frames (n+1)).val.step
  have pos (n : ℕ) : 0 < d n := (spec n (frames n)).1
  have bound (n : ℕ) : d n ≤ cap n := (spec n (frames n)).2.1.le
  have mem (n i : ℕ) (hi : i ≤ n) : (d i,α i) ∈ (frames (n+1)).val.tests := by
    induction n generalizing i with
    | zero =>
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      change (d 0,α 0) ∈ (next 0 (frames 0)).val.tests
      rw [(spec 0 (frames 0)).2.2]
      exact Finset.mem_insert_self _ _
    | succ n ih =>
      change (d i,α i) ∈ (next (n+1) (frames (n+1))).val.tests
      rw [(spec (n+1) (frames (n+1))).2.2]
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih _ (Nat.le_of_lt_succ h))
  have tend : Tendsto d atTop (𝓝 (0 : ℝ≥0)) := by
    apply NNReal.tendsto_coe.mp
    change Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0)
    apply squeeze_zero (fun n => (d n).property) _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro n
    simpa [cap] using (NNReal.coe_le_coe.mpr (bound n))
  refine ⟨d, tendsto_nhdsWithin_iff.mpr ⟨tend, Eventually.of_forall pos⟩, fun n F => ?_⟩
  obtain ⟨G, hg⟩ := finish_frame hB (frames (n+1)).property F
  refine ⟨G, (measure_mono ?_).trans hg⟩
  rintro ω fail ⟨t, ht, ht1, hu, hd⟩
  exact fail ⟨t, ht, ht1, fun i hi => hu _ (mem n i hi), hd⟩

end OMA.OneSidedBrownian

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711
open scoped NNReal ENNReal Topology

namespace OMA.OneSidedBrownian

lemma continuous_ratio_base {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t => B t ω)) (h : ℝ≥0) :
    Continuous (fun t => ratio B ω t h) :=
  ((hc.comp (continuous_id.add continuous_const)).sub hc).div_const _

lemma continuous_ratio_step {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t => B t ω)) (t : ℝ≥0) {r : ℝ≥0} (hr : r < 1) :
    Continuous (fun h : Ioo (0 : ℝ≥0) r => ratio B ω t h) := by
  have hpos (h : Ioo (0 : ℝ≥0) r) : (0 : ℝ) < (h.val : ℝ) := by exact_mod_cast h.property.1
  have hlt (h : Ioo (0 : ℝ≥0) r) : (h.val : ℝ) < 1 := by
    exact_mod_cast h.property.2.trans hr
  have hlog (h : Ioo (0 : ℝ≥0) r) : 0 < Real.log (1 / (h.val : ℝ)) :=
    Real.log_pos ((one_lt_div (hpos h)).2 (hlt h))
  have idc : Continuous (fun h : Ioo (0 : ℝ≥0) r => (h.val : ℝ)) :=
    NNReal.continuous_coe.comp continuous_subtype_val
  have recip : Continuous (fun h : Ioo (0 : ℝ≥0) r => 1 / (h.val : ℝ)) :=
    continuous_const.div idc (fun h => (hpos h).ne')
  unfold ratio
  apply ((hc.comp (continuous_const.add continuous_subtype_val)).sub continuous_const).div
  · exact ((continuous_const.mul idc).mul
      (recip.log (fun h => (div_pos one_pos (hpos h)).ne'))).sqrt
  · intro h
    exact (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) (hpos h)) (hlog h))).ne'

lemma frequent_up_of_sequence {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    {d : ℕ → ℝ≥0} (hd : Tendsto d atTop (𝓝[>] 0))
    (hu : ∀ i : ℕ, 1 - 1 / ((i : ℝ) + 1) ≤ ratio B ω t (d i)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ h in 𝓝[>] (0 : ℝ≥0), 1 - ε ≤ ratio B ω t h := by
  intro ε hε
  have he : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  exact hd.frequently (he.mono fun i hi => (sub_le_sub_left hi.le 1).trans (hu i)).frequently

lemma exclude_down_of_dense_tests {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {t r : ℝ≥0}
    (hc : Continuous (fun s => B s ω)) (hr : r ∈ Ioo (0 : ℝ≥0) 1)
    {q : ℕ → Ioo (0 : ℝ≥0) r} (hq : DenseRange q)
    (hd : ∀ i, -(1 / 2 : ℝ) ≤ ratio B ω t (q i)) : ¬ FastDown B ω t := by
  have hall (h : Ioo (0 : ℝ≥0) r) : -(1 / 2 : ℝ) ≤ ratio B ω t h :=
    hq.induction_on h (isClosed_le continuous_const (continuous_ratio_step hc t hr.2)) hd
  have low : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), -(1 / 2 : ℝ) ≤ ratio B ω t h :=
    mem_of_superset (Ioo_mem_nhdsGT hr.1) (fun h hh => hall ⟨h, hh⟩)
  intro hdown
  obtain ⟨h, hbad, hgood⟩ := ((hdown.2 (1 / 4) (by norm_num)).and_eventually low).exists
  linarith

end OMA.OneSidedBrownian

open OMA.OneSidedBrownian

theorem OMA.solution : type_of% @OMA.S_mo_196711.main := by
  classical
  intro Ω _ P _ B hB
  let regular : Set Ω := {ω | Continuous (fun t => B t ω) ∧
    ∀ t : ℝ≥0, t ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), ratio B ω t h ≤ 1 + ε}
  have hreg : P regularᶜ = 0 := ae_iff.mp (hB.cont.and (uniform_upper hB))
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [show (⊥ : ℝ≥0∞) = 0 from rfl, zero_add]
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨r, hr, horigin⟩ := origin_down_control hB η hη
  obtain ⟨d, hd, hgrid⟩ := finite_search hB.toIsPreBrownianReal η hη
  obtain ⟨v, hv⟩ := exists_between hr.1
  let : Nonempty (Ioo (0 : ℝ≥0) r) := ⟨⟨v, hv⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (Ioo (0 : ℝ≥0) r)
  let sites (ω : Ω) (n : ℕ) : Set ℝ≥0 := {t | t ≤ 1 ∧ ∀ i ≤ n,
    1 - 1 / ((i : ℝ) + 1) ≤ ratio B ω t (d i) ∧ -(1 / 2 : ℝ) ≤ ratio B ω t (q i)}
  have nest (ω : Ω) {n m : ℕ} (hnm : n ≤ m) : sites ω m ⊆ sites ω n :=
    fun _ ht => ⟨ht.1, fun i hi => ht.2 i (hi.trans hnm)⟩
  let fail (n : ℕ) : Set Ω := {ω | ¬ (sites ω n).Nonempty}
  have increasing : Monotone fail := fun _ _ hnm ω hn hm => hn (hm.mono (nest ω hnm))
  have each (n : ℕ) : P (fail n) ≤ (η : ℝ≥0∞) + η := by
    let F := (Finset.range (n + 1)).image (fun i => (q i : ℝ≥0))
    obtain ⟨G, bound⟩ := hgrid n F
    refine (measure_mono ?_).trans (bound.trans (add_le_add le_rfl ?_))
    · intro ω hf hex
      obtain ⟨t, _, ht, hup, hlo⟩ := hex
      apply hf
      refine ⟨t, ht, fun i hi => ⟨hup i hi, hlo _ ?_⟩⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    · refine (measure_mono ?_).trans horigin
      rintro ω ⟨h, hh, hb⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨_, (q i).property, hb⟩
  have probFail : P (⋃ n, fail n) ≤ (η : ℝ≥0∞) + η := by
    rw [increasing.measure_iUnion]
    exact iSup_le each
  have cover : {ω | ¬ ∃ t : ℝ≥0, t ≤ 1 ∧ FastUp B ω t ∧ ¬ FastDown B ω t} ⊆
      regularᶜ ∪ ⋃ n, fail n := by
    intro ω hbad
    by_contra hout
    have hregular : ω ∈ regular := by
      by_contra h
      exact hout (Or.inl h)
    have nonempty (n : ℕ) : (sites ω n).Nonempty := by
      by_contra h
      exact hout (Or.inr (mem_iUnion.mpr ⟨n, h⟩))
    have closed (n : ℕ) : IsClosed (sites ω n) := by
      have hset : sites ω n = Iic 1 ∩ ⋂ i : ℕ, ⋂ _ : i ≤ n,
          {t | 1 - 1 / ((i : ℝ) + 1) ≤ ratio B ω t (d i) ∧
            -(1 / 2 : ℝ) ≤ ratio B ω t (q i)} := by
        ext t
        simp [sites]
      rw [hset]
      apply isClosed_Iic.inter
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        (isClosed_le continuous_const (continuous_ratio_base hregular.1 (d i))).inter
          (isClosed_le continuous_const (continuous_ratio_base hregular.1 (q i)))
    have compact : IsCompact (sites ω 0) :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).of_isClosed_subset (closed 0)
        (fun _ ht => ⟨bot_le, ht.1⟩)
    obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (sites ω) (fun _ => nest ω (Nat.le_succ _)) nonempty compact closed
    have hall := mem_iInter.mp ht
    have ht1 := (hall 0).1
    exact hbad ⟨t, ht1, ⟨hregular.2 t ht1, frequent_up_of_sequence hd
      (fun i => ((hall i).2 i le_rfl).1)⟩,
      exclude_down_of_dense_tests hregular.1 hr hq (fun i => ((hall i).2 i le_rfl).2)⟩
  calc
    _ ≤ P (regularᶜ ∪ ⋃ n, fail n) := measure_mono cover
    _ ≤ P regularᶜ + P (⋃ n, fail n) := measure_union_le _ _
    _ = P (⋃ n, fail n) := by rw [hreg, zero_add]
    _ ≤ (η : ℝ≥0∞) + η := probFail
    _ = ε := by rw [← ENNReal.coe_add, add_halves]
