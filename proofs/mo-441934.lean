import OMAStatements.S_mo_441934
import Mathlib

namespace OMA.MO441934

open MeasureTheory Filter Topology Set

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]

lemma exists_enum : ∃ e : ℕ → Set X, (∀ i, IsOpen (e i)) ∧
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ i, x ∈ e i ∧ e i ⊆ U := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  have hc : (insert ∅ b).Countable := hbc.insert ∅
  obtain ⟨e, he⟩ := hc.exists_eq_range (insert_nonempty _ _)
  refine ⟨e, fun i => ?_, fun U hU x hx => ?_⟩
  · have : e i ∈ insert ∅ b := by rw [he]; exact mem_range_self i
    rcases this with h | h
    · rw [h]; exact isOpen_empty
    · exact hb.isOpen h
  · obtain ⟨v, hvb, hxv, hvU⟩ := hb.exists_subset_of_mem_open hx hU
    have : v ∈ range e := by rw [← he]; exact mem_insert_of_mem _ hvb
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, hxv, hvU⟩

/-- enumeration of a countable basis -/
noncomputable def en : ℕ → Set X := (exists_enum (X := X)).choose

lemma en_open (i : ℕ) : IsOpen (en i : Set X) := (exists_enum (X := X)).choose_spec.1 i

lemma en_basis (U : Set X) (hU : IsOpen U) (x : X) (hx : x ∈ U) :
    ∃ i, x ∈ (en i : Set X) ∧ en i ⊆ U := (exists_enum (X := X)).choose_spec.2 U hU x hx

/-- finite unions of basis sets -/
noncomputable def VU (T : Finset ℕ) : Set X := ⋃ i ∈ T, en i

lemma VU_meas (T : Finset ℕ) : MeasurableSet (VU T : Set X) :=
  (isOpen_biUnion fun i _ => en_open i).measurableSet

lemma approx (μ : Measure X) [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S)
    {ε : ENNReal} (hε : ε ≠ 0) : ∃ T : Finset ℕ, μ (symmDiff S (VU T)) < ε + ε := by
  obtain ⟨U, hSU, hUo, -, hUS⟩ := hS.exists_isOpen_sdiff_lt (measure_ne_top μ S) hε
  classical
  let F : ℕ → Finset ℕ := fun N => (Finset.range N).filter (fun i => en i ⊆ U)
  let W : ℕ → Set X := fun N => U \ VU (F N)
  have hVU : ∀ N, VU (F N) ⊆ U := by
    intro N x hx
    simp only [VU, F, mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨i, ⟨-, hiU⟩, hxi⟩ := hx
    exact hiU hxi
  have hWm : ∀ N, NullMeasurableSet (W N) μ := fun N =>
    (hUo.measurableSet.diff (VU_meas _)).nullMeasurableSet
  have hWanti : Antitone W := by
    intro N M hNM x hx
    refine ⟨hx.1, fun h => hx.2 ?_⟩
    simp only [VU, F, mem_iUnion, Finset.mem_filter, Finset.mem_range] at h ⊢
    obtain ⟨i, ⟨hi, hiU⟩, hxi⟩ := h
    exact ⟨i, ⟨by omega, hiU⟩, hxi⟩
  have hWinter : (⋂ N, W N) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hxU : x ∈ U
    · obtain ⟨i, hxi, hiU⟩ := en_basis U hUo x hxU
      refine ⟨i + 1, fun h => h.2 ?_⟩
      simp only [VU, F, mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨i, ⟨by omega, hiU⟩, hxi⟩
    · exact ⟨0, fun h => hxU h.1⟩
  have ht := tendsto_measure_iInter_atTop hWm hWanti ⟨0, measure_ne_top μ _⟩
  rw [hWinter, measure_empty] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  refine ⟨F N, ?_⟩
  have hsub : symmDiff S (VU (F N)) ⊆ (U \ S) ∪ W N := by
    intro x hx
    rcases hx with ⟨hxS, hxV⟩ | ⟨hxV, hxS⟩
    · exact Or.inr ⟨hSU hxS, hxV⟩
    · exact Or.inl ⟨hVU N hxV, hxS⟩
  calc μ (symmDiff S (VU (F N))) ≤ μ ((U \ S) ∪ W N) := measure_mono hsub
    _ ≤ μ (U \ S) + μ (W N) := measure_union_le _ _
    _ < ε + ε := ENNReal.add_lt_add hUS hN

open scoped Classical in
/-- the classifier attached to a pair of finite unions of basis sets -/
noncomputable def cls (T : Finset ℕ × Finset ℕ) (x : X) : Fin 3 :=
  if x ∈ VU T.1 then 1 else if x ∈ VU T.2 then 2 else 0

lemma cls_meas (T : Finset ℕ × Finset ℕ) : Measurable (cls T : X → Fin 3) := by
  unfold cls
  exact Measurable.ite (VU_meas _) measurable_const
    (Measurable.ite (VU_meas _) measurable_const measurable_const)

lemma cls_eq (f : X → Fin 3) (T1 T2 : Finset ℕ) (x : X)
    (h1 : x ∉ symmDiff (f ⁻¹' {1}) (VU T1)) (h2 : x ∉ symmDiff (f ⁻¹' {2}) (VU T2)) :
    cls (T1, T2) x = f x := by
  simp only [Set.mem_symmDiff, mem_preimage, mem_singleton_iff, not_or, not_and, not_not] at h1 h2
  have h3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  unfold cls
  rcases h3 (f x) with h | h | h <;> split_ifs with ha hb <;> simp_all

/-- a surjective enumeration of the index pairs -/
noncomputable def φ : ℕ → Finset ℕ × Finset ℕ := (exists_surjective_nat _).choose

lemma φ_surj : Function.Surjective φ := (exists_surjective_nat _).choose_spec

/-- the countable family of candidate classifiers -/
noncomputable def gk (k : ℕ) : X → Fin 3 := cls (φ k)

lemma gk_meas (k : ℕ) : Measurable (gk k : X → Fin 3) := cls_meas _

lemma density (ρ : Measure (X × Fin 3)) [IsProbabilityMeasure ρ] (f : X → Fin 3)
    (hf : Measurable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, ρ.real {p | gk k p.1 ≠ p.2} ≤ ρ.real {p | f p.1 ≠ p.2} + δ := by
  set μ := ρ.map Prod.fst
  have hε : ENNReal.ofReal (δ / 4) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨T1, hT1⟩ := approx μ (hf (measurableSet_singleton 1)) hε
  obtain ⟨T2, hT2⟩ := approx μ (hf (measurableSet_singleton 2)) hε
  obtain ⟨k, hk⟩ := φ_surj (T1, T2)
  refine ⟨k, ?_⟩
  set A := symmDiff (f ⁻¹' {1}) (VU T1)
  set B := symmDiff (f ⁻¹' {2}) (VU T2)
  have hsub : {p : X × Fin 3 | gk k p.1 ≠ p.2} ⊆ {p | f p.1 ≠ p.2} ∪ Prod.fst ⁻¹' (A ∪ B) := by
    intro p hp
    by_contra hcon
    simp only [mem_union, mem_setOf_eq, mem_preimage, not_or, not_not] at hcon
    obtain ⟨hfp, h1, h2⟩ := hcon
    apply hp
    rw [← hfp, gk, hk]
    exact cls_eq f T1 T2 p.1 h1 h2
  have e2 : ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) = ENNReal.ofReal (δ / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have e4 : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have key : ρ {p | gk k p.1 ≠ p.2} ≤ ρ {p | f p.1 ≠ p.2} + ENNReal.ofReal δ := by
    calc ρ {p | gk k p.1 ≠ p.2} ≤ ρ ({p | f p.1 ≠ p.2} ∪ Prod.fst ⁻¹' (A ∪ B)) := measure_mono hsub
      _ ≤ ρ {p | f p.1 ≠ p.2} + ρ (Prod.fst ⁻¹' (A ∪ B)) := measure_union_le _ _
      _ ≤ ρ {p | f p.1 ≠ p.2} + (μ A + μ B) := by
          gcongr
          exact (Measure.le_map_apply measurable_fst.aemeasurable _).trans (measure_union_le _ _)
      _ ≤ ρ {p | f p.1 ≠ p.2} + ENNReal.ofReal δ := by
          gcongr
          calc μ A + μ B ≤ (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) +
              (ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4)) := add_le_add hT1.le hT2.le
            _ = ENNReal.ofReal δ := by rw [e2, e4]
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) key
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at this
  exact this

end OMA.MO441934

namespace OMA.MO441934

open MeasureTheory Filter Topology Set

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]

/-- error set of the `k`-th candidate classifier -/
def Sk (k : ℕ) : Set (X × Fin 3) := {p | gk k p.1 ≠ p.2}

lemma Sk_meas (k : ℕ) : MeasurableSet (Sk k : Set (X × Fin 3)) :=
  (measurableSet_eq_fun ((gk_meas k).comp measurable_fst) measurable_snd).compl

/-- the 0-1 loss of the `k`-th candidate -/
noncomputable def loss (k : ℕ) : X × Fin 3 → ℝ := (Sk k).indicator 1

lemma loss_meas (k : ℕ) : Measurable (loss k : X × Fin 3 → ℝ) :=
  measurable_one.indicator (Sk_meas k)

lemma loss_nonneg (k : ℕ) (p : X × Fin 3) : 0 ≤ loss k p := by
  unfold loss; by_cases h : p ∈ Sk k <;> simp [h]

lemma loss_le_one (k : ℕ) (p : X × Fin 3) : loss k p ≤ 1 := by
  unfold loss; by_cases h : p ∈ Sk k <;> simp [h]

/-- empirical risk of the `k`-th candidate on the sample `D` -/
noncomputable def emp (n k : ℕ) (D : Fin n → X × Fin 3) : ℝ := (∑ i, loss k (D i)) / n

lemma emp_meas (n k : ℕ) : Measurable (emp n k : (Fin n → X × Fin 3) → ℝ) := by
  unfold emp
  exact (Finset.measurable_sum _ fun i _ => (loss_meas k).comp (measurable_pi_apply i)).div_const _

lemma emp_nonneg (n k : ℕ) (D : Fin n → X × Fin 3) : 0 ≤ emp n k D :=
  div_nonneg (Finset.sum_nonneg fun i _ => loss_nonneg k _) (Nat.cast_nonneg n)

lemma emp_le_one (n k : ℕ) (D : Fin n → X × Fin 3) : emp n k D ≤ 1 := by
  unfold emp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [div_le_one (by exact_mod_cast hn)]
  calc ∑ i, loss k (D i) ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => loss_le_one k _
    _ = n := by simp

/-- number of candidates used with `n` samples -/
def Kn (n : ℕ) : ℕ := Nat.sqrt n

/-- `k` minimizes the empirical risk among the first `Kn n + 1` candidates -/
def P (n : ℕ) (D : Fin n → X × Fin 3) (k : ℕ) : Prop :=
  k ≤ Kn n ∧ ∀ j, j ≤ Kn n → emp n k D ≤ emp n j D

lemma exP (n : ℕ) (D : Fin n → X × Fin 3) : ∃ k, P n D k := by
  obtain ⟨k, hk, hmin⟩ := (Finset.range (Kn n + 1)).exists_min_image (fun k => emp n k D)
    ⟨0, by simp⟩
  refine ⟨k, ?_, fun j hj => hmin j ?_⟩
  · have := Finset.mem_range.1 hk; omega
  · exact Finset.mem_range.2 (by omega)

open scoped Classical in
/-- the selected index (first empirical risk minimizer) -/
noncomputable def kh (n : ℕ) (D : Fin n → X × Fin 3) : ℕ := Nat.find (exP n D)

open scoped Classical in
lemma kh_spec (n : ℕ) (D : Fin n → X × Fin 3) : P n D (kh n D) := by
  unfold kh; exact Nat.find_spec (exP n D)

lemma P_meas (n k : ℕ) : Measurable (fun D : Fin n → X × Fin 3 => P n D k) := by
  unfold P
  exact Measurable.and measurable_const (Measurable.forall fun j => Measurable.imp measurable_const
    (measurableSet_setOfPred.1 (measurableSet_le (emp_meas n k) (emp_meas n j))))

open scoped Classical in
lemma kh_meas (n : ℕ) : Measurable (kh n : (Fin n → X × Fin 3) → ℕ) := by
  refine measurable_to_countable' fun k => ?_
  have : kh n ⁻¹' {k} = {D : Fin n → X × Fin 3 | P n D k ∧ ∀ m, m < k → ¬ P n D m} := by
    ext D
    simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq, kh]
    exact Nat.find_eq_iff _
  rw [this]
  exact measurableSet_setOfPred.2 ((P_meas n k).and (Measurable.forall fun m =>
    Measurable.imp measurable_const (P_meas n m).not))

/-- the learning rule -/
noncomputable def rule (n : ℕ) (D : Fin n → X × Fin 3) : X → Fin 3 := gk (kh n D)

lemma rule_meas (n : ℕ) :
    Measurable (fun q : (Fin n → X × Fin 3) × X => rule n q.1 q.2) := by
  have hG : Measurable (fun q : ℕ × X => gk q.1 q.2) := by
    apply measurable_from_prod_countable_right
    intro k
    exact gk_meas k
  have hK : Measurable (fun q : (Fin n → X × Fin 3) × X => (kh n q.1, q.2)) :=
    ((kh_meas n).comp measurable_fst).prodMk measurable_snd
  have e : (fun q : (Fin n → X × Fin 3) × X => rule n q.1 q.2) =
      (fun q : ℕ × X => gk q.1 q.2) ∘ (fun q : (Fin n → X × Fin 3) × X => (kh n q.1, q.2)) := rfl
  rw [e]
  exact hG.comp hK

variable (ρ : Measure (X × Fin 3)) [IsProbabilityMeasure ρ]

lemma sq_bound (n : ℕ) (hn : 0 < n) (k : ℕ) :
    ∫ D, (emp n k D - ρ.real (Sk k)) ^ 2 ∂(Measure.pi fun _ : Fin n => ρ) ≤ 1 / n := by
  set r := ρ.real (Sk k) with hr
  set μn := Measure.pi fun _ : Fin n => ρ with hμn
  set W : X × Fin 3 → ℝ := fun p => loss k p - r with hWdef
  have hW : Measurable W := (loss_meas k).sub_const r
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr1 : r ≤ 1 := measureReal_le_one
  have hWb : ∀ p, -1 ≤ W p ∧ W p ≤ 1 := fun p => by
    have := loss_nonneg k p; have := loss_le_one k p
    simp only [hWdef]; constructor <;> linarith
  have hint0 : ∫ p, W p ∂ρ = 0 := by
    have hli : Integrable (loss k) ρ := (integrable_const (1:ℝ)).indicator (Sk_meas k)
    simp only [hWdef]
    rw [integral_sub hli (integrable_const r)]
    show ∫ p, (Sk k).indicator 1 p ∂ρ - ∫ _p, r ∂ρ = 0
    rw [integral_indicator_one (Sk_meas k)]
    simp [r]
  have hevalint : ∀ i : Fin n, ∫ D, W (D i) ∂μn = 0 := by
    intro i
    calc ∫ D, W (D i) ∂μn = ∫ p, W p ∂(μn.map (Function.eval i)) :=
          (integral_map (measurable_pi_apply i).aemeasurable hW.aestronglyMeasurable).symm
      _ = ∫ p, W p ∂ρ := by rw [hμn, (measurePreserving_eval (fun _ : Fin n => ρ) i).map_eq]
      _ = 0 := hint0
  have hWi : ∀ i : Fin n, Measurable fun D : Fin n → X × Fin 3 => W (D i) :=
    fun i => hW.comp (measurable_pi_apply i)
  have hint_ij : ∀ i j : Fin n, Integrable (fun D => W (D i) * W (D j)) μn := by
    intro i j
    refine Integrable.of_bound ((hWi i).mul (hWi j)).aestronglyMeasurable 1
      (ae_of_all _ fun D => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have a1 : |W (D i)| ≤ 1 := abs_le.2 (hWb (D i))
    have a2 : |W (D j)| ≤ 1 := abs_le.2 (hWb (D j))
    calc |W (D i)| * |W (D j)| ≤ 1 * 1 := mul_le_mul a1 a2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcross : ∀ i j : Fin n, ∫ D, W (D i) * W (D j) ∂μn ≤ if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      calc ∫ D, W (D i) * W (D i) ∂μn ≤ ∫ _D, (1:ℝ) ∂μn :=
            integral_mono (hint_ij i i) (integrable_const 1) (fun D => by
              have h1 := hWb (D i); nlinarith)
        _ = 1 := by simp
    · have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => ρ) (X := fun _ => W)
          (fun _ => hW.aemeasurable)).indepFun hij
      have := hind.integral_mul_eq_mul_integral (hWi i).aestronglyMeasurable
        (hWi j).aestronglyMeasurable
      rw [show (fun D : Fin n → X × Fin 3 => W (D i) * W (D j)) =
        (fun D => W (D i)) * (fun D => W (D j)) from rfl, this, hevalint i, hevalint j]
      simp
  have hsum : ∫ D, (∑ i, W (D i)) ^ 2 ∂μn ≤ n := by
    have : (fun D : Fin n → X × Fin 3 => (∑ i, W (D i)) ^ 2) =
        fun D => ∑ i, ∑ j, W (D i) * W (D j) := by
      ext D; rw [sq, Finset.sum_mul_sum]
    rw [this, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j)]
    calc ∑ i, ∫ D, ∑ j, W (D i) * W (D j) ∂μn
        = ∑ i, ∑ j, ∫ D, W (D i) * W (D j) ∂μn := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact integral_finsetSum _ fun j _ => hint_ij i j
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1:ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcross i j
      _ = n := by simp
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have heq : ∀ D : Fin n → X × Fin 3,
      (emp n k D - r) ^ 2 = (∑ i, W (D i)) ^ 2 / (n:ℝ) ^ 2 := by
    intro D
    simp only [emp, hWdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [heq]
  rw [integral_div]
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hn'']
  nlinarith [hsum]

lemma abs_le_aux (y S t : ℝ) (ht : 0 < t) (hy : y ^ 2 ≤ S) : |y| ≤ S / (2 * t) + t / 2 := by
  have h1 : |y| * (2 * t) ≤ y ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (|y| - t), sq_abs y]
  have h2 : S / (2 * t) + t / 2 = (S + t ^ 2) / (2 * t) := by
    rw [add_div, mul_comm 2 t, pow_two, mul_div_mul_left _ _ ht.ne']
  rw [h2, le_div_iff₀ (by positivity)]
  linarith

lemma pointwise (n : ℕ) (D : Fin n → X × Fin 3) (k0 : ℕ) (hk0 : k0 ≤ Kn n) {t : ℝ}
    (ht : 0 < t) :
    ρ.real {p | rule n D p.1 ≠ p.2} ≤ ρ.real (Sk k0) +
      (∑ j ∈ Finset.range (Kn n + 1), (emp n j D - ρ.real (Sk j)) ^ 2) / t + t := by
  set Ssum := ∑ j ∈ Finset.range (Kn n + 1), (emp n j D - ρ.real (Sk j)) ^ 2 with hSsum
  have hP := kh_spec n D
  have hb : ∀ j, j ≤ Kn n → |emp n j D - ρ.real (Sk j)| ≤ Ssum / (2 * t) + t / 2 := by
    intro j hj
    apply abs_le_aux _ _ _ ht
    exact Finset.single_le_sum (f := fun j => (emp n j D - ρ.real (Sk j)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
  have h1 := hb (kh n D) hP.1
  have h2 := hb k0 hk0
  have h3 := hP.2 k0 hk0
  have e : ρ.real {p | rule n D p.1 ≠ p.2} = ρ.real (Sk (kh n D)) := rfl
  have h4 : Ssum / (2 * t) + t / 2 + (Ssum / (2 * t) + t / 2) = Ssum / t + t := by
    field_simp; ring
  rw [e]
  have a1 := neg_abs_le (emp n (kh n D) D - ρ.real (Sk (kh n D)))
  have a2 := le_abs_self (emp n k0 D - ρ.real (Sk k0))
  linarith

lemma risk_meas (n : ℕ) :
    Measurable (fun D : Fin n → X × Fin 3 => ρ.real {p | rule n D p.1 ≠ p.2}) := by
  have hSS : MeasurableSet {q : (Fin n → X × Fin 3) × (X × Fin 3) | rule n q.1 q.2.1 ≠ q.2.2} :=
    (measurableSet_eq_fun ((rule_meas n).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)).compl
  exact (measurable_measure_prodMk_left (ν := ρ) hSS).ennreal_toReal

end OMA.MO441934

namespace OMA.MO441934

open MeasureTheory Filter Topology Set

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]

variable (ρ : Measure (X × Fin 3)) [IsProbabilityMeasure ρ]

theorem consistent :
    Tendsto (fun n : ℕ => (∫ D, ρ.real {p | rule n D p.1 ≠ p.2} ∂(Measure.pi fun _ : Fin n => ρ)) -
      ⨅ g : {g : X → Fin 3 // Measurable g}, ρ.real {p | g.1 p.1 ≠ p.2}) atTop (𝓝 0) := by
  set R := ⨅ g : {g : X → Fin 3 // Measurable g}, ρ.real {p | g.1 p.1 ≠ p.2} with hRdef
  have hbdd : BddBelow
      (range fun g : {g : X → Fin 3 // Measurable g} => ρ.real {p | g.1 p.1 ≠ p.2}) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact measureReal_nonneg⟩
  have hRle : ∀ g : X → Fin 3, Measurable g → R ≤ ρ.real {p | g p.1 ≠ p.2} :=
    fun g hg => ciInf_le hbdd ⟨g, hg⟩
  have hint : ∀ n, Integrable (fun D : Fin n → X × Fin 3 => ρ.real {p | rule n D p.1 ≠ p.2})
      (Measure.pi fun _ : Fin n => ρ) := fun n =>
    Integrable.of_bound (risk_meas ρ n).aestronglyMeasurable 1 (ae_of_all _ fun D => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hlow : ∀ n, R ≤ ∫ D, ρ.real {p | rule n D p.1 ≠ p.2} ∂(Measure.pi fun _ : Fin n => ρ) := by
    intro n
    calc R = ∫ _D, R ∂(Measure.pi fun _ : Fin n => ρ) := by simp
      _ ≤ _ := integral_mono (integrable_const R) (hint n) (fun D => hRle _ (gk_meas _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have : Nonempty {g : X → Fin 3 // Measurable g} := ⟨⟨fun _ => 0, measurable_const⟩⟩
  obtain ⟨⟨f, hf⟩, hfR⟩ := exists_lt_of_ciInf_lt (show R < R + ε / 4 by linarith)
  obtain ⟨k0, hk0⟩ := density ρ f hf (show 0 < ε / 4 by linarith)
  have ht : 0 < ε / 4 := by linarith
  refine ⟨max k0 (⌈32 / ε ^ 2⌉₊ + 1) * max k0 (⌈32 / ε ^ 2⌉₊ + 1), fun n hn => ?_⟩
  have hKM : max k0 (⌈32 / ε ^ 2⌉₊ + 1) ≤ Kn n := Nat.le_sqrt.2 hn
  have hk0K : k0 ≤ Kn n := le_trans (le_max_left _ _) hKM
  have hCK : ⌈32 / ε ^ 2⌉₊ + 1 ≤ Kn n := le_trans (le_max_right _ _) hKM
  have hK1 : 1 ≤ Kn n := by omega
  have hnpos : 0 < n := Nat.sqrt_pos.1 (lt_of_lt_of_le zero_lt_one hK1)
  set μn := Measure.pi fun _ : Fin n => ρ with hμn
  set K := Kn n with hKdef
  have hY : ∀ j, Integrable (fun D => (emp n j D - ρ.real (Sk j)) ^ 2) μn := fun j =>
    Integrable.of_bound (((emp_meas n j).sub_const _).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun D => by
        have := emp_nonneg n j D; have := emp_le_one n j D
        have : 0 ≤ ρ.real (Sk j) := measureReal_nonneg
        have : ρ.real (Sk j) ≤ 1 := measureReal_le_one
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hsumint : Integrable
      (fun D => (∑ j ∈ Finset.range (K + 1), (emp n j D - ρ.real (Sk j)) ^ 2) / (ε / 4)) μn :=
    (integrable_finsetSum _ fun j _ => hY j).div_const _
  have hrhs_int : Integrable (fun D => ρ.real (Sk k0) +
      (∑ j ∈ Finset.range (K + 1), (emp n j D - ρ.real (Sk j)) ^ 2) / (ε / 4) + ε / 4) μn :=
    ((integrable_const _).add hsumint).add (integrable_const _)
  have hmono := integral_mono (hint n) hrhs_int (fun D => pointwise ρ n D k0 hk0K ht)
  have hcalc : ∫ D, (ρ.real (Sk k0) +
      (∑ j ∈ Finset.range (K + 1), (emp n j D - ρ.real (Sk j)) ^ 2) / (ε / 4) + ε / 4) ∂μn
      = ρ.real (Sk k0) +
        (∑ j ∈ Finset.range (K + 1), ∫ D, (emp n j D - ρ.real (Sk j)) ^ 2 ∂μn) / (ε / 4)
        + ε / 4 := by
    have hA : Integrable (fun D => ρ.real (Sk k0) +
        (∑ j ∈ Finset.range (K + 1), (emp n j D - ρ.real (Sk j)) ^ 2) / (ε / 4)) μn :=
      (integrable_const _).add hsumint
    rw [integral_add hA (integrable_const _),
      integral_add (integrable_const _) hsumint, integral_div,
      integral_finsetSum _ (fun j _ => hY j)]
    simp
  have hsumle : (∑ j ∈ Finset.range (K + 1), ∫ D, (emp n j D - ρ.real (Sk j)) ^ 2 ∂μn)
      ≤ ((K:ℝ) + 1) * (1 / n) := by
    calc _ ≤ ∑ j ∈ Finset.range (K + 1), (1 / (n:ℝ)) :=
          Finset.sum_le_sum fun j _ => sq_bound ρ n hnpos j
      _ = ((K:ℝ) + 1) * (1 / n) := by simp
  have hK32 : 32 / ε ^ 2 < (K:ℝ) := by
    have h1 : ((⌈32 / ε ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hCK
    have h2 := Nat.le_ceil (32 / ε ^ 2)
    push_cast at h1
    linarith
  have hKpos : (0:ℝ) < K := by
    have : (1:ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  have hK1r : (1:ℝ) ≤ K := by exact_mod_cast hK1
  have hnK : (K:ℝ) * K ≤ n := by exact_mod_cast Nat.sqrt_le n
  have h32 : 32 < (K:ℝ) * ε ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hK32; linarith
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  have hKn : ((K:ℝ) + 1) * (1 / n) ≤ ε / 4 * (ε / 4) := by
    rw [mul_one_div, div_le_iff₀ hnr]
    nlinarith [mul_le_mul_of_nonneg_left hnK (sq_nonneg ε), mul_lt_mul_of_pos_left h32 hKpos]
  have hupper : ∫ D, ρ.real {p | rule n D p.1 ≠ p.2} ∂μn ≤ ρ.real (Sk k0) + ε / 4 + ε / 4 := by
    calc ∫ D, ρ.real {p | rule n D p.1 ≠ p.2} ∂μn
        ≤ ∫ D, (ρ.real (Sk k0) +
          (∑ j ∈ Finset.range (K + 1), (emp n j D - ρ.real (Sk j)) ^ 2) / (ε / 4) + ε / 4) ∂μn :=
          hmono
      _ = _ := hcalc
      _ ≤ ρ.real (Sk k0) + (((K:ℝ) + 1) * (1 / n)) / (ε / 4) + ε / 4 := by
          gcongr
      _ ≤ ρ.real (Sk k0) + (ε / 4 * (ε / 4)) / (ε / 4) + ε / 4 := by
          gcongr
      _ = ρ.real (Sk k0) + ε / 4 + ε / 4 := by
          rw [mul_div_assoc, div_self ht.ne', mul_one]
  have hk0' : ρ.real (Sk k0) ≤ ρ.real {p | f p.1 ≠ p.2} + ε / 4 := hk0
  have hfR' : ρ.real {p | f p.1 ≠ p.2} < R + ε / 4 := hfR
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · linarith [hlow n]
  · linarith

end OMA.MO441934

theorem OMA.solution : type_of% @OMA.S_mo_441934.main := by
  intro d
  refine ⟨OMA.MO441934.rule, fun n => OMA.MO441934.rule_meas n, fun ρ hρ => ?_⟩
  exact OMA.MO441934.consistent ρ
