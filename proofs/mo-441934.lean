import OMAStatements.S_mo_441934
import Mathlib

-- Problem: can we get a family of classifiers f_n with E[R(f_n)] - R(f_B) -> 0 (MathOverflow 441934)
-- Statement: statements/mo-441934.lean (declaration OMA.S_mo_441934.main)
-- Credit: @mjkang-estrella
-- Proof: a histogram (partitioning) rule on the refining partitions countablePartition of the
-- countably generated space R^d, with partition index k_n growing slowly; the estimation error
-- is controlled by a variance bound per cell, the approximation error by approximating every
-- measurable classifier by cell-constant ones (set-ring approximation).
open MeasureTheory ProbabilityTheory Filter Topology

namespace X441934

variable {Ω : Type*} [MeasurableSpace Ω]

lemma abs_le_amgm (y t : ℝ) (ht : 0 < t) : |y| ≤ (y ^ 2 / t + t) / 2 := by
  have h1 : 0 ≤ (|y| - t) ^ 2 := sq_nonneg _
  have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_add' _ _ _ ht.ne', le_div_iff₀ ht] at *
  nlinarith

/-- Per-cell estimation bound. -/
lemma integral_abs_freq_le (ρ : Measure Ω) [IsProbabilityMeasure ρ] {T : Set Ω}
    (hT : MeasurableSet T) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) :
    ∫ s, |(∑ i : Fin n, T.indicator (fun _ => (1:ℝ)) (s i)) / n - (ρ T).toReal|
        ∂(Measure.pi fun _ : Fin n => ρ)
      ≤ 1 / (2 * n * t) + t / 2 := by
  set μ := Measure.pi fun _ : Fin n => ρ with hμ
  set Xf : Ω → ℝ := T.indicator (fun _ => (1:ℝ)) with hXf
  have hXm : Measurable Xf := (measurable_const.indicator hT)
  have hXb : ∀ x, Xf x ∈ Set.Icc (0:ℝ) 1 := by
    intro x; by_cases hx : x ∈ T <;> simp [hXf, hx]
  have hXL : MemLp Xf 2 ρ := memLp_of_bounded (Filter.Eventually.of_forall hXb)
    hXm.aestronglyMeasurable 2
  set S : (Fin n → Ω) → ℝ := ∑ i : Fin n, fun ω => Xf (ω i) with hS
  have hSapp : ∀ s, S s = ∑ i : Fin n, Xf (s i) := by
    intro s; simp [hS, Finset.sum_apply]
  have hSm : Measurable S := by
    rw [show S = fun s => ∑ i : Fin n, Xf (s i) from funext hSapp]
    exact Finset.measurable_sum _ (fun i _ => hXm.comp (measurable_pi_apply i))
  have hSb : ∀ s, |S s| ≤ n := by
    intro s; rw [hSapp]
    calc |∑ i : Fin n, Xf (s i)| ≤ ∑ i : Fin n, |Xf (s i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
          rw [abs_of_nonneg (hXb _).1]; exact (hXb _).2)
      _ = n := by simp
  have hSint : Integrable S μ :=
    Integrable.of_bound hSm.aestronglyMeasurable n (Filter.Eventually.of_forall
      (fun s => by rw [Real.norm_eq_abs]; exact hSb s))
  have hEX : ∀ i : Fin n, ∫ s, Xf (s i) ∂μ = (ρ T).toReal := by
    intro i
    have := (measurePreserving_eval (fun _ : Fin n => ρ) i)
    have h2 := integral_map (μ := μ) this.measurable.aemeasurable hXm.aestronglyMeasurable
    rw [this.map_eq] at h2
    rw [show (∫ s, Xf (s i) ∂μ) = ∫ x, Xf (Function.eval i x) ∂μ from rfl, ← h2]
    simp [hXf, integral_indicator hT, measureReal_def]
  have hint_i : ∀ i : Fin n, Integrable (fun s : Fin n → Ω => Xf (s i)) μ := fun i =>
    Integrable.of_bound ((hXm.comp (measurable_pi_apply i)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun s => by
        show ‖Xf (s i)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hXb _).1]; exact (hXb _).2)
  have hES : ∫ s, S s ∂μ = n * (ρ T).toReal := by
    simp_rw [hSapp]
    rw [integral_finsetSum _ (fun i _ => hint_i i)]
    simp [hEX]
  have hVar : Var[S; μ] ≤ n := by
    rw [hS, variance_sum_pi (fun _ => hXL)]
    calc ∑ _i : Fin n, Var[Xf; ρ] ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
          have := variance_le_sq_of_bounded (μ := ρ) (Filter.Eventually.of_forall hXb) hXm.aemeasurable
          have h4 : (((1:ℝ) - 0) / 2) ^ 2 = 1 / 4 := by norm_num
          linarith)
      _ = n := by simp
  have hVar' : ∫ s, (S s - n * (ρ T).toReal) ^ 2 ∂μ ≤ n := by
    rw [← hES, ← variance_eq_integral hSm.aemeasurable]; exact hVar
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hsqint : Integrable (fun s => (S s - n * (ρ T).toReal) ^ 2) μ := by
    have : MemLp (fun s => S s - n * (ρ T).toReal) 2 μ :=
      (memLp_of_bounded (a := -n - n * (ρ T).toReal) (b := n - n * (ρ T).toReal)
        (Filter.Eventually.of_forall (fun s => by
          have := abs_le.mp (hSb s); simp only [Pi.sub_apply, Set.mem_Icc]
          constructor <;> linarith))
        (hSm.sub measurable_const).aestronglyMeasurable 2)
    exact this.integrable_sq
  calc ∫ s, |(∑ i : Fin n, Xf (s i)) / n - (ρ T).toReal| ∂μ
      ≤ ∫ s, ((S s - n * (ρ T).toReal) ^ 2 / ((n:ℝ) ^ 2 * t) + t) / 2 ∂μ := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
        · exact ((hsqint.div_const _).add (integrable_const t)).div_const 2
        · refine Filter.Eventually.of_forall (fun s => ?_)
          have h := abs_le_amgm ((∑ i : Fin n, Xf (s i)) / n - (ρ T).toReal) t ht
          show _ ≤ ((S s - n * (ρ T).toReal) ^ 2 / ((n:ℝ) ^ 2 * t) + t) / 2
          rw [hSapp]
          convert h using 3
          field_simp
    _ = ((∫ s, (S s - n * (ρ T).toReal) ^ 2 ∂μ) / ((n:ℝ) ^ 2 * t) + t) / 2 := by
        rw [integral_div, integral_add (hsqint.div_const _) (integrable_const t), integral_div]
        simp
    _ ≤ (n / ((n:ℝ) ^ 2 * t) + t) / 2 := by
        gcongr
    _ = 1 / (2 * n * t) + t / 2 := by
        field_simp


open scoped Classical
open MeasurableSpace

variable {α : Type*} [MeasurableSpace α] [CountablyGenerated α]

noncomputable def P (α : Type*) [MeasurableSpace α] [CountablyGenerated α] (k : ℕ) :
    Finset (Set α) :=
  (finite_countablePartition α k).toFinset

lemma mem_P {k : ℕ} {A : Set α} : A ∈ P α k ↔ A ∈ countablePartition α k :=
  Set.Finite.mem_toFinset _

lemma measurableSet_of_mem_P {k : ℕ} {A : Set α} (hA : A ∈ P α k) : MeasurableSet A :=
  measurableSet_countablePartition k (mem_P.1 hA)

noncomputable def nu (ρ : Measure (α × Fin 3)) (j : Fin 3) (A : Set α) : ℝ :=
  (ρ (A ×ˢ {j})).toReal

noncomputable def corr (ρ : Measure (α × Fin 3)) (h : α → Fin 3) : ℝ :=
  (ρ {p | h p.1 = p.2}).toReal

noncomputable def V (ρ : Measure (α × Fin 3)) (k : ℕ) : ℝ :=
  ∑ A ∈ P α k, Finset.univ.sup' Finset.univ_nonempty (fun j => nu ρ j A)

lemma nu_nonneg (ρ : Measure (α × Fin 3)) (j : Fin 3) (A : Set α) : 0 ≤ nu ρ j A :=
  ENNReal.toReal_nonneg

lemma nu_le_one (ρ : Measure (α × Fin 3)) [IsProbabilityMeasure ρ] (j : Fin 3) (A : Set α) :
    nu ρ j A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma measure_eq_sum_cells (ρ : Measure (α × Fin 3)) {S : Set (α × Fin 3)}
    (hS : MeasurableSet S) (k : ℕ) :
    ρ S = ∑ A ∈ P α k, ρ (S ∩ A ×ˢ Set.univ) := by
  rw [← measure_biUnion_finset]
  · congr 1
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      exists_prop]
    constructor
    · intro hp
      exact ⟨countablePartitionSet k p.1, mem_P.2 (countablePartitionSet_mem k p.1), hp,
        mem_countablePartitionSet k p.1⟩
    · rintro ⟨A, -, hp, -⟩; exact hp
  · intro A hA B hB hAB
    have hd := disjoint_countablePartition (mem_P.1 hA) (mem_P.1 hB) hAB
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (Set.disjoint_prod.2 (Or.inl hd))
  · intro A hA
    exact hS.inter ((measurableSet_of_mem_P hA).prod MeasurableSet.univ)

lemma measurableSet_corr {h : α → Fin 3} (hh : Measurable h) :
    MeasurableSet {p : α × Fin 3 | h p.1 = p.2} :=
  measurableSet_eq_fun (hh.comp measurable_fst) measurable_snd

lemma corr_decomp (ρ : Measure (α × Fin 3)) [IsFiniteMeasure ρ] {h : α → Fin 3}
    (hh : Measurable h) (k : ℕ) :
    corr ρ h = ∑ A ∈ P α k, (ρ ({p | h p.1 = p.2} ∩ A ×ˢ Set.univ)).toReal := by
  rw [corr, measure_eq_sum_cells ρ (measurableSet_corr hh) k,
    ENNReal.toReal_sum (fun A _ => measure_ne_top _ _)]

lemma cell_const {h : α → Fin 3} {A : Set α} {c : Fin 3} (hc : ∀ x ∈ A, h x = c) :
    {p : α × Fin 3 | h p.1 = p.2} ∩ A ×ˢ Set.univ = A ×ˢ {c} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← h1, hc x h2]⟩
  · rintro ⟨h1, rfl⟩; exact ⟨hc x h1, h1⟩

lemma corr_le_V (ρ : Measure (α × Fin 3)) [IsFiniteMeasure ρ] {h : α → Fin 3}
    (hh : Measurable h) (k : ℕ)
    (hconst : ∀ A ∈ P α k, ∀ x ∈ A, ∀ y ∈ A, h x = h y) : corr ρ h ≤ V ρ k := by
  rw [corr_decomp ρ hh k, V]
  refine Finset.sum_le_sum (fun A hA => ?_)
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [Set.empty_prod, Set.inter_empty, measure_empty, ENNReal.toReal_zero]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ 0) (nu_nonneg ρ 0 ∅)
  · rw [cell_const (c := h x) (fun y hy => hconst A hA y hy x hx)]
    exact Finset.le_sup' (fun j => nu ρ j A) (Finset.mem_univ (h x))

/-! The histogram rule. -/

noncomputable def cnt {n : ℕ} (s : Fin n → α × Fin 3) (A : Set α) (j : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => s i ∈ A ×ˢ ({j} : Set (Fin 3)))).card

noncomputable def amax (c : Fin 3 → ℕ) : Fin 3 :=
  Classical.choose (Finset.exists_max_image Finset.univ c Finset.univ_nonempty)

lemma le_amax (c : Fin 3 → ℕ) (j : Fin 3) : c j ≤ c (amax c) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ c Finset.univ_nonempty)).2 j
    (Finset.mem_univ j)

noncomputable def rule (k n : ℕ) (s : Fin n → α × Fin 3) (x : α) : Fin 3 :=
  amax (fun j => cnt s (countablePartitionSet k x) j)

lemma rule_eq_of_mem {k n : ℕ} (s : Fin n → α × Fin 3) {A : Set α} (hA : A ∈ P α k)
    {x : α} (hx : x ∈ A) : rule k n s x = amax (fun j => cnt s A j) := by
  rw [rule, countablePartitionSet_of_mem (mem_P.1 hA) hx]

lemma measurable_cnt {n : ℕ} {A : Set α} (hA : MeasurableSet A) (j : Fin 3) :
    Measurable (fun s : Fin n → α × Fin 3 => cnt s A j) := by
  simp only [cnt, Finset.card_filter]
  exact Finset.measurable_sum _ (fun i _ => Measurable.ite
    ((measurable_pi_apply i) (hA.prod (measurableSet_singleton j))) measurable_const
    measurable_const)

lemma measurable_amax_cnt {n : ℕ} {A : Set α} (hA : MeasurableSet A) {β : Type*}
    [MeasurableSpace β] (F : (Fin 3 → ℕ) → β) :
    Measurable (fun s : Fin n → α × Fin 3 => F (fun j => cnt s A j)) :=
  (measurable_of_countable F).comp (measurable_pi_lambda _ (fun j => measurable_cnt hA j))

lemma measurable_rule (k n : ℕ) : Measurable (Function.uncurry (rule (α := α) k n)) := by
  refine measurable_to_countable' (fun j => ?_)
  have : Function.uncurry (rule (α := α) k n) ⁻¹' {j} =
      ⋃ A ∈ P α k, {s : Fin n → α × Fin 3 | amax (fun j => cnt s A j) = j} ×ˢ A := by
    ext ⟨s, x⟩
    simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_singleton_iff,
      Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      refine ⟨countablePartitionSet k x, mem_P.2 (countablePartitionSet_mem k x), ?_,
        mem_countablePartitionSet k x⟩
      rw [← h]; rfl
    · rintro ⟨A, hA, h1, h2⟩
      rw [rule_eq_of_mem s hA h2, h1]
  rw [this]
  exact Finset.measurableSet_biUnion _ (fun A hA =>
    (measurable_amax_cnt (measurableSet_of_mem_P hA) amax (measurableSet_singleton j)).prod
      (measurableSet_of_mem_P hA))

lemma measurable_rule_left (k n : ℕ) (s : Fin n → α × Fin 3) :
    Measurable (rule (α := α) k n s) := by
  have h := (measurable_rule (α := α) k n).comp
    ((measurable_const (a := s)).prodMk (measurable_id (α := α)))
  exact h

lemma corr_rule (ρ : Measure (α × Fin 3)) [IsFiniteMeasure ρ] (k n : ℕ)
    (s : Fin n → α × Fin 3) :
    corr ρ (rule k n s) = ∑ A ∈ P α k, nu ρ (amax (fun j => cnt s A j)) A := by
  rw [corr_decomp ρ (measurable_rule_left k n s) k]
  refine Finset.sum_congr rfl (fun A hA => ?_)
  rw [cell_const (fun x hx => rule_eq_of_mem s hA hx)]
  rfl

lemma cell_bound (q : Fin 3 → ℝ) (c : Fin 3 → ℕ) (n : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty q - q (amax c) ≤
      2 * ∑ j, |(c j : ℝ) / n - q j| := by
  obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  rw [hj0]
  have h1 : (c j0 : ℝ) / n ≤ (c (amax c) : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_amax c j0) (Nat.cast_nonneg n)
  have h2 : |(c j0 : ℝ) / n - q j0| ≤ ∑ j, |(c j : ℝ) / n - q j| :=
    Finset.single_le_sum (f := fun j => |(c j : ℝ) / n - q j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j0)
  have h3 : |(c (amax c) : ℝ) / n - q (amax c)| ≤ ∑ j, |(c j : ℝ) / n - q j| :=
    Finset.single_le_sum (f := fun j => |(c j : ℝ) / n - q j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)
  have h4 := neg_abs_le ((c j0 : ℝ) / n - q j0)
  have h5 := le_abs_self ((c (amax c) : ℝ) / n - q (amax c))
  linarith

lemma cnt_eq_sum {n : ℕ} (s : Fin n → α × Fin 3) (A : Set α) (j : Fin 3) :
    (cnt s A j : ℝ) = ∑ i, (A ×ˢ ({j} : Set (Fin 3))).indicator (fun _ => (1:ℝ)) (s i) := by
  simp only [cnt, Finset.card_filter, Set.indicator_apply]
  push_cast
  rfl

lemma est (ρ : Measure (α × Fin 3)) [IsProbabilityMeasure ρ] (k n : ℕ) (hn : 1 ≤ n)
    (t : ℝ) (ht : 0 < t) :
    V ρ k - ∫ s, corr ρ (rule k n s) ∂(Measure.pi fun _ : Fin n => ρ) ≤
      2 * ((P α k).card * 3 * (1 / (2 * n * t) + t / 2)) := by
  set μ := Measure.pi fun _ : Fin n => ρ with hμ
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hint_F : ∀ A ∈ P α k,
      Integrable (fun s : Fin n → α × Fin 3 => nu ρ (amax (fun j => cnt s A j)) A) μ := by
    intro A hA
    refine Integrable.of_bound
      (measurable_amax_cnt (measurableSet_of_mem_P hA) (fun c => nu ρ (amax c) A)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (nu_nonneg _ _ _)]
    exact nu_le_one _ _ _
  have hint_corr : Integrable (fun s => corr ρ (rule k n s)) μ := by
    simp_rw [corr_rule ρ k n]
    exact integrable_finsetSum _ hint_F
  have hcnt_le : ∀ (s : Fin n → α × Fin 3) A j, (cnt s A j : ℝ) ≤ n := by
    intro s A j
    have : cnt s A j ≤ n := by
      simpa [cnt] using Finset.card_filter_le Finset.univ (fun i => s i ∈ A ×ˢ ({j} : Set (Fin 3)))
    exact_mod_cast this
  have hint_term : ∀ A ∈ P α k, ∀ j : Fin 3,
      Integrable (fun s : Fin n → α × Fin 3 => |(cnt s A j : ℝ) / n - nu ρ j A|) μ := by
    intro A hA j
    refine Integrable.of_bound
      ((((measurable_from_nat (f := fun m : ℕ => (m:ℝ))).comp
        (measurable_cnt (n := n) (measurableSet_of_mem_P hA) j)).div_const (n:ℝ)).sub
        measurable_const).abs.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have h0 : 0 ≤ (cnt s A j : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hnpos.le
    have h1 : (cnt s A j : ℝ) / n ≤ 1 := (div_le_one hnpos).2 (hcnt_le s A j)
    have := nu_nonneg ρ j A
    have := nu_le_one ρ j A
    constructor <;> linarith
  calc V ρ k - ∫ s, corr ρ (rule k n s) ∂μ
      = ∫ s, (V ρ k - corr ρ (rule k n s)) ∂μ := by
        rw [integral_sub (integrable_const _) hint_corr]; simp
    _ ≤ ∫ s, 2 * ∑ A ∈ P α k, ∑ j, |(cnt s A j : ℝ) / n - nu ρ j A| ∂μ := by
        refine integral_mono ((integrable_const _).sub hint_corr)
          ((integrable_finsetSum _ (fun A hA => integrable_finsetSum _
            (fun j _ => hint_term A hA j))).const_mul 2) (fun s => ?_)
        simp only
        rw [corr_rule ρ k n s, V, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum (fun A _ => cell_bound (fun j => nu ρ j A) _ n)
    _ = 2 * ∑ A ∈ P α k, ∑ j, ∫ s, |(cnt s A j : ℝ) / n - nu ρ j A| ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ (fun A hA => integrable_finsetSum _
            (fun j _ => hint_term A hA j))]
        congr 1
        refine Finset.sum_congr rfl (fun A hA => ?_)
        rw [integral_finsetSum _ (fun j _ => hint_term A hA j)]
    _ ≤ 2 * ∑ A ∈ P α k, ∑ _j : Fin 3, (1 / (2 * n * t) + t / 2) := by
        gcongr with A hA j
        simp_rw [cnt_eq_sum]
        exact integral_abs_freq_le ρ ((measurableSet_of_mem_P hA).prod
          (measurableSet_singleton j)) n hn t ht
    _ = 2 * ((P α k).card * 3 * (1 / (2 * n * t) + t / 2)) := by
        simp [Finset.sum_const]; ring


open scoped symmDiff

lemma mem_of_mem_cell {k : ℕ} {s : Set α} (hs : MeasurableSet[countableFiltration α k] s)
    {x y : α} (hx : x ∈ s) (hy : y ∈ countablePartitionSet k x) : y ∈ s := by
  obtain ⟨S, hS, rfl⟩ := (measurableSet_generateFrom_countablePartition_iff k s).1 hs
  obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.1 hx
  rw [countablePartitionSet_of_mem (hS hB) hxB] at hy
  exact Set.mem_sUnion_of_mem hy hB

lemma approx (ρ : Measure (α × Fin 3)) [IsFiniteMeasure ρ] {h : α → Fin 3}
    (hh : Measurable h) {ε : ℝ} (hε : 0 < ε) : ∃ K, ∀ k ≥ K, corr ρ h ≤ V ρ k + ε := by
  set C : Set (Set α) := {s | ∃ m, MeasurableSet[countableFiltration α m] s} with hCdef
  have hC : IsSetRing C := by
    refine ⟨⟨0, @MeasurableSet.empty α (countableFiltration α 0)⟩, ?_, ?_⟩
    · rintro s t ⟨m, hm⟩ ⟨m', hm'⟩
      exact ⟨max m m', ((countableFiltration α).mono (le_max_left m m') _ hm).union
        ((countableFiltration α).mono (le_max_right m m') _ hm')⟩
    · rintro s t ⟨m, hm⟩ ⟨m', hm'⟩
      exact ⟨max m m', ((countableFiltration α).mono (le_max_left m m') _ hm).diff
        ((countableFiltration α).mono (le_max_right m m') _ hm')⟩
  have hgen : (inferInstance : MeasurableSpace α) = generateFrom C := by
    apply le_antisymm
    · conv_lhs => rw [← generateFrom_iUnion_countablePartition α]
      refine generateFrom_mono (fun s hs => ?_)
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hs
      exact ⟨m, measurableSet_countableFiltration_of_mem m hm⟩
    · refine generateFrom_le (fun s hs => ?_)
      obtain ⟨m, hm⟩ := hs
      exact (countableFiltration α).le m _ hm
  have hcover : ∃ D : Set (Set α), D.Countable ∧ D ⊆ C ∧ (ρ.map Prod.fst) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, by
      simp only [Set.singleton_subset_iff]; exact ⟨0, @MeasurableSet.univ α (countableFiltration α 0)⟩, by simp⟩
  have hε3 : 0 < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by linarith)
  have hex : ∀ j : Fin 3, ∃ t ∈ C, (ρ.map Prod.fst) (t ∆ (h ⁻¹' {j})) < ENNReal.ofReal (ε / 3) :=
    fun j => exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC hcover hgen
      (hh (measurableSet_singleton j)) hε3
  choose Cj hCj hμCj using hex
  choose m hm using hCj
  refine ⟨Finset.univ.sup m, fun k hk => ?_⟩
  have hCk : ∀ j, MeasurableSet[countableFiltration α k] (Cj j) := fun j =>
    (countableFiltration α).mono ((Finset.le_sup (Finset.mem_univ j)).trans hk) _ (hm j)
  have hCm : ∀ j, MeasurableSet (Cj j) := fun j => (countableFiltration α).le k _ (hCk j)
  set h' : α → Fin 3 := fun x => if x ∈ Cj 0 then 0 else if x ∈ Cj 1 then 1 else 2 with hh'
  have hh'm : Measurable h' :=
    Measurable.ite (hCm 0) measurable_const (Measurable.ite (hCm 1) measurable_const
      measurable_const)
  have hconst : ∀ A ∈ P α k, ∀ x ∈ A, ∀ y ∈ A, h' x = h' y := by
    intro A hA x hx y hy
    have hcx := countablePartitionSet_of_mem (mem_P.1 hA) hx
    have hcy := countablePartitionSet_of_mem (mem_P.1 hA) hy
    have hiff : ∀ j, x ∈ Cj j ↔ y ∈ Cj j := fun j =>
      ⟨fun h1 => mem_of_mem_cell (hCk j) h1 (by rw [hcx]; exact hy),
       fun h1 => mem_of_mem_cell (hCk j) h1 (by rw [hcy]; exact hx)⟩
    simp only [hh', hiff 0, hiff 1]
  have hE : {x | h x ≠ h' x} ⊆ ⋃ j, Cj j ∆ (h ⁻¹' {j}) := by
    intro x hx
    by_contra hn
    simp only [Set.mem_iUnion, Set.mem_symmDiff, Set.mem_preimage, Set.mem_singleton_iff,
      not_exists, not_or, not_and, not_not] at hn
    have key : ∀ j, x ∈ Cj j ↔ h x = j := fun j => ⟨(hn j).1, (hn j).2⟩
    apply hx
    simp only [hh']
    split_ifs with h0 h1
    · exact ((key 0).1 h0)
    · exact ((key 1).1 h1)
    · have a0 : h x ≠ 0 := fun e => h0 ((key 0).2 e)
      have a1 : h x ≠ 1 := fun e => h1 ((key 1).2 e)
      revert a0 a1
      generalize h x = c
      fin_cases c <;> simp
  have hsub : {p : α × Fin 3 | h p.1 = p.2} ⊆
      {p : α × Fin 3 | h' p.1 = p.2} ∪ Prod.fst ⁻¹' {x | h x ≠ h' x} := by
    intro p hp
    by_cases e : h p.1 = h' p.1
    · left; simp only [Set.mem_setOf_eq] at hp ⊢; rw [← e]; exact hp
    · right; exact e
  have hF : ρ (Prod.fst ⁻¹' {x | h x ≠ h' x}) ≤ ∑ j, (ρ.map Prod.fst) (Cj j ∆ (h ⁻¹' {j})) :=
    (Measure.le_map_apply measurable_fst.aemeasurable _).trans
      ((measure_mono hE).trans (measure_iUnion_fintype_le _ _))
  have hFr : (ρ (Prod.fst ⁻¹' {x | h x ≠ h' x})).toReal ≤ ε := by
    calc (ρ (Prod.fst ⁻¹' {x | h x ≠ h' x})).toReal
        ≤ (∑ j, (ρ.map Prod.fst) (Cj j ∆ (h ⁻¹' {j}))).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => measure_ne_top _ _)) hF
      _ = ∑ j, ((ρ.map Prod.fst) (Cj j ∆ (h ⁻¹' {j}))).toReal :=
          ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)
      _ ≤ ∑ _j : Fin 3, ε / 3 := Finset.sum_le_sum (fun j _ =>
          ENNReal.toReal_le_of_le_ofReal (by linarith) (hμCj j).le)
      _ = ε := by simp; ring
  calc corr ρ h ≤ corr ρ h' + ε := by
        rw [corr, corr]
        calc (ρ {p : α × Fin 3 | h p.1 = p.2}).toReal
            ≤ (ρ {p : α × Fin 3 | h' p.1 = p.2} + ρ (Prod.fst ⁻¹' {x | h x ≠ h' x})).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
                ((measure_mono hsub).trans (measure_union_le _ _))
          _ = (ρ {p : α × Fin 3 | h' p.1 = p.2}).toReal +
                (ρ (Prod.fst ⁻¹' {x | h x ≠ h' x})).toReal :=
              ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
          _ ≤ _ := by linarith
    _ ≤ V ρ k + ε := by linarith [corr_le_V ρ hh'm k hconst]


lemma integrable_corr_rule (ρ : Measure (α × Fin 3)) [IsProbabilityMeasure ρ] (k n : ℕ) :
    Integrable (fun s => corr ρ (rule k n s)) (Measure.pi fun _ : Fin n => ρ) := by
  have hint_F : ∀ A ∈ P α k, Integrable (fun s : Fin n → α × Fin 3 =>
      nu ρ (amax (fun j => cnt s A j)) A) (Measure.pi fun _ : Fin n => ρ) := by
    intro A hA
    refine Integrable.of_bound
      (measurable_amax_cnt (measurableSet_of_mem_P hA) (fun c => nu ρ (amax c) A)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (nu_nonneg _ _ _)]
    exact nu_le_one _ _ _
  simp_rw [corr_rule ρ k n]
  exact integrable_finsetSum _ hint_F

lemma risk_eq (ρ : Measure (α × Fin 3)) [IsProbabilityMeasure ρ] {g : α → Fin 3}
    (hg : Measurable g) : (ρ {p | g p.1 ≠ p.2}).toReal = 1 - corr ρ g := by
  have : {p : α × Fin 3 | g p.1 ≠ p.2} = {p | g p.1 = p.2}ᶜ := rfl
  rw [this, prob_compl_eq_one_sub (measurableSet_corr hg), corr,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

noncomputable def kn (α : Type*) [MeasurableSpace α] [CountablyGenerated α] (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => (((P α k).card + 1) * (k + 1)) ^ 2 ≤ n) n

lemma final_bound (c k n : ℕ) (hkn : ((c + 1) * (k + 1)) ^ 2 ≤ n) :
    2 * ((c:ℝ) * 3 * (1 / (2 * n * (1 / (((c:ℝ) + 1) * (k + 1)))) +
      (1 / (((c:ℝ) + 1) * (k + 1))) / 2)) ≤ 6 / (k + 1) := by
  set a : ℝ := ((c:ℝ) + 1) * (k + 1) with ha
  have ha1 : 1 ≤ a := by
    have h1 : (1:ℝ) ≤ c + 1 := by linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
    have h2 : (1:ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    nlinarith
  have hapos : 0 < a := by linarith
  have hn : a ^ 2 ≤ n := by rw [ha]; exact_mod_cast hkn
  have hnpos : (0:ℝ) < n := by nlinarith
  have hc : (0:ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : 1 / (2 * (n:ℝ) * (1 / a)) = a / (2 * n) := by field_simp
  rw [e1]
  have e2 : a / (2 * n) ≤ 1 / (2 * a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e3 : (c:ℝ) / a ≤ 1 / (k + 1) := by
    rw [ha, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc 2 * ((c:ℝ) * 3 * (a / (2 * n) + 1 / a / 2))
      ≤ 2 * ((c:ℝ) * 3 * (1 / (2 * a) + 1 / a / 2)) := by gcongr
    _ = 6 * (c / a) := by field_simp; ring
    _ ≤ 6 * (1 / (k + 1)) := by gcongr
    _ = 6 / (k + 1) := by ring

theorem general (ρ : Measure (α × Fin 3)) [IsProbabilityMeasure ρ] :
    Tendsto (fun n => (∫ s, (ρ {p | rule (kn α n) n s p.1 ≠ p.2}).toReal
        ∂(Measure.pi fun _ : Fin n => ρ)) -
        ⨅ g : {g : α → Fin 3 // Measurable g}, (ρ {p | g.1 p.1 ≠ p.2}).toReal)
      atTop (𝓝 0) := by
  set bayes := ⨅ g : {g : α → Fin 3 // Measurable g}, (ρ {p | g.1 p.1 ≠ p.2}).toReal
    with hbayes
  have hbdd : BddBelow (Set.range fun g : {g : α → Fin 3 // Measurable g} =>
      (ρ {p | g.1 p.1 ≠ p.2}).toReal) := ⟨0, by rintro _ ⟨g, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hne : Nonempty {g : α → Fin 3 // Measurable g} := ⟨⟨fun _ => 0, measurable_const⟩⟩
  -- expected risk = 1 - expected correctness
  have hE : ∀ k n, ∫ s, (ρ {p | rule k n s p.1 ≠ p.2}).toReal ∂(Measure.pi fun _ : Fin n => ρ)
      = 1 - ∫ s, corr ρ (rule k n s) ∂(Measure.pi fun _ : Fin n => ρ) := by
    intro k n
    simp_rw [risk_eq ρ (measurable_rule_left k n _)]
    rw [integral_sub (integrable_const _) (integrable_corr_rule ρ k n)]
    simp
  -- lower bound
  have hlow : ∀ k n, ∫ s, corr ρ (rule k n s) ∂(Measure.pi fun _ : Fin n => ρ) ≤ 1 - bayes := by
    intro k n
    have : ∀ s, corr ρ (rule k n s) ≤ 1 - bayes := by
      intro s
      have h1 := ciInf_le hbdd ⟨rule k n s, measurable_rule_left k n s⟩
      rw [risk_eq ρ (measurable_rule_left k n s)] at h1
      linarith
    calc ∫ s, corr ρ (rule k n s) ∂(Measure.pi fun _ : Fin n => ρ)
        ≤ ∫ _s, (1 - bayes) ∂(Measure.pi fun _ : Fin n => ρ) :=
          integral_mono (integrable_corr_rule ρ k n) (integrable_const _) this
      _ = 1 - bayes := by simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (show bayes < bayes + ε / 3 by linarith)
  obtain ⟨K1, hK1⟩ := approx ρ g.2 (show 0 < ε / 3 by linarith)
  obtain ⟨K2, hK2⟩ := exists_nat_gt (18 / ε)
  set K := max K1 K2
  refine ⟨max K ((((P α K).card + 1) * (K + 1)) ^ 2), fun n hn => ?_⟩
  have hKn : K ≤ n := le_trans (le_max_left _ _) hn
  have hQK : (((P α K).card + 1) * (K + 1)) ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hk1 : K ≤ kn α n :=
    Nat.le_findGreatest (P := fun k => (((P α k).card + 1) * (k + 1)) ^ 2 ≤ n) hKn hQK
  have hQ : (((P α (kn α n)).card + 1) * (kn α n + 1)) ^ 2 ≤ n :=
    Nat.findGreatest_spec (P := fun k => (((P α k).card + 1) * (k + 1)) ^ 2 ≤ n) hKn hQK
  set k := kn α n with hk
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by positivity)) hQ
  have hest := est ρ k n hn1 (1 / (((P α k).card + 1) * (k + 1))) (by positivity)
  have hfb := final_bound (P α k).card k n hQ
  have hV : 1 - bayes - 2 * ε / 3 ≤ V ρ k := by
    have h1 := hK1 k (le_trans (le_max_left _ _) hk1)
    have h2 := risk_eq ρ g.2
    linarith
  have hK2' : 6 / ((k:ℝ) + 1) < ε / 3 := by
    have hk2 : (K2:ℝ) ≤ k := by exact_mod_cast (le_trans (le_max_right _ _) hk1)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hK2
    nlinarith
  have hl := hlow k n
  rw [Real.dist_eq, sub_zero, hE k n, abs_lt]
  constructor <;> linarith

end X441934

theorem OMA.solution : type_of% @OMA.S_mo_441934.main := by
  intro d
  refine ⟨fun n => X441934.rule (X441934.kn (EuclideanSpace ℝ (Fin d)) n) n,
    fun n => X441934.measurable_rule _ n, ?_⟩
  intro ρ _
  have h := X441934.general ρ
  unfold OMA.S_mo_441934.risk OMA.S_mo_441934.bayesRisk
  exact h
