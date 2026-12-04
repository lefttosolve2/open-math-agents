import OMAStatements.S_mo_484411
import Mathlib

/-!
The lower bound comes from the distance to the nearest point of the larger sample.
Matching by rank reduces both upper bounds to integrals of prefix-count imbalances.
The square-root bound uses the second moment of that count. For the bridge bound,
discard surplus down steps at running minima and reflect prefixes to count excursions.
-/


open MeasureTheory
open scoped BigOperators

namespace IntervalMatching

open OMA.S_mo_484411

noncomputable def nearestDistance {n : ℕ} (hn : 0 < n) (x : ℝ) (y : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => |x - y j|

theorem nearest_nonneg {n : ℕ} (hn : 0 < n) (x : ℝ) (y : Fin n → ℝ) :
    0 ≤ nearestDistance hn x y := by
  apply Finset.le_inf'
  exact fun j _ => abs_nonneg (x - y j)

theorem nearest_le_distance {n : ℕ} (hn : 0 < n) (x : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    nearestDistance hn x y ≤ |x - y j| :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem continuous_nearest {α : Type*} [TopologicalSpace α] {n : ℕ}
    (hn : 0 < n) {x : α → ℝ} {y : α → Fin n → ℝ} (hx : Continuous x)
    (hy : Continuous y) : Continuous (fun a => nearestDistance hn (x a) (y a)) := by
  unfold nearestDistance
  apply Continuous.finset_inf'_apply
  intro j _
  exact (hx.sub ((continuous_apply j).comp hy)).abs

theorem sum_nearest_le_matching {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ∑ i, nearestDistance hn (x i) y ≤ matchingCost x y := by
  unfold matchingCost
  have nonempty : (Set.range (fun assign : Fin m ↪ Fin n => ∑ i, |x i - y (assign i)|)).Nonempty :=
    ⟨_, ⟨Fin.castLEEmb hmn, rfl⟩⟩
  apply le_csInf nonempty
  rintro _ ⟨assign, rfl⟩
  exact Finset.sum_le_sum fun i _ => nearest_le_distance hn (x i) y (assign i)

theorem matchingCost_eq_finset_inf {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    matchingCost x y = Finset.univ.inf' ⟨Fin.castLEEmb hmn, Finset.mem_univ _⟩
      (fun assign : Fin m ↪ Fin n => ∑ i, |x i - y (assign i)|) := by
  classical
  unfold matchingCost
  apply le_antisymm
  · apply Finset.le_inf'
    intro assign _
    refine csInf_le ?_ ⟨assign, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  · have nonempty : (Set.range (fun assign : Fin m ↪ Fin n => ∑ i, |x i - y (assign i)|)).Nonempty :=
      ⟨_, ⟨Fin.castLEEmb hmn, rfl⟩⟩
    apply le_csInf nonempty
    rintro _ ⟨assign, rfl⟩
    exact Finset.inf'_le _ (Finset.mem_univ assign)

theorem continuous_matchingCost {α : Type*} [TopologicalSpace α] {m n : ℕ}
    (hmn : m ≤ n) {x : α → Fin m → ℝ} {y : α → Fin n → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun a => matchingCost (x a) (y a)) := by
  classical
  simp only [matchingCost_eq_finset_inf hmn]
  apply Continuous.finset_inf'_apply
  intro assign _
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp hx).sub ((continuous_apply (assign i)).comp hy)).abs

def unitInterval : Set ℝ := Set.Icc 0 1

def unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => unitInterval

def allowedSupply (x r : ℝ) : Set ℝ := unitInterval \ Set.Ioo (x - r) (x + r)

theorem measurable_allowedSupply (x r : ℝ) : MeasurableSet (allowedSupply x r) :=
  measurableSet_Icc.diff measurableSet_Ioo

theorem allowedSupply_measure (x r : ℝ) (hr : 0 ≤ r) :
    1 - 2 * r ≤ volume.real (allowedSupply x r) := by
  have finite : volume (unitInterval : Set ℝ) ≠ ⊤ := by
    simp [unitInterval, Real.volume_Icc]
  have complement := measureReal_sdiff_add_inter (μ := (volume : Measure ℝ))
    (s := unitInterval) (t := Set.Ioo (x - r) (x + r)) measurableSet_Ioo finite
  have unit : volume.real unitInterval = 1 := by norm_num [unitInterval, Real.volume_real_Icc]
  have width : volume.real (unitInterval ∩ Set.Ioo (x - r) (x + r)) ≤ 2 * r := by
    have finite' : volume (Set.Icc (x - r) (x + r)) ≠ ⊤ := by simp [Real.volume_Icc]
    refine (measureReal_mono (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self) finite').trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith : x - r ≤ x + r)]
    linarith
  unfold allowedSupply
  linarith only [complement, unit, width]

theorem nearest_tail_rectangle {n : ℕ} (hn : 0 < n) (x r : ℝ) :
    {y : Fin n → ℝ | r ≤ nearestDistance hn x y} ∩ unitCube n =
      Set.pi Set.univ fun _ => allowedSupply x r := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, unitCube, Set.mem_pi, Set.mem_univ,
    true_implies, allowedSupply, Set.mem_sdiff, Set.mem_Ioo]
  constructor
  · rintro ⟨dist, cube⟩ i
    refine ⟨cube i, ?_⟩
    rintro ⟨a, b⟩
    have lt : |x - y i| < r := abs_lt.mpr ⟨by linarith only [b], by linarith only [a]⟩
    exact (not_lt_of_ge (dist.trans (nearest_le_distance hn x y i))) lt
  · intro allowed
    refine ⟨?_, fun i => (allowed i).1⟩
    apply Finset.le_inf'
    intro i _
    by_contra! less
    have h := abs_lt.mp less
    exact (allowed i).2 ⟨by linarith [h.2], by linarith [h.1]⟩

theorem nearest_tail_bound {n : ℕ} (hn : 0 < n) (x r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    (1 - 2 * r)^n ≤ ((volume : Measure (Fin n → ℝ)).restrict (unitCube n)).real
      {y | r ≤ nearestDistance hn x y} := by
  have cont : Continuous (fun y : Fin n → ℝ => nearestDistance hn x y) :=
    continuous_nearest hn continuous_const continuous_id
  rw [measureReal_restrict_apply (measurableSet_le measurable_const cont.measurable),
    nearest_tail_rectangle hn]
  unfold Measure.real
  rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 2 * r) (allowedSupply_measure x r hr) n

theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have compact : IsCompact {y : Fin n → ℝ | ∀ i, y i ∈ unitInterval} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  convert compact using 1
  ext y
  simp [unitCube]

theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  rw [unitCube, volume_pi_pi]
  simp [unitInterval, Real.volume_Icc]

theorem nearest_le_one {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ unitInterval)
    {y : Fin n → ℝ} (hy : y ∈ unitCube n) : nearestDistance hn x y ≤ 1 := by
  let j : Fin n := ⟨0, hn⟩
  have hj : y j ∈ Set.Icc (0 : ℝ) 1 := Set.mem_pi.mp hy j (Set.mem_univ _)
  exact (nearest_le_distance hn x y j).trans (abs_le.mpr ⟨by linarith [hx.1, hj.2],
    by linarith [hx.2, hj.1]⟩)

theorem half_interval_integral (n : ℕ) :
    (∫ r in Set.Ioc (0 : ℝ) (1 / 2), (1 - 2 * r)^n) = 1 / (2 * ((n : ℝ) + 1)) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp_rw [sub_eq_add_neg, ← neg_mul]
  rw [intervalIntegral.integral_comp_add_mul (fun r : ℝ => r^n) (by norm_num : (-2 : ℝ) ≠ 0) 1]
  norm_num [integral_pow, smul_eq_mul, zero_pow (Nat.succ_ne_zero n), Nat.cast_succ] <;> ring

theorem nearest_integral_lower {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ unitInterval) :
    1 / (2 * ((n : ℝ) + 1)) ≤ ∫ y in unitCube n, nearestDistance hn x y := by
  let μ := (volume : Measure (Fin n → ℝ)).restrict (unitCube n)
  let tails (r : ℝ) := μ.real {y | r ≤ nearestDistance hn x y}
  have hf : Integrable (fun y => nearestDistance hn x y) μ :=
    (continuous_nearest hn continuous_const continuous_id).continuousOn.integrableOn_compact
      (isCompact_unitCube n)
  have hnonneg : 0 ≤ᵐ[μ] (fun y => nearestDistance hn x y) :=
    Filter.Eventually.of_forall (nearest_nonneg hn x)
  have hbounded : (fun y => nearestDistance hn x y) ≤ᵐ[μ] (fun _ => 1) := by
    filter_upwards [ae_restrict_mem (isCompact_unitCube n).measurableSet] with y hy
    exact nearest_le_one hn hx hy
  have tail_nonneg (r) : 0 ≤ tails r := ENNReal.toReal_nonneg
  have finite : μ Set.univ ≠ ⊤ := by simp [μ, volume_unitCube]
  have tail_le_one (r) : tails r ≤ 1 := by
    exact (measureReal_mono (Set.subset_univ _) finite).trans_eq (by
      simp [μ, Measure.real, volume_unitCube])
  have measurable_tail : Measurable tails := by
    apply Antitone.measurable
    intro a b hab
    exact measureReal_mono (fun _ hb => hab.trans hb) (measure_ne_top_of_subset (Set.subset_univ _) finite)
  have integrable_tail : IntegrableOn tails (Set.Ioc 0 1) := by
    have finite_interval : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Ioc]
    apply (integrableOn_const (C := (1 : ℝ)) finite_interval).mono'
      measurable_tail.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun r => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (tail_nonneg r)]
    exact tail_le_one r
  rw [hf.integral_eq_integral_Ioc_meas_le hnonneg hbounded, ← half_interval_integral n]
  have poly : Continuous (fun r : ℝ => (1 - 2 * r)^n) := by fun_prop
  calc
    (∫ r in Set.Ioc (0 : ℝ) (1 / 2), (1 - 2 * r)^n) ≤ ∫ r in Set.Ioc (0 : ℝ) (1 / 2), tails r := by
      apply setIntegral_mono_on
        ((poly.continuousOn.integrableOn_compact (K := Set.Icc (0 : ℝ) (1 / 2)) isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self) (integrable_tail.mono_set (Set.Ioc_subset_Ioc_right (by norm_num)))
        measurableSet_Ioc
      exact fun r hr => nearest_tail_bound hn x r hr.1.le hr.2
    _ ≤ ∫ r in Set.Ioc (0 : ℝ) 1, tails r := by
      exact setIntegral_mono_set integrable_tail (Filter.Eventually.of_forall tail_nonneg)
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right (by norm_num)))

def splitSamples (m n : ℕ) : (Fin (m + n) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ))

theorem splitSamples_measurePreserving (m n : ℕ) : MeasurePreserving (splitSamples m n)
    volume ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin n → ℝ))) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm)

theorem splitSamples_left (m n : ℕ) (u : Fin (m + n) → ℝ) (i : Fin m) :
    (splitSamples m n u).1 i = u (Fin.castAdd n i) := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm u (Sum.inl i) = _
  simpa only [finSumFinEquiv_symm_apply_castAdd] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m ⊕ Fin n => ℝ)
      finSumFinEquiv.symm u (Fin.castAdd n i)

theorem splitSamples_right (m n : ℕ) (u : Fin (m + n) → ℝ) (i : Fin n) :
    (splitSamples m n u).2 i = u (Fin.natAdd m i) := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm u (Sum.inr i) = _
  simpa only [finSumFinEquiv_symm_apply_natAdd] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m ⊕ Fin n => ℝ)
      finSumFinEquiv.symm u (Fin.natAdd m i)

theorem splitSamples_cube (m n : ℕ) :
    splitSamples m n ⁻¹' (unitCube m ×ˢ unitCube n) = unitCube (m + n) := by
  ext u
  simp only [Set.mem_preimage, Set.mem_prod, unitCube, Set.mem_pi, Set.mem_univ,
    true_implies, splitSamples_left, splitSamples_right]
  exact ⟨fun h i => Fin.addCases h.1 h.2 i, fun h => ⟨fun i => h _, fun j => h _⟩⟩

theorem expectedCost_eq_iterated (m n : ℕ) (hmn : m ≤ n) :
    expectedCost m n = ∫ x in unitCube m, ∫ y in unitCube n, matchingCost x y := by
  have cont : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) => matchingCost p.1 p.2) :=
    continuous_matchingCost hmn continuous_fst continuous_snd
  have int : IntegrableOn (fun p : (Fin m → ℝ) × (Fin n → ℝ) => matchingCost p.1 p.2)
      (unitCube m ×ˢ unitCube n) ((volume : Measure (Fin m → ℝ)).prod volume) :=
    cont.continuousOn.integrableOn_compact ((isCompact_unitCube m).prod (isCompact_unitCube n))
  calc
    expectedCost m n = ∫ u in splitSamples m n ⁻¹' (unitCube m ×ˢ unitCube n),
        matchingCost (splitSamples m n u).1 (splitSamples m n u).2 := by
      rw [splitSamples_cube]
      simp [expectedCost, unitCube, unitInterval, ← splitSamples_left m n, ← splitSamples_right m n]
    _ = ∫ p in unitCube m ×ˢ unitCube n, matchingCost p.1 p.2
          ∂((volume : Measure (Fin m → ℝ)).prod volume) :=
      (splitSamples_measurePreserving m n).setIntegral_preimage_emb
        (splitSamples m n).measurableEmbedding
        (fun p : (Fin m → ℝ) × (Fin n → ℝ) => matchingCost p.1 p.2) (unitCube m ×ˢ unitCube n)
    _ = _ := by
      have int' : Integrable (fun p : (Fin m → ℝ) × (Fin n → ℝ) => matchingCost p.1 p.2)
          (((volume : Measure (Fin m → ℝ)).restrict (unitCube m)).prod
            ((volume : Measure (Fin n → ℝ)).restrict (unitCube n))) := by
        rw [Measure.prod_restrict]
        exact int
      change (∫ p, matchingCost p.1 p.2 ∂
        (((volume : Measure (Fin m → ℝ)).prod volume).restrict (unitCube m ×ˢ unitCube n))) = _
      rw [← Measure.prod_restrict]
      exact integral_prod _ int'

theorem expectedCost_lower (m n : ℕ) (hmn : m ≤ n) :
    (m : ℝ) / (2 * ((n : ℝ) + 1)) ≤ expectedCost m n := by
  by_cases hn : 0 < n
  · rw [expectedCost_eq_iterated m n hmn]
    let lower := (m : ℝ) / (2 * ((n : ℝ) + 1))
    let μ := (volume : Measure (Fin m → ℝ)).restrict (unitCube m)
    let ν := (volume : Measure (Fin n → ℝ)).restrict (unitCube n)
    have cont : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) => matchingCost p.1 p.2) :=
      continuous_matchingCost hmn continuous_fst continuous_snd
    have hmatch : Integrable (fun p : (Fin m → ℝ) × (Fin n → ℝ) => matchingCost p.1 p.2) (μ.prod ν) := by
      unfold μ ν
      rw [Measure.prod_restrict]
      exact cont.continuousOn.integrableOn_compact ((isCompact_unitCube m).prod (isCompact_unitCube n))
    have hconst : Integrable (fun _ : Fin m → ℝ => lower) μ :=
      integrableOn_const (by simp [volume_unitCube])
    have normalize : ∫ _ : Fin m → ℝ, lower ∂μ = lower := by
      simp [μ, Measure.real, volume_unitCube]
    change lower ≤ ∫ x, (∫ y, matchingCost x y ∂ν) ∂μ
    rw [← normalize]
    apply integral_mono_ae hconst hmatch.integral_prod_left
    filter_upwards [ae_restrict_mem (isCompact_unitCube m).measurableSet] with x hx
    have eachInt (i : Fin m) : Integrable (fun y => nearestDistance hn (x i) y) ν :=
      (continuous_nearest hn continuous_const continuous_id).continuousOn.integrableOn_compact
        (isCompact_unitCube n)
    have matchInt : Integrable (fun y => matchingCost x y) ν :=
      (continuous_matchingCost hmn continuous_const continuous_id).continuousOn.integrableOn_compact
        (isCompact_unitCube n)
    calc
      lower = ∑ _ : Fin m, (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
        simp [lower, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ i : Fin m, ∫ y, nearestDistance hn (x i) y ∂ν := by
        exact Finset.sum_le_sum fun i _ => nearest_integral_lower hn (Set.mem_pi.mp hx i (Set.mem_univ _))
      _ = ∫ y, ∑ i : Fin m, nearestDistance hn (x i) y ∂ν := by
        rw [integral_finsetSum _ (fun i _ => eachInt i)]
      _ ≤ ∫ y, matchingCost x y ∂ν :=
        integral_mono (integrable_finsetSum _ (fun i _ => eachInt i)) matchInt
          (fun y => sum_nearest_le_matching hmn hn x y)
  · have hz : n = 0 := by omega
    have hm : m = 0 := by omega
    subst n
    subst m
    simp [expectedCost, matchingCost_eq_finset_inf (m := 0) (n := 0) (by decide)]

end IntervalMatching

namespace OMA.S_mo_484411

theorem first_visit (walk : ℕ → ℤ) (N : ℕ) (level : ℤ)
    (hstart : walk 0 < level) (hreaches : ∃ i ≤ N, level ≤ walk i)
    (hstep : ∀ i < N, walk (i + 1) = walk i + 1 ∨ walk (i + 1) = walk i - 1) :
    ∃ i ≤ N, walk i = level ∧ ∀ j < i, walk j < level := by
  classical
  let i := Nat.find hreaches
  have hi : i ≤ N ∧ level ≤ walk i := Nat.find_spec hreaches
  have hbefore (j : ℕ) (hj : j < i) : walk j < level := by
    by_cases h : level ≤ walk j
    · exact False.elim (Nat.find_min hreaches hj ⟨by omega, h⟩)
    · omega
  have hipos : 0 < i := by
    by_cases h : i = 0
    · rw [h] at hi
      omega
    · omega
  have hpred := hbefore (i - 1) (by omega)
  obtain h | h := hstep (i - 1) (by omega)
  · rw [show i - 1 + 1 = i by omega] at h
    exact ⟨i, hi.1, by omega, hbefore⟩
  · rw [show i - 1 + 1 = i by omega] at h
    omega

def reflectedWalk (walk : ℕ → ℤ) (pivot i : ℕ) : ℤ :=
  if i ≤ pivot then -walk i else walk i - 2 * walk pivot

theorem reflectedWalk_involutive (walk : ℕ → ℤ) (pivot : ℕ) :
    reflectedWalk (reflectedWalk walk pivot) pivot = walk := by
  funext i
  by_cases h : i ≤ pivot
  · simp [reflectedWalk, h]
  · simp only [reflectedWalk, if_neg h, if_pos (le_refl pivot)]
    omega

theorem reflectedWalk_step (walk : ℕ → ℤ) (pivot i : ℕ)
    (hstep : walk (i + 1) = walk i + 1 ∨ walk (i + 1) = walk i - 1) :
    reflectedWalk walk pivot (i + 1) = reflectedWalk walk pivot i + 1 ∨
      reflectedWalk walk pivot (i + 1) = reflectedWalk walk pivot i - 1 := by
  by_cases hprev : i < pivot
  · rw [reflectedWalk, if_pos (by omega), reflectedWalk, if_pos (show i ≤ pivot by omega)]
    omega
  · rw [reflectedWalk, if_neg (by omega), reflectedWalk]
    split
    · have heq : i = pivot := by omega
      subst pivot
      omega
    · omega

theorem reflectedWalk_first_negative_visit (walk : ℕ → ℤ) (pivot : ℕ) (level : ℤ)
    (hvisit : walk pivot = level) (hbefore : ∀ j < pivot, walk j < level) :
    reflectedWalk walk pivot pivot = -level ∧
      ∀ j < pivot, -level < reflectedWalk walk pivot j := by
  constructor
  · simp [reflectedWalk, hvisit]
  · intro j hj
    simp only [reflectedWalk, if_pos (show j ≤ pivot by omega)]
    have h := hbefore j hj
    omega

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open scoped BigOperators

private def upPositions {N : ℕ} (w : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => w i = true)

def upCount {N : ℕ} (w : Fin N → Bool) : ℕ := (upPositions w).card

def wordStep {N : ℕ} (w : Fin N → Bool) (i : ℕ) : ℤ :=
  if h : i < N then (if w ⟨i, h⟩ then 1 else -1) else 0

def wordWalk {N : ℕ} (w : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, wordStep w i

theorem wordWalk_zero {N : ℕ} (w : Fin N → Bool) : wordWalk w 0 = 0 := by
  simp [wordWalk]

theorem wordWalk_step {N : ℕ} (w : Fin N → Bool) (i : ℕ) (hi : i < N) :
    wordWalk w (i + 1) = wordWalk w i + 1 ∨ wordWalk w (i + 1) = wordWalk w i - 1 := by
  simp only [wordWalk, Finset.sum_range_succ, wordStep, dif_pos hi]
  cases w ⟨i, hi⟩ <;> simp [sub_eq_add_neg]

theorem wordWalk_end {N : ℕ} (w : Fin N → Bool) :
    wordWalk w N = 2 * (upCount w : ℤ) - N := by
  classical
  unfold wordWalk
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin N, ((if w i = true then (2 : ℤ) else 0) - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [wordStep, dif_pos i.isLt, Fin.eta]
      cases w i <;> decide
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
      simp [upCount, upPositions, mul_comm]

def flipPrefix {N : ℕ} (w : Fin N → Bool) (k : ℕ) (i : Fin N) : Bool :=
  if i.val < k then !w i else w i

theorem flipPrefix_involutive {N : ℕ} (pivot : ℕ) :
    Function.Involutive (flipPrefix (N := N) · pivot) := by
  intro w
  funext i
  by_cases h : i.val < pivot <;> simp [flipPrefix, h]

private theorem flipped_step {N : ℕ} (w : Fin N → Bool) (pivot i : ℕ) :
    wordStep (flipPrefix w pivot) i = if i < pivot then -wordStep w i else wordStep w i := by
  by_cases hi : i < N
  · by_cases hp : i < pivot
    · simp only [wordStep, dif_pos hi, flipPrefix, if_pos hp]
      cases w ⟨i, hi⟩ <;> decide
    · simp [wordStep, hi, flipPrefix, hp]
  · simp [wordStep, hi]

theorem wordWalk_flipPrefix {N : ℕ} (w : Fin N → Bool) (pivot i : ℕ) :
    wordWalk (flipPrefix w pivot) i = reflectedWalk (wordWalk w) pivot i := by
  induction i with
  | zero => simp [wordWalk_zero, reflectedWalk]
  | succ i ih =>
    rw [show wordWalk (flipPrefix w pivot) (i + 1) =
      wordWalk (flipPrefix w pivot) i + wordStep (flipPrefix w pivot) i from Finset.sum_range_succ _ _,
      ih, flipped_step]
    have hadd : wordWalk w (i + 1) = wordWalk w i + wordStep w i := Finset.sum_range_succ _ _
    by_cases hl : i < pivot
    · simp only [reflectedWalk, if_pos hl.le, if_pos (show i + 1 ≤ pivot by omega), if_pos hl, hadd]
      omega
    · have hafter : ¬ i + 1 ≤ pivot := by omega
      by_cases he : i = pivot
      · subst pivot
        simp [reflectedWalk, hafter, hadd]
        omega
      · have hi : ¬ i ≤ pivot := by omega
        simp [reflectedWalk, hafter, hi, hl, hadd]
        omega

def ReachingWords (N m j : ℕ) :=
  {w : Fin N → Bool // upCount w = m ∧ ∃ i ≤ N, (j : ℤ) ≤ wordWalk w i}

def FixedCountWords (N m : ℕ) := {w : Fin N → Bool // upCount w = m}

noncomputable instance (N m j : ℕ) : Fintype (ReachingWords N m j) := by
  classical
  unfold ReachingWords
  exact Fintype.ofFinite _

noncomputable instance (N m : ℕ) : Fintype (FixedCountWords N m) := by
  classical
  unfold FixedCountWords
  exact Fintype.ofFinite _

theorem card_fixedCountWords (N m : ℕ) :
    Fintype.card (FixedCountWords N m) = N.choose m := by
  classical
  let e : FixedCountWords N m ≃ ↥((Finset.univ : Finset (Fin N)).powersetCard m) :=
    { toFun := fun w => ⟨upPositions w.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, w.2⟩⟩
      invFun := fun s => ⟨(fun i => decide (i ∈ s.1)), by
        have hset : upPositions (fun i => decide (i ∈ s.1)) = s.1 := by
          ext i
          simp [upPositions]
        unfold upCount
        rw [hset]
        exact (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext i
        change decide (i ∈ upPositions w.1) = w.1 i
        simp [upPositions]
      right_inv := fun s => by
        apply Subtype.ext
        ext i
        change i ∈ upPositions (fun j => decide (j ∈ s.1)) ↔ i ∈ s.1
        simp [upPositions] }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

theorem card_reachingWords_le {N m j : ℕ} (hj : 0 < j) (hjm : j ≤ m) :
    Fintype.card (ReachingWords N m j) ≤ N.choose (m - j) := by
  classical
  have hv (w : ReachingWords N m j) :
      ∃ i ≤ N, wordWalk w.1 i = j ∧ ∀ k < i, wordWalk w.1 k < j :=
    first_visit (wordWalk w.1) N j (by rw [wordWalk_zero]; exact_mod_cast hj)
      w.2.2 (wordWalk_step w.1)
  let pivot (w : ReachingWords N m j) : ℕ := Classical.choose (hv w)
  have hspec (w : ReachingWords N m j) :
      pivot w ≤ N ∧ wordWalk w.1 (pivot w) = j ∧ ∀ k < pivot w, wordWalk w.1 k < j :=
    Classical.choose_spec (hv w)
  let reflect (w : ReachingWords N m j) : FixedCountWords N (m - j) :=
    ⟨flipPrefix w.1 (pivot w), by
      have hbefore := wordWalk_end w.1
      have hafter := wordWalk_end (flipPrefix w.1 (pivot w))
      have hcount : upCount w.1 = m := w.2.1
      have hs := hspec w
      rw [wordWalk_flipPrefix] at hafter
      have he : reflectedWalk (wordWalk w.1) (pivot w) N =
          wordWalk w.1 N - 2 * wordWalk w.1 (pivot w) := by
        by_cases hle : N ≤ pivot w
        · have hEq : N = pivot w := le_antisymm hle hs.1
          simp only [reflectedWalk, if_pos hle, hEq]
          omega
        · simp [reflectedWalk, hle]
      rw [he] at hafter
      omega⟩
  have hr (w : ReachingWords N m j) : wordWalk (reflect w).1 (pivot w) = -(j : ℤ) ∧
      ∀ i < pivot w, -(j : ℤ) < wordWalk (reflect w).1 i := by
    change wordWalk (flipPrefix w.1 (pivot w)) (pivot w) = _ ∧ _
    simp only [reflect, wordWalk_flipPrefix]
    exact reflectedWalk_first_negative_visit _ _ _ (hspec w).2.1 (hspec w).2.2
  have hinj : Function.Injective reflect := by
    intro a b h
    have hp : pivot a = pivot b := by
      obtain hab | hab | hab := lt_trichotomy (pivot a) (pivot b)
      · have hb := (hr b).2 (pivot a) hab
        rw [← h, (hr a).1] at hb
        exact (lt_irrefl _ hb).elim
      · exact hab
      · have ha := (hr a).2 (pivot b) hab
        rw [h, (hr b).1] at ha
        exact (lt_irrefl _ ha).elim
    apply Subtype.ext
    have he : flipPrefix a.1 (pivot a) = flipPrefix b.1 (pivot a) := by
      rw [hp]
      simpa only [reflect, hp] using congrArg Subtype.val h
    exact (flipPrefix_involutive (pivot a)).injective he
  rw [← card_fixedCountWords]
  exact Fintype.card_le_of_injective reflect hinj

end OMA.S_mo_484411

namespace OMA.S_mo_484411

def runningMin (walk : ℕ → ℤ) : ℕ → ℤ
  | 0 => walk 0
  | i + 1 => min (runningMin walk i) (walk (i + 1))

def deletions (walk : ℕ → ℤ) (surplus : ℤ) (i : ℕ) : ℤ :=
  min surplus (-runningMin walk i)

theorem runningMin_le_value (walk : ℕ → ℤ) (i : ℕ) : runningMin walk i ≤ walk i := by
  cases i with
  | zero => rfl
  | succ i => exact min_le_right _ _

theorem runningMin_attained (walk : ℕ → ℤ) (i : ℕ) :
    ∃ j ≤ i, runningMin walk i = walk j := by
  induction i with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ i ih =>
    rcases ih with ⟨j, hj, he⟩
    rw [runningMin]
    by_cases h : runningMin walk i ≤ walk (i + 1)
    · exact ⟨j, by omega, (min_eq_left h).trans he⟩
    · exact ⟨i + 1, le_rfl, min_eq_right (le_of_not_ge h)⟩

theorem deletions_step (walk : ℕ → ℤ) (surplus : ℤ) (i : ℕ)
    (hstep : walk (i + 1) = walk i + 1 ∨ walk (i + 1) = walk i - 1) :
    deletions walk surplus (i + 1) = deletions walk surplus i ∨
      (deletions walk surplus (i + 1) = deletions walk surplus i + 1 ∧
        walk (i + 1) = walk i - 1) := by
  have hmin := runningMin_le_value walk i
  unfold deletions
  rw [runningMin]
  rcases hstep with h | h
  · rw [min_eq_left (show runningMin walk i ≤ walk (i + 1) by omega)]
    exact Or.inl rfl
  · by_cases hkeep : runningMin walk i ≤ walk (i + 1)
    · rw [min_eq_left hkeep]
      exact Or.inl rfl
    · rw [min_eq_right (le_of_not_ge hkeep)]
      by_cases hfull : surplus ≤ -runningMin walk i
      · rw [min_eq_left hfull, min_eq_left (show surplus ≤ -walk (i + 1) by omega)]
        exact Or.inl rfl
      · rw [min_eq_right (le_of_not_ge hfull),
          min_eq_right (show -walk (i + 1) ≤ surplus by omega)]
        exact Or.inr ⟨by omega, h⟩

theorem deletions_zero (walk : ℕ → ℤ) (surplus : ℤ)
    (hstart : walk 0 = 0) (hsurplus : 0 ≤ surplus) : deletions walk surplus 0 = 0 := by
  simp [deletions, runningMin, hstart, hsurplus]

theorem deletions_terminal (walk : ℕ → ℤ) (N : ℕ) (surplus : ℤ)
    (hterminal : walk N = -surplus) : deletions walk surplus N = surplus := by
  have h := runningMin_le_value walk N
  exact min_eq_left (by omega)

theorem deletions_count (walk : ℕ → ℤ) (surplus : ℤ) (i : ℕ)
    (hstart : walk 0 = 0) (hsurplus : 0 ≤ surplus)
    (hstep : ∀ k < i, walk (k + 1) = walk k + 1 ∨ walk (k + 1) = walk k - 1) :
    (((Finset.range i).filter fun k =>
      deletions walk surplus (k + 1) = deletions walk surplus k + 1).card : ℤ) =
      deletions walk surplus i := by
  induction i with
  | zero => simpa using (deletions_zero walk surplus hstart hsurplus).symm
  | succ i ih =>
    have hprev := ih fun k hk => hstep k (by omega)
    classical
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases deletions_step walk surplus i (hstep i (by omega)) with hstay | ⟨hadvance, _⟩
    · rw [if_neg (show ¬ deletions walk surplus (i + 1) = deletions walk surplus i + 1 by omega)]
      exact hprev.trans hstay.symm
    · rw [if_pos hadvance, Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
      omega

theorem clipped_walk_bound (walk : ℕ → ℤ) (N : ℕ) (surplus : ℤ)
    (hterminal : walk N = -surplus) (i : ℕ) :
    |walk i + deletions walk surplus i| ≤
      (walk i - runningMin walk i) + max 0 (walk N - walk i) := by
  have hmin := runningMin_le_value walk i
  have hzero : 0 ≤ max 0 (walk N - walk i) := le_max_left _ _
  have hlast : walk N - walk i ≤ max 0 (walk N - walk i) := le_max_right _ _
  unfold deletions
  by_cases h : surplus ≤ -runningMin walk i
  · rw [min_eq_left h]
    exact abs_le.mpr ⟨by omega, by omega⟩
  · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (by omega)]
    omega

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open scoped BigOperators

private def reverseIndex {N k : ℕ} (hk : k ≤ N) (i : Fin N) : Fin N :=
  if hi : i.val < k then ⟨k - 1 - i.val, by omega⟩ else i

private theorem reverseIndex_involutive {N k : ℕ} (hk : k ≤ N) :
    Function.Involutive (reverseIndex hk) := by
  intro i
  by_cases hi : i.val < k
  · rw [show reverseIndex hk i = ⟨k - 1 - i.val, by omega⟩ by simp [reverseIndex, hi]]
    have h : k - 1 - i.val < k := by omega
    apply Fin.ext
    simp only [reverseIndex, dif_pos h]
    omega
  · simp [reverseIndex, hi]

def reversePrefixPerm {N k : ℕ} (hk : k ≤ N) : Equiv.Perm (Fin N) where
  toFun := reverseIndex hk
  invFun := reverseIndex hk
  left_inv := reverseIndex_involutive hk
  right_inv := reverseIndex_involutive hk

def reversePrefix {N k : ℕ} (w : Fin N → Bool) (hk : k ≤ N) : Fin N → Bool :=
  w ∘ reversePrefixPerm hk

theorem reversePrefix_involutive {N k : ℕ} (hk : k ≤ N) :
    Function.Involutive (reversePrefix (N := N) · hk) := by
  intro w
  funext i
  exact congrArg w (reverseIndex_involutive hk i)

theorem upCount_reversePrefix {N k : ℕ} (w : Fin N → Bool) (hk : k ≤ N) :
    upCount (reversePrefix w hk) = upCount w := by
  change (Finset.univ.filter (fun i => reversePrefix w hk i = true)).card =
    (Finset.univ.filter (fun i => w i = true)).card
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp (reversePrefixPerm hk) (fun i => if w i = true then 1 else 0)

private theorem wordStep_reversePrefix {N k : ℕ} (w : Fin N → Bool) (hk : k ≤ N)
    {i : ℕ} (hi : i < k) : wordStep (reversePrefix w hk) i = wordStep w (k - 1 - i) := by
  have hleft : i < N := hi.trans_le hk
  have hright : k - 1 - i < N := by omega
  have hidx : reversePrefixPerm hk ⟨i, hleft⟩ = ⟨k - 1 - i, hright⟩ := by
    change reverseIndex hk ⟨i, hleft⟩ = _
    simp [reverseIndex, hi]
  simp [wordStep, reversePrefix, hleft, hright, hidx]

theorem wordWalk_reversePrefix {N k l : ℕ} (w : Fin N → Bool) (hk : k ≤ N) (hl : l ≤ k) :
    wordWalk (reversePrefix w hk) l = wordWalk w k - wordWalk w (k - l) := by
  calc
    _ = ∑ i ∈ Finset.range l, wordStep w (k - 1 - i) := by
      unfold wordWalk
      exact Finset.sum_congr rfl fun i hi => wordStep_reversePrefix w hk
        ((Finset.mem_range.mp hi).trans_le hl)
    _ = ∑ i ∈ Finset.range l, wordStep w (k - l + i) := by
      rw [← Finset.sum_range_reflect (fun i => wordStep w (k - l + i)) l]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      congr 1
      omega
    _ = _ := by
      have h := Finset.sum_range_add (wordStep w) (k - l) l
      rw [Nat.sub_add_cancel hl] at h
      unfold wordWalk
      omega

theorem prefix_excursion_reaches {N k j : ℕ} (w : Fin N → Bool) (hk : k ≤ N)
    (h : (j : ℤ) ≤ wordWalk w k - runningMin (wordWalk w) k) :
    ∃ i ≤ N, (j : ℤ) ≤ wordWalk (reversePrefix w hk) i := by
  obtain ⟨p, hp, he⟩ := runningMin_attained (wordWalk w) k
  refine ⟨k - p, by omega, ?_⟩
  rw [wordWalk_reversePrefix w hk (by omega), show k - (k - p) = p by omega, ← he]
  exact h

theorem suffix_excursion_reaches {N k j : ℕ} (w : Fin N → Bool) (hk : k ≤ N)
    (hj : 0 < j) (h : (j : ℤ) ≤ max 0 (wordWalk w N - wordWalk w k)) :
    ∃ i ≤ N, (j : ℤ) ≤ wordWalk (reversePrefix w (le_refl N)) i := by
  refine ⟨N - k, by omega, ?_⟩
  rw [wordWalk_reversePrefix w (le_refl N) (by omega), show N - (N - k) = k by omega]
  omega

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open scoped BigOperators

theorem level_le_upCount {N j : ℕ} (w : Fin N → Bool) (hj : 0 < j)
    (hreach : ∃ i ≤ N, (j : ℤ) ≤ wordWalk w i) : j ≤ upCount w := by
  obtain ⟨p, hp, hlevel, _⟩ := first_visit (wordWalk w) N j
    (by rw [wordWalk_zero]; exact_mod_cast hj) hreach (wordWalk_step w)
  have hafter := wordWalk_end (flipPrefix w p)
  rw [wordWalk_flipPrefix] at hafter
  have hf : reflectedWalk (wordWalk w) p N = wordWalk w N - 2 * wordWalk w p := by
    by_cases h : N ≤ p
    · have he : N = p := le_antisymm h hp
      simp only [reflectedWalk, he]
      omega
    · simp [reflectedWalk, h]
  rw [hf, wordWalk_end, hlevel] at hafter
  omega

private theorem sum_excursion_le {N m : ℕ} (q : FixedCountWords N m → ℕ)
    (p : FixedCountWords N m ↪ FixedCountWords N m)
    (hreach : ∀ w j, 0 < j → j ≤ q w → ∃ i ≤ N, (j : ℤ) ≤ wordWalk (p w).1 i) :
    (∑ w, q w) ≤ ∑ j ∈ Finset.Icc 1 m, N.choose (m - j) := by
  classical
  have hbound (w : FixedCountWords N m) : q w ≤ m := by
    by_cases hzero : q w = 0
    · omega
    · have h := level_le_upCount (p w).1 (by omega : 0 < q w)
        (hreach w (q w) (by omega) le_rfl)
      exact h.trans_eq (p w).2
  calc
    _ = ∑ w, ∑ j ∈ Finset.Icc 1 m, if j ≤ q w then 1 else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.card_filter, show (Finset.Icc 1 m).filter (· ≤ q w) = Finset.Icc 1 (q w) by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have h := hbound w
        omega, Nat.card_Icc]
      omega
    _ = ∑ j ∈ Finset.Icc 1 m, ((Finset.univ : Finset (FixedCountWords N m)).filter
        (fun w => j ≤ q w)).card := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj₀ : 0 < j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      let s := (Finset.univ : Finset (FixedCountWords N m)).filter (fun w => j ≤ q w)
      let e (w : s) : ReachingWords N m j :=
        ⟨(p w.1).1, (p w.1).2, hreach w.1 j hj₀ (Finset.mem_filter.mp w.2).2⟩
      have hInj : Function.Injective e := by
        intro a b he
        apply Subtype.ext
        apply p.injective
        apply Subtype.ext
        exact congrArg (fun w : ReachingWords N m j => w.1) he
      have hc := Fintype.card_le_of_injective e hInj
      rw [Fintype.card_coe] at hc
      exact hc.trans (card_reachingWords_le hj₀ hjm)

private def reverseFixed {N m k : ℕ} (hk : k ≤ N) : FixedCountWords N m ↪ FixedCountWords N m where
  toFun := fun w => ⟨reversePrefix w.1 hk, (upCount_reversePrefix w.1 hk).trans w.2⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    apply (reversePrefix_involutive hk).injective
    exact congrArg Subtype.val h

theorem sum_prefix_excursion_le {N m k : ℕ} (hk : k ≤ N) :
    (∑ w : FixedCountWords N m, (wordWalk w.1 k - runningMin (wordWalk w.1) k).toNat) ≤
      ∑ j ∈ Finset.Icc 1 m, N.choose (m - j) := by
  apply sum_excursion_le _ (reverseFixed hk)
  intro w j hj hle
  apply prefix_excursion_reaches w.1 hk
  omega

theorem sum_suffix_excursion_le {N m k : ℕ} (hk : k ≤ N) :
    (∑ w : FixedCountWords N m, (max 0 (wordWalk w.1 N - wordWalk w.1 k)).toNat) ≤
      ∑ j ∈ Finset.Icc 1 m, N.choose (m - j) := by
  apply sum_excursion_le _ (reverseFixed (le_refl N))
  intro w j hj hle
  apply suffix_excursion_reaches w.1 hk hj
  omega

theorem sum_clipped_cut_le {m n k : ℕ} (hk : k ≤ m + n) :
    (∑ w : FixedCountWords (m + n) m,
      (wordWalk w.1 k + deletions (wordWalk w.1) ((n : ℤ) - m) k).natAbs) ≤
      2 * ∑ j ∈ Finset.Icc 1 m, (m + n).choose (m - j) := by
  calc
    _ ≤ ∑ w : FixedCountWords (m + n) m,
        ((wordWalk w.1 k - runningMin (wordWalk w.1) k).toNat +
          (max 0 (wordWalk w.1 (m + n) - wordWalk w.1 k)).toNat) := by
      refine Finset.sum_le_sum fun w _ => ?_
      have hend : wordWalk w.1 (m + n) = -((n : ℤ) - m) := by
        rw [wordWalk_end, w.2]
        omega
      have hcut := clipped_walk_bound (wordWalk w.1) (m + n) ((n : ℤ) - m) hend k
      have hfirst := runningMin_le_value (wordWalk w.1) k
      have hsecond : (0 : ℤ) ≤ max 0 (wordWalk w.1 (m + n) - wordWalk w.1 k) := le_max_left _ _
      rw [← Int.natCast_natAbs] at hcut
      omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, two_mul]
      exact add_le_add (sum_prefix_excursion_le hk) (sum_suffix_excursion_le hk)

end OMA.S_mo_484411

namespace OMA.S_mo_484411

def positionCount {N : ℕ} (p : Fin N → Prop) [DecidablePred p] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => i.val < k ∧ p i).card

@[simp] theorem positionCount_zero {N : ℕ} (p : Fin N → Prop) [DecidablePred p] :
    positionCount p 0 = 0 := by
  simp [positionCount]

theorem positionCount_end {N : ℕ} (p : Fin N → Prop) [DecidablePred p] :
    positionCount p N = (Finset.univ.filter p).card := by
  simp [positionCount]

theorem positionCount_succ {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    {k : ℕ} (hk : k < N) :
    positionCount p (k + 1) = positionCount p k + if p ⟨k, hk⟩ then 1 else 0 := by
  classical
  let i : Fin N := ⟨k, hk⟩
  let before := Finset.univ.filter fun j : Fin N => j.val < k ∧ p j
  have hi : i ∉ before := by simp [before, i]
  have hf : (Finset.univ.filter fun j : Fin N => j.val < k + 1 ∧ p j) =
      if p i then insert i before else before := by
    ext j
    by_cases hp : p i
    · rw [if_pos hp]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, before]
      by_cases hj : j = i
      · subst j
        simp [i, hp]
      · have hv : j.val ≠ k := fun h => hj (Fin.ext h)
        have hlt : j.val < k + 1 ↔ j.val < k := by omega
        simp [hj, hlt]
    · rw [if_neg hp]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, before]
      by_cases hj : j = i
      · subst j
        simp [hp]
      · have hv : j.val ≠ k := fun h => hj (Fin.ext h)
        have hlt : j.val < k + 1 ↔ j.val < k := by omega
        simp [hlt]
  change (Finset.univ.filter fun j : Fin N => j.val < k + 1 ∧ p j).card =
    before.card + if p i then 1 else 0
  rw [hf]
  split <;> simp [*, Finset.card_insert_of_notMem hi]

def discardsPosition {N : ℕ} (w : Fin N → Bool) (surplus : ℤ) (i : Fin N) : Prop :=
  deletions (wordWalk w) surplus (i.val + 1) = deletions (wordWalk w) surplus i.val + 1

instance {N : ℕ} (w : Fin N → Bool) (surplus : ℤ) : DecidablePred (discardsPosition w surplus) :=
  fun _ => by unfold discardsPosition; infer_instance

def isRetainedDown {N : ℕ} (w : Fin N → Bool) (surplus : ℤ) (i : Fin N) : Prop :=
  w i = false ∧ ¬ discardsPosition w surplus i

instance {N : ℕ} (w : Fin N → Bool) (surplus : ℤ) : DecidablePred (isRetainedDown w surplus) :=
  fun _ => by unfold isRetainedDown; infer_instance

theorem prefix_imbalance_eq_clipped {N : ℕ} (w : Fin N → Bool) {surplus : ℤ}
    (hd : 0 ≤ surplus) {k : ℕ} (hk : k ≤ N) :
    (positionCount (fun i => w i = true) k : ℤ) - positionCount (isRetainedDown w surplus) k =
      wordWalk w k + deletions (wordWalk w) surplus k := by
  induction k with
  | zero => rw [positionCount_zero, positionCount_zero, wordWalk_zero,
        deletions_zero _ _ (wordWalk_zero _) hd]; simp
  | succ k ih =>
    have hlt : k < N := by omega
    have hprev := ih hlt.le
    have hstep : wordWalk w (k + 1) = wordWalk w k + if w ⟨k, hlt⟩ then 1 else -1 := by
      simp [wordWalk, Finset.sum_range_succ, wordStep, hlt]
    rw [positionCount_succ _ hlt, positionCount_succ _ hlt, Nat.cast_add, Nat.cast_add, hstep]
    rcases deletions_step (wordWalk w) surplus k (wordWalk_step w k hlt) with hstay | ⟨hdel, hdown⟩
    · have hn : ¬ discardsPosition w surplus ⟨k, hlt⟩ := by
        change ¬ deletions (wordWalk w) surplus (k + 1) = deletions (wordWalk w) surplus k + 1
        omega
      cases hc : w ⟨k, hlt⟩ <;>
        simp [isRetainedDown, hc, hn, hstay] <;> omega
    · have hy : discardsPosition w surplus ⟨k, hlt⟩ := hdel
      have hc : w ⟨k, hlt⟩ = false := by
        cases hc : w ⟨k, hlt⟩
        · rfl
        · simp [hc] at hstep
          omega
      simp [isRetainedDown, hc, hy, hdel]
      omega

theorem retainedDown_card {m n : ℕ} (h : m ≤ n) (w : FixedCountWords (m + n) m) :
    (Finset.univ.filter (isRetainedDown w.1 ((n : ℤ) - m))).card = m := by
  have hd : (0 : ℤ) ≤ (n : ℤ) - m := by omega
  have hend : wordWalk w.1 (m + n) = -((n : ℤ) - m) := by
    rw [wordWalk_end, w.2]
    omega
  have hbalance := prefix_imbalance_eq_clipped w.1 hd (le_refl (m + n))
  rw [positionCount_end, positionCount_end, deletions_terminal _ _ _ hend, hend] at hbalance
  have hw : (Finset.univ.filter fun i => w.1 i = true).card = m := w.2
  omega

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open scoped BigOperators

private def redPositions {N : ℕ} (w : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => w i = true)

private theorem upCount_comp_perm {N : ℕ} (w : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    upCount (w ∘ σ) = upCount w := by
  change (redPositions (w ∘ σ)).card = (redPositions w).card
  unfold redPositions
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if w i = true then 1 else 0)

def relabelWord {N m : ℕ} (w : FixedCountWords N m) (σ : Equiv.Perm (Fin N)) :
    FixedCountWords N m := ⟨w.1 ∘ σ, (upCount_comp_perm w.1 σ).trans w.2⟩

@[simp] theorem relabelWord_apply {N m : ℕ} (w : FixedCountWords N m)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : (relabelWord w σ).1 i = w.1 (σ i) := rfl

private theorem relabel_surjective {N m : ℕ} (base : FixedCountWords N m) :
    Function.Surjective (relabelWord base) := by
  intro target
  have hc : (redPositions target.1).card = (redPositions base.1).card :=
    target.2.trans base.2.symm
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ hc
  refine ⟨σ, Subtype.ext (funext fun i => ?_)⟩
  have hmem : σ i ∈ redPositions base.1 ↔ i ∈ redPositions target.1 := by
    rw [← hσ]
    simp
  have hbool : base.1 (σ i) = true ↔ target.1 i = true := by
    simpa [redPositions] using hmem
  rw [relabelWord_apply]
  cases hb : base.1 (σ i) <;> cases ht : target.1 i <;> simp_all

private def WordStabilizer {N m : ℕ} (base : FixedCountWords N m) :=
  {σ : Equiv.Perm (Fin N) // ∀ i, base.1 (σ i) = base.1 i}

private noncomputable instance {N m : ℕ} (base : FixedCountWords N m) :
    Fintype (WordStabilizer base) := by
  classical
  unfold WordStabilizer
  exact Fintype.ofFinite _

private noncomputable def permEquivWordStabilizer {N m : ℕ} (base : FixedCountWords N m) :
    Equiv.Perm (Fin N) ≃ FixedCountWords N m × WordStabilizer base := by
  classical
  let σ (w : FixedCountWords N m) := Classical.choose (relabel_surjective base w)
  have hσ (w : FixedCountWords N m) (i : Fin N) : base.1 (σ w i) = w.1 i :=
    congrArg (fun (x : FixedCountWords N m) => x.1 i) (Classical.choose_spec (relabel_surjective base w))
  let split (τ : Equiv.Perm (Fin N)) : FixedCountWords N m × WordStabilizer base :=
    ⟨relabelWord base τ, ⟨(σ (relabelWord base τ)).symm.trans τ, by
      intro i
      change base.1 (τ ((σ (relabelWord base τ)).symm i)) = base.1 i
      simpa only [Equiv.apply_symm_apply, relabelWord_apply] using
        (hσ (relabelWord base τ) ((σ (relabelWord base τ)).symm i)).symm⟩⟩
  let join (p : FixedCountWords N m × WordStabilizer base) := (σ p.1).trans p.2.1
  refine ⟨split, join, ?_, ?_⟩
  · intro τ
    ext i
    simp [split, join]
  · rintro ⟨w, s⟩
    have hw : relabelWord base (join (w, s)) = w := by
      apply Subtype.ext
      funext i
      rw [relabelWord_apply]
      change base.1 (s.1 (σ w i)) = w.1 i
      exact (s.2 _).trans (hσ w i)
    apply Prod.ext hw
    apply Subtype.ext
    change (σ (relabelWord base (join (w, s)))).symm.trans (join (w, s)) = s.1
    rw [hw]
    ext i
    simp [join]

theorem sum_relabelWord_le {N m : ℕ} (base : FixedCountWords N m)
    (f : FixedCountWords N m → ℝ) (bound : ℝ)
    (hf : (∑ w, f w) ≤ (Fintype.card (FixedCountWords N m) : ℝ) * bound) :
    (∑ σ : Equiv.Perm (Fin N), f (relabelWord base σ)) ≤
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * bound := by
  let e := permEquivWordStabilizer base
  have hcard : Fintype.card (Equiv.Perm (Fin N)) =
      Fintype.card (FixedCountWords N m) * Fintype.card (WordStabilizer base) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  calc
    _ = ∑ p : FixedCountWords N m × WordStabilizer base, f p.1 := by
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    _ = (Fintype.card (WordStabilizer base) : ℝ) * (∑ w, f w) := by
      simp [Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (Fintype.card (WordStabilizer base) : ℝ) *
        ((Fintype.card (FixedCountWords N m) : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)
    _ = _ := by rw [hcard, Nat.cast_mul, mul_left_comm, mul_assoc]

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open scoped BigOperators

def frontWord (m n : ℕ) : FixedCountWords (m + n) m :=
  ⟨fun i => decide (i.val < m), by
    change (Finset.univ.filter fun i : Fin (m + n) => decide (i.val < m) = true).card = m
    have he : (Finset.univ.filter fun i : Fin (m + n) => decide (i.val < m) = true) =
        Finset.univ.map (Fin.castAddEmb (n := m) n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

noncomputable def sampleCutIndex {N : ℕ} (z : Fin N → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => z i ≤ t).card

theorem sampleCutIndex_le {N : ℕ} (z : Fin N → ℝ) (t : ℝ) : sampleCutIndex z t ≤ N := by
  unfold sampleCutIndex
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin N))) (p := fun i => z i ≤ t)

def clippedCut {m n : ℕ} (w : FixedCountWords (m + n) m) (k : ℕ) : ℕ :=
  (wordWalk w.1 k + deletions (wordWalk w.1) ((n : ℤ) - m) k).natAbs

private theorem sum_subtype_cut_eq_count {N : ℕ} (z : Fin N → ℝ) (hz : Monotone z)
    (p : Fin N → Prop) [DecidablePred p] (t : ℝ) :
    (∑ i : ↥(Finset.univ.filter p), if z i ≤ t then (1 : ℝ) else 0) =
      (positionCount p (sampleCutIndex z t) : ℝ) := by
  classical
  have hindex (i : Fin N) : i.val < sampleCutIndex z t ↔ z i ≤ t :=
    Tuple.lt_card_le_iff_apply_le_of_monotone hz
  have hf : (Finset.univ.filter fun i => i.val < sampleCutIndex z t ∧ p i) =
      (Finset.univ.filter p).filter (fun i => z i ≤ t) := by
    ext i
    simp [hindex, and_comm]
  rw [Finset.sum_coe_sort (Finset.univ.filter p) (fun i : Fin N => if z i ≤ t then (1 : ℝ) else 0),
    positionCount, hf, Finset.natCast_card_filter]

theorem exists_retained_matching_cut {m n : ℕ} (h : m ≤ n)
    (z : Fin (m + n) → ℝ) (hz : Monotone z) (σ : Equiv.Perm (Fin (m + n))) :
    ∃ keep : Fin m ↪ Fin n, ∀ t : ℝ,
      |(∑ i : Fin m, if z (σ.symm (Fin.castAdd n i)) ≤ t then (1 : ℝ) else 0) -
        (∑ j : Fin m, if z (σ.symm (Fin.natAdd m (keep j))) ≤ t then (1 : ℝ) else 0)| =
        (clippedCut (relabelWord (frontWord m n) σ) (sampleCutIndex z t) : ℝ) := by
  classical
  let w := relabelWord (frontWord m n) σ
  let surplus : ℤ := (n : ℤ) - m
  let reds : Finset (Fin (m + n)) := Finset.univ.filter (fun i => w.1 i = true)
  let kept : Finset (Fin (m + n)) := Finset.univ.filter (isRetainedDown w.1 surplus)
  have hred (i : Fin (m + n)) : i ∈ reds ↔ (σ i).val < m := by
    constructor
    · intro hi
      have hw : w.1 i = true := (Finset.mem_filter.mp hi).2
      change decide ((σ i).val < m) = true at hw
      exact of_decide_eq_true hw
    · intro hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change decide ((σ i).val < m) = true
      exact decide_eq_true hi
  let redEq : Fin m ≃ ↥reds :=
    { toFun := fun i => ⟨σ.symm (Fin.castAdd n i), (hred _).2 (by simp)⟩
      invFun := fun i => ⟨(σ i.1).val, (hred _).1 i.2⟩
      left_inv := fun i => Fin.ext (by simp)
      right_inv := fun i => Subtype.ext (by simp) }
  let keptEq : Fin m ≃ ↥kept := (Finset.equivFinOfCardEq (retainedDown_card h w)).symm
  have hblue (i : Fin m) : m ≤ (σ (keptEq i).1).val := by
    have hnot := ((Finset.mem_filter.mp (keptEq i).2).2 : isRetainedDown w.1 surplus (keptEq i).1).1
    change decide ((σ (keptEq i).1).val < m) = false at hnot
    simpa using hnot
  let keep : Fin m ↪ Fin n :=
    ⟨fun i => ⟨(σ (keptEq i).1).val - m, by have hb := (σ (keptEq i).1).isLt; omega⟩, by
      intro i j hij
      have he : (σ (keptEq i).1).val - m = (σ (keptEq j).1).val - m := congrArg Fin.val hij
      have hi := hblue i
      have hj := hblue j
      exact keptEq.injective (Subtype.ext (σ.injective (Fin.ext (by omega))))⟩
  have hkeep (i : Fin m) : σ.symm (Fin.natAdd m (keep i)) = (keptEq i).1 := by
    apply σ.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change m + ((σ (keptEq i).1).val - m) = _
    exact Nat.add_sub_of_le (hblue i)
  refine ⟨keep, fun t => ?_⟩
  have hr : (∑ i : Fin m, if z (σ.symm (Fin.castAdd n i)) ≤ t then (1 : ℝ) else 0) =
      (positionCount (fun i => w.1 i = true) (sampleCutIndex z t) : ℝ) :=
    (Equiv.sum_comp redEq (fun i => if z i.1 ≤ t then (1 : ℝ) else 0)).trans
      (sum_subtype_cut_eq_count z hz _ t)
  have hb : (∑ i : Fin m, if z (σ.symm (Fin.natAdd m (keep i))) ≤ t then (1 : ℝ) else 0) =
      (positionCount (isRetainedDown w.1 surplus) (sampleCutIndex z t) : ℝ) := by
    simp only [hkeep]
    exact (Equiv.sum_comp keptEq (fun i => if z i.1 ≤ t then (1 : ℝ) else 0)).trans
      (sum_subtype_cut_eq_count z hz _ t)
  rw [hr, hb]
  have hbalance := prefix_imbalance_eq_clipped w.1 (show 0 ≤ surplus by dsimp [surplus]; omega)
    (sampleCutIndex_le z t)
  have hcast := congrArg (fun a : ℤ => (a : ℝ)) hbalance
  push_cast at hcast
  rw [hcast]
  let a := wordWalk w.1 (sampleCutIndex z t) + deletions (wordWalk w.1) surplus (sampleCutIndex z t)
  change _ = (a.natAbs : ℝ)
  rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [a, Int.cast_add]

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set
open scoped BigOperators

theorem integral_threshold_subset {N : ℕ} (s : Finset (Fin N)) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∫ u : Fin N → ℝ in pi univ (fun _ => Icc (0 : ℝ) 1),
      if ∀ i ∈ s, u i ≤ t then (1 : ℝ) else 0) = t ^ s.card := by
  classical
  let upper (i : Fin N) : ℝ := if i ∈ s then t else 1
  let cube := (Icc (0 : Fin N → ℝ) 1)
  let event := pi univ (fun i => if i ∈ s then Iic t else univ)
  have hmeas : MeasurableSet event := by
    apply MeasurableSet.univ_pi
    intro i
    by_cases h : i ∈ s <;> simp [h]
  have hfun : (fun u : Fin N → ℝ => if ∀ i ∈ s, u i ≤ t then (1 : ℝ) else 0) =
      event.indicator (fun _ => (1 : ℝ)) := by
    funext u
    have hmem : u ∈ event ↔ ∀ i ∈ s, u i ≤ t := by
      simp only [event, mem_pi, mem_univ, true_implies]
      refine ⟨fun h i hi => ?_, fun h i => ?_⟩
      · simpa [hi] using h i
      · by_cases hi : i ∈ s
        · simpa [hi] using h i hi
        · simp [hi]
    simp [indicator_apply, hmem]
  have hinter : cube ∩ event = Icc (0 : Fin N → ℝ) upper := by
    ext u
    simp only [cube, event, mem_inter_iff, mem_Icc, Pi.le_def, mem_pi, mem_univ,
      true_implies, Pi.zero_apply, Pi.one_apply]
    refine ⟨fun ⟨⟨hlow, hup⟩, he⟩ => ⟨hlow, fun i => ?_⟩,
      fun ⟨hlow, hup⟩ => ⟨⟨hlow, fun i => ?_⟩, fun i => ?_⟩⟩
    · by_cases hi : i ∈ s
      · simpa [upper, hi] using he i
      · simpa [upper, hi] using hup i
    · by_cases hi : i ∈ s
      · exact (show u i ≤ t by simpa [upper, hi] using hup i).trans ht₁
      · simpa [upper, hi] using hup i
    · by_cases hi : i ∈ s
      · simpa [upper, hi] using hup i
      · simp [hi]
  have hupp : (0 : Fin N → ℝ) ≤ upper := by
    intro i
    dsimp [upper]
    split <;> first | exact ht₀ | exact zero_le_one
  have hcube : pi univ (fun _ : Fin N => Icc (0 : ℝ) 1) = cube :=
    Set.pi_univ_Icc (0 : Fin N → ℝ) 1
  rw [hfun, hcube, setIntegral_indicator hmeas]
  change (∫ _ in cube ∩ event, (1 : ℝ)) = _
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Icc_pi_toReal hupp]
  simp only [Pi.zero_apply, sub_zero, upper]
  rw [← Finset.prod_filter, Finset.filter_univ_mem, Finset.prod_const]

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set
open scoped BigOperators

def unitCube (N : ℕ) : Set (Fin N → ℝ) := pi univ (fun _ => Icc (0 : ℝ) 1)

noncomputable def cubeMeasure (N : ℕ) : Measure (Fin N → ℝ) := volume.restrict (unitCube N)

theorem volume_unitCube (N : ℕ) : volume (unitCube N) = 1 := by
  rw [show unitCube N = Icc (0 : Fin N → ℝ) 1 from Set.pi_univ_Icc _ _, Real.volume_Icc_pi]
  simp

instance (N : ℕ) : IsProbabilityMeasure (cubeMeasure N) :=
  ⟨by rw [cubeMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_unitCube]⟩

noncomputable def threshold (x t : ℝ) : ℝ := if x ≤ t then 1 else 0

theorem norm_threshold_le (x t : ℝ) : ‖threshold x t‖ ≤ 1 := by
  unfold threshold
  split <;> simp

theorem measurable_threshold {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => threshold (f a) (g a)) := by
  exact measurable_const.ite (measurableSet_le hf hg) measurable_const

theorem integral_threshold_mul {N : ℕ} (i j : Fin N) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ u, threshold (u i) t * threshold (u j) t ∂cubeMeasure N) =
      if i = j then t else t ^ 2 := by
  classical
  change (∫ u in unitCube N, threshold (u i) t * threshold (u j) t) = _
  by_cases hij : i = j
  · subst j
    simp only [if_true]
    have h := integral_threshold_subset ({i} : Finset (Fin N)) ht.1 ht.2
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h
    convert h using 1
    congr 1
    funext u
    simp only [threshold]
    split <;> simp
  · simp only [if_neg hij]
    have h := integral_threshold_subset ({i, j} : Finset (Fin N)) ht.1 ht.2
    simp only [Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq,
      Finset.card_insert_of_notMem (show i ∉ ({j} : Finset (Fin N)) by simpa using hij),
      Finset.card_singleton] at h
    convert h using 1
    congr 1
    funext u
    simp only [threshold]
    by_cases hi : u i ≤ t <;> by_cases hj : u j ≤ t <;> simp [hi, hj]

theorem integral_weighted_threshold_sq {ι : Type*} [Fintype ι] {N : ℕ}
    (a : ι ↪ Fin N) (w : ι → ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ u, (∑ i, w i * threshold (u (a i)) t) ^ 2 ∂cubeMeasure N) =
      (∑ i, w i ^ 2) * (t - t ^ 2) + (∑ i, w i) ^ 2 * t ^ 2 := by
  classical
  let term (i j : ι) (u : Fin N → ℝ) :=
    (w i * w j) * (threshold (u (a i)) t * threshold (u (a j)) t)
  have hmeas (i : ι) : Measurable (fun u : Fin N → ℝ => threshold (u (a i)) t) :=
    measurable_threshold (measurable_pi_apply _) measurable_const
  have hint (i j : ι) : Integrable (term i j) (cubeMeasure N) := by
    apply Integrable.const_mul _ (w i * w j)
    exact (integrable_const (1 : ℝ)).mono' ((hmeas i).mul (hmeas j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [norm_mul]
        exact mul_le_one₀ (norm_threshold_le _ _) (norm_nonneg _) (norm_threshold_le _ _))
  calc
    _ = ∫ u, ∑ i, ∑ j, term i j u ∂cubeMeasure N := by
      congr 1
      funext u
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [term]; ring
    _ = ∑ i, ∑ j, ∫ u, term i j u ∂cubeMeasure N := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j
    _ = ∑ i, ∑ j, ((w i * w j) * t ^ 2 + if j = i then w i ^ 2 * (t - t ^ 2) else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change (∫ u, (w i * w j) * (threshold (u (a i)) t * threshold (u (a j)) t)
        ∂cubeMeasure N) = _
      rw [integral_const_mul, integral_threshold_mul _ _ ht]
      by_cases hij : j = i
      · subst j
        simp only [if_true]
        ring
      · simp [hij, Ne.symm hij]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        ← Finset.sum_mul]
      have hprod : (∑ i, ∑ j, w i * w j) = (∑ i, w i) ^ 2 := by
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hprod]
      ring

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set
open scoped BigOperators

noncomputable def balancedCut {m n : ℕ} (h : m ≤ n) (u : Fin (m + n) → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin m, threshold (u (Fin.castAdd n i)) t) -
    ∑ j : Fin m, threshold (u (Fin.natAdd m (Fin.castLE h j))) t

theorem measurable_balancedCut {α : Type*} [MeasurableSpace α] {m n : ℕ} (h : m ≤ n)
    {u : α → Fin (m + n) → ℝ} {t : α → ℝ} (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun z => balancedCut h (u z) (t z)) := by
  refine (Finset.measurable_fun_sum _ fun i _ =>
    measurable_threshold ((measurable_pi_apply (Fin.castAdd n i)).comp hu) ht).sub ?_
  exact Finset.measurable_fun_sum _ fun j _ =>
    measurable_threshold ((measurable_pi_apply (Fin.natAdd m (Fin.castLE h j))).comp hu) ht

theorem norm_balancedCut_le {m n : ℕ} (h : m ≤ n) (u : Fin (m + n) → ℝ) (t : ℝ) :
    ‖balancedCut h u t‖ ≤ 2 * (m : ℝ) := by
  unfold balancedCut
  refine (norm_sub_le _ _).trans ?_
  have hsum (f : Fin m → ℝ) : ‖∑ i, threshold (f i) t‖ ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ i : Fin m, ‖threshold (f i) t‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun _ _ => norm_threshold_le _ _
      _ = _ := by simp
  have hleft := hsum fun i => u (Fin.castAdd n i)
  have hright := hsum fun i => u (Fin.natAdd m (Fin.castLE h i))
  linarith

theorem integral_balancedCut_sq {m n : ℕ} (h : m ≤ n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ u, balancedCut h u t ^ 2 ∂cubeMeasure (m + n)) = 2 * (m : ℝ) * (t - t ^ 2) := by
  let e : Fin m ⊕ Fin m ↪ Fin (m + n) :=
    (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).toEmbedding.trans
      (Fin.castLEEmb (Nat.add_le_add_left h m))
  let w : Fin m ⊕ Fin m → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hl (i : Fin m) : e (Sum.inl i) = Fin.castAdd n i := Fin.ext rfl
  have hr (i : Fin m) : e (Sum.inr i) = Fin.natAdd m (Fin.castLE h i) := Fin.ext rfl
  have hsum (u : Fin (m + n) → ℝ) :
      (∑ i, w i * threshold (u (e i)) t) = balancedCut h u t := by
    rw [Fintype.sum_sum_type]
    simp [w, hl, hr, balancedCut, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hweights : (∑ i, w i) = 0 := by simp [Fintype.sum_sum_type, w]
  have hsquares : (∑ i, w i ^ 2) = 2 * (m : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp [w, two_mul]
  simpa only [hsum, hweights, hsquares, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
    using integral_weighted_threshold_sq e w ht

theorem integral_abs_balancedCut_le {m n : ℕ} (h : m ≤ n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ u, |balancedCut h u t| ∂cubeMeasure (m + n)) ≤ Real.sqrt ((m : ℝ) / 2) := by
  by_cases hm : m = 0
  · subst m
    simp [balancedCut]
  let r := Real.sqrt ((m : ℝ) / 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = (m : ℝ) / 2 := Real.sq_sqrt (by positivity)
  let f (u : Fin (m + n) → ℝ) := balancedCut h u t
  have hfm : Measurable f := measurable_balancedCut h measurable_id measurable_const
  have hfi : Integrable f (cubeMeasure (m + n)) :=
    (integrable_const (2 * (m : ℝ))).mono' hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => norm_balancedCut_le h u t)
  have hfsi : Integrable (fun u => f u ^ 2) (cubeMeasure (m + n)) :=
    (integrable_const ((2 * (m : ℝ)) ^ 2)).mono' (hfm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_balancedCut_le h u t) 2)
  have hvar : (∫ u, f u ^ 2 ∂cubeMeasure (m + n)) ≤ r ^ 2 := by
    rw [hr2, show (∫ u, f u ^ 2 ∂cubeMeasure (m + n)) = _ from integral_balancedCut_sq h ht]
    have hparabola : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left hparabola (show 0 ≤ 2 * (m : ℝ) by positivity)]
  have hpoint (u : Fin (m + n) → ℝ) : 2 * r * |f u| ≤ f u ^ 2 + r ^ 2 := by
    nlinarith [sq_nonneg (|f u| - r), sq_abs (f u)]
  have hmono := integral_mono (hfi.abs.const_mul (2 * r)) (hfsi.add (integrable_const (r ^ 2))) hpoint
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add hfsi (integrable_const _), integral_const, probReal_univ,
    one_smul] at hmono
  apply le_of_mul_le_mul_left _ (show 0 < 2 * r by positivity)
  change 2 * r * (∫ u, |f u| ∂cubeMeasure (m + n)) ≤ 2 * r * r
  calc
    _ ≤ (∫ u, f u ^ 2 ∂cubeMeasure (m + n)) + r ^ 2 := hmono
    _ ≤ 2 * r * r := by nlinarith

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set

theorem integrable_balancedCut_prod {m n : ℕ} (h : m ≤ n) :
    Integrable (fun p : (Fin (m + n) → ℝ) × ℝ => |balancedCut h p.1 p.2|)
      ((cubeMeasure (m + n)).prod (volume.restrict (Icc 0 1))) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let : IsProbabilityMeasure ν :=
    ⟨by simp [ν, Measure.restrict_apply, Real.volume_Icc]⟩
  have hm : Measurable (fun p : (Fin (m + n) → ℝ) × ℝ => |balancedCut h p.1 p.2|) :=
    continuous_abs.measurable.comp (measurable_balancedCut h measurable_fst measurable_snd)
  exact (integrable_const (2 * (m : ℝ))).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs, abs_abs] using norm_balancedCut_le h p.1 p.2)

theorem integral_integral_abs_balancedCut_le {m n : ℕ} (h : m ≤ n) :
    (∫ u, (∫ t in Icc 0 1, |balancedCut h u t|) ∂cubeMeasure (m + n)) ≤
      Real.sqrt ((m : ℝ) / 2) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let : IsProbabilityMeasure ν :=
    ⟨by simp [ν, Measure.restrict_apply, Real.volume_Icc]⟩
  have hi := integrable_balancedCut_prod h
  have hswap := integral_integral_swap (f := fun u t => |balancedCut h u t|) hi
  rw [hswap]
  have hcut : IntegrableOn (fun t => ∫ u, |balancedCut h u t| ∂cubeMeasure (m + n)) (Icc 0 1) :=
    hi.integral_prod_right
  have bound := setIntegral_mono_on hcut
    (integrableOn_const (C := Real.sqrt ((m : ℝ) / 2)) (by simp [Real.volume_Icc]))
    measurableSet_Icc (fun _ ht => integral_abs_balancedCut_le h ht)
  rw [setIntegral_const, measureReal_def, Real.volume_Icc] at bound
  simpa using bound

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set
open scoped BigOperators

private noncomputable def below (a t : ℝ) : ℝ := if a ≤ t then 1 else 0

private theorem below_sub_pos (a b t : ℝ) :
    0 < below a t - below b t ↔ a ≤ t ∧ t < b := by
  by_cases hat : a ≤ t <;> by_cases hbt : b ≤ t
  · simp [below, hat, hbt, not_lt_of_ge hbt]
  · simp [below, hat, hbt, lt_of_not_ge hbt]
  · simp [below, hat, hbt, not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)]
  · simp [below, hat, hbt]

private theorem abs_below_sub (a b : ℝ) (t : ℝ) :
    |below a t - below b t| = (Ico (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) t := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    by_cases hbt : b ≤ t
    · simp [below, hbt, hab.trans hbt, not_lt_of_ge hbt]
    · by_cases hat : a ≤ t <;>
        simp [below, hat, hbt, lt_of_not_ge hbt]
  · rw [min_eq_right hba, max_eq_left hba]
    by_cases hat : a ≤ t
    · simp [below, hat, hba.trans hat, not_lt_of_ge hat]
    · by_cases hbt : b ≤ t <;>
        simp [below, hat, hbt, lt_of_not_ge hat]

private theorem abs_sum_below_sub {m : ℕ} (a b : Fin m → ℝ)
    (ha : Monotone a) (hb : Monotone b) (t : ℝ) :
    |∑ i, (below (a i) t - below (b i) t)| =
      ∑ i, |below (a i) t - below (b i) t| := by
  let d (i : Fin m) := below (a i) t - below (b i) t
  change |∑ i, d i| = ∑ i, |d i|
  by_cases h : ∀ i, 0 ≤ d i
  · rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => h i))]
    exact Finset.sum_congr rfl (fun i _ => (abs_of_nonneg (h i)).symm)
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hsign (i : Fin m) : d i ≤ 0 := by
      by_contra! hi
      have hpos := (below_sub_pos (a i) (b i) t).mp hi
      have hneg := (below_sub_pos (b j) (a j) t).mp (sub_pos.mpr (sub_neg.mp hj))
      rcases le_total i j with hij | hji
      · exact (not_lt_of_ge ((hb hij).trans hneg.1)) hpos.2
      · exact (not_lt_of_ge ((ha hji).trans hpos.1)) hneg.2
    rw [abs_of_nonpos (Finset.sum_nonpos (fun i _ => hsign i)), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => (abs_of_nonpos (hsign i)).symm)

theorem sorted_cost_eq_integral {m : ℕ} (a b : Fin m → ℝ)
    (ha : Monotone a) (hb : Monotone b)
    (haI : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hbI : ∀ i, b i ∈ Icc (0 : ℝ) 1) :
    (∑ i, |a i - b i|) =
      ∫ t in Icc (0 : ℝ) 1, |(∑ i, if a i ≤ t then (1 : ℝ) else 0) -
        (∑ i, if b i ≤ t then (1 : ℝ) else 0)| := by
  let part (i : Fin m) := Ico (min (a i) (b i)) (max (a i) (b i))
  have hpart (i : Fin m) : part i ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨(le_min (haI i).1 (hbI i).1).trans ht.1,
      ht.2.le.trans (max_le (haI i).2 (hbI i).2)⟩
  change _ = ∫ t in Icc (0 : ℝ) 1, |(∑ i, below (a i) t) - (∑ i, below (b i) t)|
  simp only [← Finset.sum_sub_distrib, abs_sum_below_sub a b ha hb, abs_below_sub]
  change _ = ∫ t in Icc (0 : ℝ) 1, ∑ i, (part i).indicator (fun _ => (1 : ℝ)) t
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr (hpart i),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max)]
    rw [abs_sub_comm (a i) (b i)]
    exact (max_sub_min_eq_abs (a i) (b i)).symm
  · intro i _
    exact (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).indicator measurableSet_Ico

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set
open scoped BigOperators

theorem exists_matching_eq_integral_subcount {m n : ℕ}
    (x : Fin m → ℝ) (y : Fin n → ℝ) (keep : Fin m ↪ Fin n)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    ∃ assign : Fin m ↪ Fin n, (∑ i, |x i - y (assign i)|) =
      ∫ t in Icc (0 : ℝ) 1,
        |(∑ i, if x i ≤ t then (1 : ℝ) else 0) -
          (∑ j, if y (keep j) ≤ t then (1 : ℝ) else 0)| := by
  let p := Tuple.sort x
  let q := Tuple.sort (y ∘ keep)
  let assign := p.symm.toEmbedding.trans (q.toEmbedding.trans keep)
  let a := x ∘ p
  let b := (y ∘ keep) ∘ q
  refine ⟨assign, ?_⟩
  calc
    (∑ i, |x i - y (assign i)|) = ∑ i, |a i - b i| := by
      apply Fintype.sum_equiv p.symm
      intro i
      simp [assign, a, b]
    _ = _ := by
      rw [sorted_cost_eq_integral a b (Tuple.monotone_sort x) (Tuple.monotone_sort (y ∘ keep))
        (fun i => hx (p i)) (fun i => hy (keep (q i)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      change |(∑ i, if x (p i) ≤ t then (1 : ℝ) else 0) -
        (∑ j, if y (keep (q j)) ≤ t then (1 : ℝ) else 0)| = _
      rw [Equiv.sum_comp p (fun i => if x i ≤ t then (1 : ℝ) else 0),
        Equiv.sum_comp q (fun i => if y (keep i) ≤ t then (1 : ℝ) else 0)]

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory
open scoped BigOperators

theorem matchingCost_eq_inf' {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    matchingCost x y = Finset.univ.inf' ⟨Fin.castLEEmb hmn, Finset.mem_univ _⟩
      (fun assign : Fin m ↪ Fin n => ∑ i, |x i - y (assign i)|) := by
  let cost (assign : Fin m ↪ Fin n) := ∑ i, |x i - y (assign i)|
  have hbelow : BddBelow (Set.range cost) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨assign, rfl⟩
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  unfold matchingCost
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun assign _ => csInf_le hbelow ⟨assign, rfl⟩
  · have hnonempty : (Set.range cost).Nonempty := ⟨_, Fin.castLEEmb hmn, rfl⟩
    refine le_csInf hnonempty ?_
    rintro _ ⟨assign, rfl⟩
    exact Finset.inf'_le cost (Finset.mem_univ assign)

theorem continuous_sampleCost {m n : ℕ} (hmn : m ≤ n) :
    Continuous (fun u : Fin (m + n) → ℝ =>
      matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))) := by
  simp only [matchingCost_eq_inf' hmn]
  apply Continuous.finset_inf'_apply
  intro assign _
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply (Fin.castAdd n i)).sub (continuous_apply (Fin.natAdd m (assign i)))).abs

theorem integrableOn_sampleCost {m n : ℕ} (hmn : m ≤ n) :
    IntegrableOn (fun u : Fin (m + n) → ℝ =>
      matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j)))
      (Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) := by
  exact (continuous_sampleCost hmn).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set

theorem expectedCost_le_sqrt {m n : ℕ} (h : m ≤ n) :
    expectedCost m n ≤ Real.sqrt ((m : ℝ) / 2) := by
  let x (u : Fin (m + n) → ℝ) (i : Fin m) := u (Fin.castAdd n i)
  let y (u : Fin (m + n) → ℝ) (j : Fin n) := u (Fin.natAdd m j)
  change (∫ u in unitCube (m + n), matchingCost (x u) (y u)) ≤ _
  refine (setIntegral_mono_on (integrableOn_sampleCost h)
    (integrable_balancedCut_prod h).integral_prod_left
    (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)) ?_).trans
    (integral_integral_abs_balancedCut_le h)
  intro u hu
  obtain ⟨e, he⟩ := exists_matching_eq_integral_subcount (x u) (y u) (Fin.castLEEmb h)
    (fun i => Set.mem_pi.mp hu _ (Set.mem_univ (Fin.castAdd n i)))
    (fun j => Set.mem_pi.mp hu _ (Set.mem_univ (Fin.natAdd m j)))
  rw [matchingCost_eq_inf' h]
  exact (Finset.inf'_le _ (Finset.mem_univ e)).trans_eq he

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set

theorem integral_unitCube_relabel {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : (Fin N → ℝ) → ℝ) :
    (∫ u in pi univ (fun _ => Icc (0 : ℝ) 1),
      f (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ u)) =
      ∫ u in pi univ (fun _ => Icc (0 : ℝ) 1), f u := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have hpres := volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ
  have h := hpres.setIntegral_preimage_emb e.measurableEmbedding f
    (pi univ (fun _ => Icc (0 : ℝ) 1))
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_preimage_univ_pi] at h
  exact h

theorem integral_unitCube_le_of_relabel_sum {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (hf : Continuous f) (bound : ℝ)
    (hbound : ∀ u ∈ pi univ (fun _ => Icc (0 : ℝ) 1),
      (∑ σ : Equiv.Perm (Fin N), f (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ u)) ≤
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * bound) :
    (∫ u in pi univ (fun _ => Icc (0 : ℝ) 1), f u) ≤ bound := by
  let cube := pi univ (fun _ : Fin N => Icc (0 : ℝ) 1)
  let e (σ : Equiv.Perm (Fin N)) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have hcompact : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hvol : (volume : Measure (Fin N → ℝ)).real cube = 1 := by
    rw [measureReal_def, show cube = Icc (0 : Fin N → ℝ) 1 from Set.pi_univ_Icc _ _,
      Real.volume_Icc_pi_toReal (by intro i; exact zero_le_one)]
    simp
  have hfint (σ : Equiv.Perm (Fin N)) : IntegrableOn (fun u => f (e σ u)) cube := by
    have he : Continuous (e σ) := by
      apply continuous_pi
      intro j
      obtain ⟨i, rfl⟩ := σ.surjective j
      simpa only [e, MeasurableEquiv.piCongrLeft_apply_apply] using continuous_apply i
    exact (hf.comp he).continuousOn.integrableOn_compact hcompact
  have hmon := setIntegral_mono_on
    (integrable_finsetSum Finset.univ fun σ _ => hfint σ)
    (integrableOn_const (C := (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * bound)
      hcompact.measure_ne_top) hcompact.measurableSet hbound
  rw [integral_finsetSum _ (fun σ _ => hfint σ), setIntegral_const, hvol, one_smul] at hmon
  change (∑ σ : Equiv.Perm (Fin N), ∫ u in pi univ (fun _ => Icc (0 : ℝ) 1), f (e σ u)) ≤ _
    at hmon
  simp only [e, integral_unitCube_relabel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmon
  have hcard : 0 < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin N)))
  exact le_of_mul_le_mul_left hmon hcard

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open scoped BigOperators

private theorem choose_weighted_step (N k : ℕ) (hk : k ≤ N) :
    ((N : ℝ) - 2 * k) * (N.choose k : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) -
        (k : ℝ) * (N.choose k : ℝ) := by
  have hcast := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq N k)
  push_cast [Nat.cast_sub hk] at hcast ⊢
  linear_combination -hcast

private theorem choose_reverse_sum (N m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (N.choose (m - j) : ℝ)) =
      ∑ k ∈ Finset.range m, (N.choose k : ℝ) := by
  refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro j hj i hi h
    simp only [Finset.mem_Icc] at hj hi
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨m - k, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · simp

theorem bridgeBound_le_stronger {m n : ℕ} (hmn : m ≤ n) :
    bridgeBound m n ≤ 2 * (m : ℝ) / ((n - m + 2 : ℕ) : ℝ) := by
  let N := m + n
  let D := n - m + 2
  have hD : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D by omega)
  have hmN : m ≤ N := by omega
  have hC : 0 < (N.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmN
  have hsum : (D : ℝ) * (∑ k ∈ Finset.range m, (N.choose k : ℝ)) ≤
      (m : ℝ) * (N.choose m : ℝ) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ Finset.range m,
          (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) -
            (k : ℝ) * (N.choose k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← choose_weighted_step N k (le_trans (Finset.mem_range.mp hk).le hmN)]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [show (D : ℝ) = (n : ℝ) - m + 2 by
          simp [D, Nat.cast_sub hmn]]
        have hkm : ((k : ℝ) + 1) ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        simp only [N, Nat.cast_add]
        linarith
      _ = _ := by
        rw [Finset.sum_range_sub (fun k : ℕ => (k : ℝ) * (N.choose k : ℝ))]
        simp
  change 2 * (∑ j ∈ Finset.Icc 1 m,
      (N.choose (m - j) : ℝ) / (N.choose m : ℝ)) ≤ 2 * (m : ℝ) / (D : ℝ)
  rw [← Finset.sum_div, choose_reverse_sum]
  apply (le_div_iff₀ hD).2
  calc
    _ = (2 * ((D : ℝ) * ∑ k ∈ Finset.range m, (N.choose k : ℝ))) /
        (N.choose m : ℝ) := by ring
    _ ≤ _ := (div_le_iff₀ hC).2 (by linarith only [hsum])

theorem bridgeBound_le {m n : ℕ} (hmn : m ≤ n) :
    bridgeBound m n ≤ 2 * (m : ℝ) / ((n - m : ℕ) + 1 : ℝ) := by
  refine (bridgeBound_le_stronger hmn).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  linarith

end OMA.S_mo_484411

namespace OMA.S_mo_484411

open MeasureTheory Set
open scoped BigOperators

private theorem sum_relabel_clipped_le {m n k : ℕ} (hk : k ≤ m + n) :
    (∑ σ : Equiv.Perm (Fin (m + n)),
      (clippedCut (relabelWord (frontWord m n) σ) k : ℝ)) ≤
      (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) * bridgeBound m n := by
  refine sum_relabelWord_le (frontWord m n) (fun w => (clippedCut w k : ℝ)) (bridgeBound m n) ?_
  rw [card_fixedCountWords]
  have hd : ((m + n).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right m n)).ne'
  have hnorm : ((m + n).choose m : ℝ) * bridgeBound m n =
      2 * ∑ j ∈ Finset.Icc 1 m, ((m + n).choose (m - j) : ℝ) := by
    unfold bridgeBound
    rw [← Finset.sum_div]
    field_simp [hd] <;> ring
  rw [hnorm]
  have hnat : (∑ w : FixedCountWords (m + n) m, clippedCut w k) ≤
      2 * ∑ j ∈ Finset.Icc 1 m, (m + n).choose (m - j) := sum_clipped_cut_le hk
  exact_mod_cast hnat

private theorem integrableOn_threshold (x : ℝ) : IntegrableOn (threshold x) (Icc 0 1) :=
  (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc])).mono'
    (measurable_threshold measurable_const measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_threshold_le _ _)

private theorem sorted_sample_matching_sum_le {m n : ℕ} (hmn : m ≤ n)
    (z : Fin (m + n) → ℝ) (hz : Monotone z) (hunit : ∀ i, z i ∈ Icc 0 1) :
    (∑ σ : Equiv.Perm (Fin (m + n)),
      matchingCost (fun i : Fin m => z (σ.symm (Fin.castAdd n i)))
        (fun j : Fin n => z (σ.symm (Fin.natAdd m j)))) ≤
      (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) * bridgeBound m n := by
  let x (σ : Equiv.Perm (Fin (m + n))) (i : Fin m) := z (σ.symm (Fin.castAdd n i))
  let y (σ : Equiv.Perm (Fin (m + n))) (j : Fin n) := z (σ.symm (Fin.natAdd m j))
  let keep (σ : Equiv.Perm (Fin (m + n))) :=
    Classical.choose (exists_retained_matching_cut hmn z hz σ)
  let gap (σ : Equiv.Perm (Fin (m + n))) (t : ℝ) :=
    |(∑ i, threshold (x σ i) t) - (∑ j, threshold (y σ (keep σ j)) t)|
  have hgap (σ : Equiv.Perm (Fin (m + n))) (t : ℝ) : gap σ t =
      (clippedCut (relabelWord (frontWord m n) σ) (sampleCutIndex z t) : ℝ) :=
    Classical.choose_spec (exists_retained_matching_cut hmn z hz σ) t
  have hi (σ : Equiv.Perm (Fin (m + n))) : IntegrableOn (gap σ) (Icc 0 1) := by
    exact ((integrable_finsetSum _ (fun i _ => integrableOn_threshold (x σ i))).sub
      (integrable_finsetSum _ (fun j _ => integrableOn_threshold (y σ (keep σ j))))).abs
  have hc (σ : Equiv.Perm (Fin (m + n))) :
      matchingCost (x σ) (y σ) ≤ ∫ t in Icc 0 1, gap σ t := by
    obtain ⟨e, he⟩ := exists_matching_eq_integral_subcount (x σ) (y σ) (keep σ)
      (fun i => hunit _) (fun j => hunit _)
    rw [matchingCost_eq_inf' hmn]
    exact (Finset.inf'_le _ (Finset.mem_univ e)).trans_eq he
  let cap := (Fintype.card (Equiv.Perm (Fin (m + n))) : ℝ) * bridgeBound m n
  have hpoint (t : ℝ) : (∑ σ, gap σ t) ≤ cap := by
    simp only [hgap]
    exact sum_relabel_clipped_le (sampleCutIndex_le z t)
  change (∑ σ, matchingCost (x σ) (y σ)) ≤ cap
  calc
    _ ≤ ∑ σ, ∫ t in Icc 0 1, gap σ t := Finset.sum_le_sum fun σ _ => hc σ
    _ = ∫ t in Icc 0 1, ∑ σ, gap σ t := (integral_finsetSum _ (fun σ _ => hi σ)).symm
    _ ≤ ∫ _t in Icc (0 : ℝ) 1, cap :=
      setIntegral_mono_on (integrable_finsetSum _ (fun σ _ => hi σ))
        (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc (fun t _ => hpoint t)
    _ = _ := by rw [setIntegral_const, measureReal_def, Real.volume_Icc]; simp

theorem expectedCost_le_bridgeBound {m n : ℕ} (hmn : m ≤ n) :
    expectedCost m n ≤ bridgeBound m n := by
  let f (u : Fin (m + n) → ℝ) := matchingCost (fun i : Fin m => u (Fin.castAdd n i))
    (fun j : Fin n => u (Fin.natAdd m j))
  change (∫ u in unitCube (m + n), f u) ≤ _
  apply integral_unitCube_le_of_relabel_sum f (continuous_sampleCost hmn)
  intro u hu
  let p := Tuple.sort u
  let z := u ∘ p
  let e : Equiv.Perm (Fin (m + n)) ≃ Equiv.Perm (Fin (m + n)) :=
    { toFun := p.trans
      invFun := p.symm.trans
      left_inv := fun τ => by ext i; simp
      right_inv := fun τ => by ext i; simp }
  have hrelabel (τ : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)) :
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) τ u) i = z ((e τ).symm i) := by
    calc
      _ = u (τ.symm i) := by
        simpa only [Equiv.apply_symm_apply] using
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) τ u (τ.symm i)
      _ = _ := by simp [e, z]
  have hsum : (∑ σ : Equiv.Perm (Fin (m + n)),
      f (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ u)) =
      ∑ σ : Equiv.Perm (Fin (m + n)), f (z ∘ σ.symm) := by
    refine Fintype.sum_equiv e _ _ fun τ => ?_
    simp only [f, Function.comp_apply, hrelabel]
  rw [hsum]
  exact sorted_sample_matching_sum_le hmn z (Tuple.monotone_sort u)
    (fun i => Set.mem_pi.mp hu (p i) (Set.mem_univ _))

end OMA.S_mo_484411


open OMA.S_mo_484411 in
theorem OMA.solution : type_of% @OMA.S_mo_484411.main := by
  intro m n h
  exact ⟨IntervalMatching.expectedCost_lower m n h,
    le_min (expectedCost_le_sqrt h) (expectedCost_le_bridgeBound h), bridgeBound_le h⟩
