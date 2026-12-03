import OMAStatements.S_mo_121786
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter Function
open scoped ENNReal Topology BigOperators Pointwise symmDiff

noncomputable section

namespace OMA.S_mo_121786

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A functional is determined by its values on indicators of measurable sets. -/
private theorem lp_ext (hp : p ≠ ∞) {F G : Lp ℝ p μ →L[ℝ] ℝ}
    (h : ∀ (A : Set α) (hA : MeasurableSet A) (hfin : μ A ≠ ∞),
      F (indicatorConstLp p hA hfin 1) = G (indicatorConstLp p hA hfin 1)) :
    F = G := by
  apply ContinuousLinearMap.ext
  intro x
  refine Lp.induction hp (fun u => F u = G u) ?_ ?_
    (isClosed_eq F.continuous G.continuous) x
  · intro c A hA hfin
    rw [Lp.simpleFunc.coe_indicatorConst]
    have heq : indicatorConstLp p hA hfin.ne c =
        c • indicatorConstLp p hA hfin.ne (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hfin.ne)
          (c := c),
        Lp.coeFn_smul c (indicatorConstLp p hA hfin.ne (1 : ℝ)),
        indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hfin.ne) (c := (1 : ℝ))]
        with x hx hy hz
      change (c • indicatorConstLp p hA hfin.ne (1 : ℝ)) x =
        c * indicatorConstLp p hA hfin.ne (1 : ℝ) x at hy
      rw [hx, hy, hz]
      by_cases hxA : x ∈ A <;> simp [hxA]
    rw [heq, map_smul, map_smul, h]
  · intro f g hf hg _ hf' hg'
    rw [map_add, map_add, hf', hg']

variable [IsFiniteMeasure μ]

private def functionalMeasure (hp : p ≠ ∞) (F : Lp ℝ p μ →L[ℝ] ℝ) :
    SignedMeasure α := by
  classical
  let v : Set α → ℝ := fun A => if h : MeasurableSet A then
    F (indicatorConstLp p h (measure_ne_top μ A) 1) else 0
  refine ⟨v, by simp [v], fun _ h => dif_neg h, ?_⟩
  intro A hA hd
  let U : Finset ℕ → Set α := fun t => ⋃ i ∈ t, A i
  have hU (t : Finset ℕ) : MeasurableSet (U t) :=
    t.measurableSet_biUnion (fun i _ => hA i)
  have hfull : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  have hsum (t : Finset ℕ) :
      ∑ i ∈ t, indicatorConstLp p (hA i) (measure_ne_top μ (A i)) (1 : ℝ) =
        indicatorConstLp p (hU t) (measure_ne_top μ (U t)) 1 := by
    induction t using Finset.induction_on with
    | empty => simp [U]
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj, ih]
      have hset : U (insert j t) = A j ∪ U t := by
        ext x
        simp only [U, mem_iUnion₂, Finset.mem_insert, mem_union]
        constructor
        · rintro ⟨i, rfl | hi, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨i, hi, hx⟩
        · rintro (hx | ⟨i, hi, hx⟩)
          · exact ⟨j, Or.inl rfl, hx⟩
          · exact ⟨i, Or.inr hi, hx⟩
      have hdis : Disjoint (A j) (U t) :=
        Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_iUnion_right.mpr fun hi =>
          hd (fun he => hj (he ▸ hi))
      have heq := indicatorConstLp_disjoint_union (p := p) (hA j) (hU t)
        (measure_ne_top μ (A j)) (measure_ne_top μ (U t)) hdis (1 : ℝ)
      rw [← heq]
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := p) (hs := (hA j).union (hU t))
          (hμs := measure_ne_top μ (A j ∪ U t)) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := p) (hs := hU (insert j t))
          (hμs := measure_ne_top μ (U (insert j t))) (c := (1 : ℝ))]
        with x hx hy
      rw [hx, hy, hset]
  have hlim : Tendsto (fun t => μ (U t ∆ (⋃ i, A i))) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ)]
    apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop μ
      (fun t => (hU t).symmDiff hfull)
    intro x
    by_cases hx : x ∈ ⋃ i, A i
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      filter_upwards [eventually_ge_atTop ({j} : Finset ℕ)] with t ht
      have hxt : x ∈ U t := mem_iUnion₂.mpr ⟨j, ht (by simp), hj⟩
      simp [Set.mem_symmDiff, hx, hxt]
    · have hn (t : Finset ℕ) : x ∉ U t := fun h => by
        obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
        exact hx (mem_iUnion.mpr ⟨i, hi⟩)
      exact Eventually.of_forall fun t => by simp [Set.mem_symmDiff, hx, hn t]
  have hconv := tendsto_indicatorConstLp_set (p := p) (c := (1 : ℝ)) (hs := hfull)
    (hμs := measure_ne_top μ (⋃ i, A i)) (ht := hU)
    (hμt := fun t => measure_ne_top μ (U t)) hp hlim
  have hF := F.continuous.continuousAt.tendsto.comp hconv
  change Tendsto (fun t : Finset ℕ => ∑ i ∈ t, v (A i)) atTop (𝓝 (v (⋃ i, A i)))
  simp only [v, hA, dif_pos, hfull]
  simpa only [Function.comp_def, ← hsum, map_sum] using hF

private theorem functionalMeasure_apply (hp : p ≠ ∞) (F : Lp ℝ p μ →L[ℝ] ℝ)
    {A : Set α} (hA : MeasurableSet A) :
    functionalMeasure hp F A = F (indicatorConstLp p hA (measure_ne_top μ A) 1) := by
  classical
  simp [functionalMeasure, VectorMeasure.coe_mk, hA]

private theorem densityOnIndicators (hp : p ≠ ∞) (F : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : α → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ (A : Set α) (hA : MeasurableSet A),
        F (indicatorConstLp p hA (measure_ne_top μ A) 1) = ∫ x in A, g x ∂μ := by
  let ν := functionalMeasure hp F
  have hac : ν ≪ᵥ μ.toENNRealVectorMeasure := by
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro A hA hzero
    rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hzero
    change functionalMeasure hp F A = 0
    rw [functionalMeasure_apply hp F hA]
    suffices hi : indicatorConstLp p hA (measure_ne_top μ A) (1 : ℝ) = 0 by
      rw [hi, map_zero]
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hA)
        (hμs := measure_ne_top μ A) (c := (1 : ℝ)),
      Lp.coeFn_zero ℝ p μ,
      (show ∀ᵐ x ∂μ, x ∉ A from ae_iff.mpr (by simpa using hzero))] with x hx hy hz
    rw [hx, hy]
    simp [hz]
  refine ⟨ν.rnDeriv μ, ν.measurable_rnDeriv μ, ν.integrable_rnDeriv μ, ?_⟩
  intro A hA
  rw [← functionalMeasure_apply hp F hA]
  change ν A = _
  rw [← withDensityᵥ_apply (ν.integrable_rnDeriv μ) hA,
    ν.withDensityᵥ_rnDeriv_eq μ hac]


private def restrictIndicator (A : Set α) (hA : MeasurableSet A) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ p p
    (indicatorConstLp ∞ hA (measure_ne_top μ A) 1)

private theorem restrictIndicator_ae (A : Set α) (hA : MeasurableSet A)
    (u : Lp ℝ p μ) :
    restrictIndicator A hA u =ᵐ[μ] A.indicator u := by
  filter_upwards [
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p)
      (indicatorConstLp ∞ hA (measure_ne_top μ A) 1) u,
    indicatorConstLp_coeFn (p := ∞) (hs := hA)
      (hμs := measure_ne_top μ A) (c := (1 : ℝ))] with x hx hy
  change restrictIndicator A hA u x =
    indicatorConstLp ∞ hA (measure_ne_top μ A) (1 : ℝ) x * u x at hx
  rw [hx, hy]
  by_cases h : x ∈ A <;> simp [h]

private def pairing [Fact (1 ≤ q)] [ENNReal.HolderConjugate q p] :
    Lp ℝ q μ →L[ℝ] Lp ℝ p μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p

omit [IsFiniteMeasure μ] in
private theorem pairing_apply [Fact (1 ≤ q)] [ENNReal.HolderConjugate q p]
    (g : Lp ℝ q μ) (u : Lp ℝ p μ) :
    pairing g u = ∫ x, g x * u x ∂μ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral g u

private theorem localizedPairing (hp : p ≠ ∞)
    [Fact (1 ≤ q)] [ENNReal.HolderConjugate q p]
    (F : Lp ℝ p μ →L[ℝ] ℝ) {g : α → ℝ}
    (hG : ∀ (A : Set α) (hA : MeasurableSet A),
      F (indicatorConstLp p hA (measure_ne_top μ A) 1) = ∫ x in A, g x ∂μ)
    (A : Set α) (hA : MeasurableSet A) (hmem : MemLp (A.indicator g) q μ) :
    F.comp (restrictIndicator A hA) = pairing (hmem.toLp _) := by
  apply lp_ext hp
  intro B hB hBfin
  let u := indicatorConstLp p hB hBfin (1 : ℝ)
  have hu := indicatorConstLp_coeFn (p := p) (hs := hB) (hμs := hBfin) (c := (1 : ℝ))
  have hAB : MeasurableSet (A ∩ B) := hA.inter hB
  have hr : restrictIndicator A hA u =
      indicatorConstLp p hAB (measure_ne_top μ (A ∩ B)) 1 := by
    apply Lp.ext
    filter_upwards [restrictIndicator_ae A hA u, hu,
      indicatorConstLp_coeFn (p := p) (hs := hAB)
        (hμs := measure_ne_top μ (A ∩ B)) (c := (1 : ℝ))] with x hx hy hz
    rw [hx, hz]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp_all [u, Set.mem_inter_iff]
  change F (restrictIndicator A hA u) = pairing (hmem.toLp _) u
  rw [hr, hG, pairing_apply, ← integral_indicator hAB]
  apply integral_congr_ae
  filter_upwards [hmem.coeFn_toLp, hu] with x hx hy
  change (hmem.toLp _) x = A.indicator g x at hx
  change u x = B.indicator (fun _ => (1 : ℝ)) x at hy
  rw [hx, hy]
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

private def signedPower (a x : ℝ) : ℝ :=
  if 0 ≤ x then |x| ^ a else -(|x| ^ a)

private theorem abs_signedPower (a x : ℝ) : |signedPower a x| = |x| ^ a := by
  unfold signedPower
  split <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) a)]

private theorem mul_signedPower (a x : ℝ) (ha : 0 < a) :
    x * signedPower a x = |x| ^ (a + 1) := by
  by_cases hx : x = 0
  · subst x
    simp [Real.zero_rpow (by positivity : a + 1 ≠ 0)]
  rw [Real.rpow_add_one (abs_ne_zero.mpr hx)]
  by_cases h : 0 ≤ x
  · simp [signedPower, h, abs_of_nonneg h, mul_comm]
  · simp [signedPower, h, abs_of_neg (lt_of_not_ge h), mul_comm]

private theorem powerIntegral_le (hp : p ≠ ∞) (hq : q ≠ ∞)
    [Fact (1 ≤ q)] [ENNReal.HolderConjugate q p]
    (hconj : p.toReal.HolderConjugate q.toReal)
    (F : Lp ℝ p μ →L[ℝ] ℝ) {g : α → ℝ}
    (hG : ∀ (A : Set α) (hA : MeasurableSet A),
      F (indicatorConstLp p hA (measure_ne_top μ A) 1) = ∫ x in A, g x ∂μ)
    (A : Set α) (hA : MeasurableSet A) (hgm : Measurable (A.indicator g))
    (B : ℝ) (hbound : ∀ x, |A.indicator g x| ≤ B) :
    ∫⁻ x, ‖A.indicator g x‖ₑ ^ q.toReal ∂μ ≤ ENNReal.ofReal (‖F‖ ^ q.toReal) := by
  let k := A.indicator g
  let v := fun x => signedPower (q.toReal - 1) (k x)
  have hqpos : 0 < q.toReal := hconj.symm.pos
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have ha : 0 < q.toReal - 1 := hconj.symm.sub_one_pos
  have hm : MemLp k q μ := MemLp.of_bound hgm.aestronglyMeasurable B
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, k] using hbound x)
  have habs : Measurable (fun x => |k x|) := by
    simpa only [Real.norm_eq_abs] using hgm.norm
  have hvm : Measurable v := by
    apply Measurable.ite (measurableSet_le measurable_const hgm)
    · exact habs.pow_const _
    · exact (habs.pow_const _).neg
  have hv : MemLp v p μ := MemLp.of_bound hvm.aestronglyMeasurable (B ^ (q.toReal - 1))
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_signedPower]
      exact Real.rpow_le_rpow (abs_nonneg _) (hbound x) ha.le)
  let u := hv.toLp v
  have hru : restrictIndicator A hA u = u := by
    apply Lp.ext
    filter_upwards [restrictIndicator_ae A hA u, hv.coeFn_toLp] with x hx hy
    rw [hx]
    by_cases hxA : x ∈ A
    · simp [hxA]
    · simp only [indicator_of_notMem hxA, show u x = v x from hy]
      simp [v, k, hxA, signedPower, Real.zero_rpow ha.ne']
  have hval : F u = ∫ x, |k x| ^ q.toReal ∂μ := by
    have heq := congrArg (fun L : Lp ℝ p μ →L[ℝ] ℝ => L u)
      (localizedPairing hp F hG A hA hm)
    change F (restrictIndicator A hA u) = pairing (hm.toLp k) u at heq
    rw [hru, pairing_apply] at heq
    rw [heq]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [show (hm.toLp k) x = k x from hx, show u x = v x from hy]
    simpa [v] using mul_signedPower (q.toReal - 1) (k x) ha
  let I := ∫ x, |k x| ^ q.toReal ∂μ
  have hI : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hnorm : ‖u‖ = I ^ p.toReal⁻¹ := by
    change ‖hv.toLp v‖ = _
    rw [Lp.norm_toLp, hv.eLpNorm_eq_integral_rpow_norm hp0 hp]
    have heq : (∫ x, ‖v x‖ ^ p.toReal ∂μ) = I := by
      congr 1
      funext x
      rw [Real.norm_eq_abs, abs_signedPower, ← Real.rpow_mul (abs_nonneg _),
        hconj.symm.sub_one_mul_conj]
    rw [heq, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
  have hineq : I ≤ ‖F‖ * I ^ p.toReal⁻¹ := by
    have hle := F.le_opNorm u
    change F u = I at hval
    rwa [hval, Real.norm_eq_abs, abs_of_nonneg hI, hnorm] at hle
  have hIle : I ≤ ‖F‖ ^ q.toReal := by
    by_cases hz : I = 0
    · simp [hz, Real.rpow_nonneg (norm_nonneg F)]
    have hpos : 0 < I := lt_of_le_of_ne hI (Ne.symm hz)
    have hpI : 0 < I ^ p.toReal⁻¹ := Real.rpow_pos_of_pos hpos _
    have hfactor : I ^ p.toReal⁻¹ * I ^ q.toReal⁻¹ = I := by
      rw [← Real.rpow_add hpos, hconj.inv_add_inv_eq_one, Real.rpow_one]
    have hroot : I ^ q.toReal⁻¹ ≤ ‖F‖ :=
      le_of_mul_le_mul_left (by rw [hfactor, mul_comm _ ‖F‖]; exact hineq) hpI
    calc
      I = (I ^ q.toReal⁻¹) ^ q.toReal := by
        rw [← Real.rpow_mul hI, inv_mul_cancel₀ hqpos.ne', Real.rpow_one]
      _ ≤ ‖F‖ ^ q.toReal :=
        Real.rpow_le_rpow (Real.rpow_nonneg hI _) hroot hqpos.le
  have hmeas : AEStronglyMeasurable (fun x => |k x| ^ q.toReal) μ :=
    (habs.pow_const _).aestronglyMeasurable
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0 hq hm.2
  have hlin : (∫⁻ x, ‖k x‖ₑ ^ q.toReal ∂μ) = ENNReal.ofReal I := by
    unfold I
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg (k x)) q.toReal) hmeas]
    have heq : (fun x => ENNReal.ofReal (|k x| ^ q.toReal)) =
        fun x => ‖k x‖ₑ ^ q.toReal := by
      funext x
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqpos.le, ← Real.norm_eq_abs,
        ofReal_norm]
    rw [heq, ENNReal.ofReal_toReal hfin.ne]
  rw [hlin]
  exact ENNReal.ofReal_le_ofReal hIle

private theorem lp_duality (hp : 1 < p) (hpfin : p ≠ ∞)
    (F : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ p.conjExponent μ, ∀ u, F u = ∫ x, g x * u x ∂μ := by
  let q := p.conjExponent
  have : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp.le
  have : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm (p := p) (q := q)
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hqfin : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hc : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hpfin hqfin
  obtain ⟨g, hg, _, hG⟩ := densityOnIndicators hpfin F
  let A : ℕ → Set α := fun n => {x | |g x| ≤ (n : ℝ)}
  have habs : Measurable (fun x => |g x|) := by
    simpa only [Real.norm_eq_abs] using hg.norm
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le habs measurable_const
  let z : ℕ → α → ℝ≥0∞ := fun n x => ‖(A n).indicator g x‖ₑ ^ q.toReal
  have hz (n : ℕ) : Measurable (z n) :=
    ((hg.indicator (hA n)).enorm).pow_const _
  have hmono : Monotone z := by
    intro m n hmn x
    by_cases hm : x ∈ A m
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hn : x ∈ A n := le_trans (show |g x| ≤ (m : ℝ) from hm) hmn'
      simp [z, hm, hn]
    · simp [z, hm, ENNReal.zero_rpow_of_pos hc.symm.pos]
  have hsup : (fun x => ‖g x‖ₑ ^ q.toReal) = fun x => ⨆ n, z n x := by
    funext x
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge |g x|
      exact le_iSup_of_le n (by simp [z, show x ∈ A n from hn])
    · apply iSup_le
      intro n
      by_cases hn : x ∈ A n <;>
        simp [z, hn, ENNReal.zero_rpow_of_pos hc.symm.pos]
  have hmem : MemLp g q μ := by
    refine ⟨hg.aestronglyMeasurable,
      (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqfin).2 ?_⟩
    rw [hsup, lintegral_iSup hz hmono]
    refine lt_of_le_of_lt (b := ENNReal.ofReal (‖F‖ ^ q.toReal))
      (iSup_le fun n => ?_) ENNReal.ofReal_lt_top
    apply powerIntegral_le hpfin hqfin hc F hG _ (hA n) (hg.indicator (hA n))
      (n : ℝ)
    intro x
    by_cases hx : x ∈ A n
    · simpa [hx] using (show |g x| ≤ (n : ℝ) from hx)
    · simp [hx]
  refine ⟨hmem.toLp _, fun u => ?_⟩
  have heq : F = pairing (hmem.toLp _) := by
    apply lp_ext hpfin
    intro B hB hBfin
    rw [hG B hB, pairing_apply, ← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp, indicatorConstLp_coeFn (p := p)
      (hs := hB) (hμs := hBfin) (c := (1 : ℝ))] with x hx hy
    rw [hx, hy]
    by_cases h : x ∈ B <;> simp [h]
  rw [heq, pairing_apply]

private theorem representSubmodule {N : ℕ} {Ω : Set (Space N)}
    (hΩ : Bornology.IsBounded Ω) (hp : 1 < p) (hpfin : p ≠ ∞)
    (S : Submodule ℝ (Ambient Ω p)) (F : S →L[ℝ] ℝ) :
    Representable Subtype.val F := by
  have : IsFiniteMeasure (domainMeasure Ω) :=
    isFiniteMeasure_restrict.2 (hΩ.measure_lt_top (μ := volume)).ne
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq S F
  let in₀ := ContinuousLinearMap.inl ℝ (Lp ℝ p (domainMeasure Ω)) (Lp ℝ p (pairMeasure Ω))
  let in₁ := ContinuousLinearMap.inr ℝ (Lp ℝ p (domainMeasure Ω)) (Lp ℝ p (pairMeasure Ω))
  obtain ⟨g₀, hg₀⟩ := lp_duality hp hpfin (G.comp in₀)
  obtain ⟨g₁, hg₁⟩ := lp_duality hp hpfin (G.comp in₁)
  refine ⟨g₀, g₁, fun u => ?_⟩
  rw [← hg₀, ← hg₁]
  change F u = G (in₀ u.val.1) + G (in₁ u.val.2)
  rw [← map_add, ← hG u]
  congr 1
  simp [in₀, in₁]

end OMA.S_mo_121786

open OMA.S_mo_121786

theorem OMA.solution : type_of% @OMA.S_mo_121786.main := by
  intro N _ Ω _ hΩ _ s _ _ p hp hpfin
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  constructor
  · exact representSubmodule hΩ hp hpfin.ne (sobolev Ω s p)
  · intro F
    let S := sobolev Ω s p
    let S₀ := sobolevZero Ω s p
    obtain ⟨G, hG, _⟩ := exists_extension_norm_eq S₀ F
    obtain ⟨g₀, g₁, h⟩ := representSubmodule hΩ hp hpfin.ne S G
    exact ⟨g₀, g₁, fun u => (hG u).symm.trans (h u.val)⟩

end
