import OMAStatements.S_mo_180459

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace OMA.S_mo_180459

instance expCoin (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  unfold coin
  infer_instance

instance expColumn (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (columnLaw n p) := by
  unfold columnLaw
  infer_instance

lemma expMass (p : unitInterval) (b : Bool) :
    coin p {b} = ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ)) := by
  classical
  rw [coin, bernoulliMeasure_apply p (measurableSet_singleton b)]
  cases b <;> simp [unitInterval.toNNReal, unitInterval.symm, ENNReal.ofReal, Real.toNNReal,
    p.2.1, sub_nonneg.mpr p.2.2] <;> rfl

lemma expColMass (n : ℕ) (p : unitInterval) (a : Col n) :
    columnLaw n p {a} = ∏ i, ENNReal.ofReal (if a i then (p : ℝ) else 1 - (p : ℝ)) := by
  rw [columnLaw, Measure.pi_singleton]
  exact Finset.prod_congr rfl (fun i _ => expMass p (a i))

lemma expRef (n k : ℕ) : (reference n).map (fun x => x k) = columnLaw n half := by
  exact Measure.infinitePi_map_eval (fun _ : ℕ => columnLaw n half) k

lemma expMarg (n : ℕ) (θ : Param) :
    (law n θ).map (fun x => x (coord θ)) = columnLaw n (bias θ) := by
  classical
  have he : Measurable (fun x : Sample n => x (coord θ)) := measurable_pi_apply _
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply he (measurableSet_singleton a), law, withDensity_apply _ (he (measurableSet_singleton a))]
  let s : Set (Sample n) := (fun x => x (coord θ)) ⁻¹' {a}
  change (∫⁻ x in s, ENNReal.ofReal (likelihood θ x) ∂reference n) = _
  have hs : MeasurableSet s := he (measurableSet_singleton a)
  have hsc : reference n s = columnLaw n half {a} := by
    rw [← expRef n (coord θ), Measure.map_apply he (measurableSet_singleton a)]
  rw [setLIntegral_congr_fun hs (g := fun _ => ENNReal.ofReal (factor (bias θ) a)) (fun x hx => by
    have hxa : x (coord θ) = a := hx
    simp [likelihood, hxa]), lintegral_const, Measure.restrict_apply_univ, hsc]
  rw [expColMass, expColMass]
  unfold factor
  rw [ENNReal.ofReal_prod_of_nonneg, ← Finset.prod_mul_distrib]
  · apply Finset.prod_congr rfl
    intro i hi
    cases a i
    · simp only [Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_mul (by linarith [(bias θ).2.2])]
      congr 1
      change 2 * (1 - (bias θ : ℝ)) * (1 - 1 / 2) = _
      ring
    · simp only [if_true]
      rw [← ENNReal.ofReal_mul (by linarith [(bias θ).2.1])]
      congr 1
      change 2 * (bias θ : ℝ) * (1 / 2) = _
      ring
  · intro i hi
    cases a i <;> simp [(bias θ).2.1, (bias θ).2.2, sub_nonneg]

lemma expProb (n : ℕ) (θ : Param) : IsProbabilityMeasure (law n θ) := by
  constructor
  have he : Measurable (fun x : Sample n => x (coord θ)) := measurable_pi_apply _
  rw [← Set.preimage_univ (f := fun x : Sample n => x (coord θ)), ← Measure.map_apply he MeasurableSet.univ, expMarg, measure_univ]

lemma expHead (n : ℕ) : ∀ᵐ x ∂reference n, ∃ j : ℕ, x (j+1) = (fun _ => true) := by
  classical
  rw [ae_iff]
  let A : Set (Col n) := {fun _ => true}ᶜ
  let q := columnLaw n half A
  have hA : MeasurableSet A := (measurableSet_singleton _).compl
  have hpos : 0 < columnLaw n half {fun _ => true} := by
    rw [expColMass, pos_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    change ENNReal.ofReal (1 / 2 : ℝ) ≠ 0
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))
  have hq : q < 1 := by
    have he := measure_add_measure_compl (μ := columnLaw n half) (measurableSet_singleton (fun _ : Fin n => true))
    rw [measure_univ] at he
    have hf : columnLaw n half {fun _ => true} ≠ ∞ := measure_ne_top _ _
    apply (ENNReal.add_lt_add_iff_left hf).mp
    change _ + (columnLaw n half) A < _
    rw [show (columnLaw n half) {fun _ => true} + (columnLaw n half) A = 1 from he, add_comm]
    exact ENNReal.lt_add_right ENNReal.one_ne_top (ne_of_gt hpos)
  have hb (m : ℕ) : reference n {x | ¬ ∃ j : ℕ, x (j+1) = (fun _ => true)} ≤ q ^ m := by
    let s := (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩
    calc
      _ ≤ reference n ((↑s : Set ℕ).pi (fun _ => A)) := by
        apply measure_mono
        intro x hx k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
        exact fun h => hx ⟨j, h⟩
      _ = _ := by
        change Measure.infinitePi (fun _ : ℕ => columnLaw n half) _ = _
        rw [Measure.infinitePi_pi _ (fun _ _ => hA)]
        simp [q, s]
  have ht : Tendsto (fun m : ℕ => q^m) atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb) bot_le

lemma expMax {n : ℕ} (hn : 0 < n) (p : Mid) (x : Sample n)
    (hx : ∃ j : ℕ, x (j+1) = (fun _ => true)) :
    (∃ θ : Param, ∀ η, likelihood η x ≤ likelihood θ x) ∧
    ∀ θ : Param, (∀ η, likelihood η x ≤ likelihood θ x) → 1 ≤ |number θ-p.val| := by
  obtain ⟨j,hj⟩ := hx
  have hhit : likelihood (.inr j) x = (3 / 2 : ℝ)^n := by
    simp [likelihood, coord, bias, hj, factor]
    ring
  have hmid (a : Mid) : likelihood (.inl a) x < (3 / 2 : ℝ)^n := by
    have ha := a.property
    change 2 / 5 ≤ a.val ∧ a.val ≤ 3 / 5 at ha
    calc
      _ ≤ (∏ _ : Fin n, (6 / 5 : ℝ)) := by
        unfold likelihood factor
        apply Finset.prod_le_prod <;> intro i hi <;>
          cases h : x 0 i <;> simp [coord, bias, h] <;> linarith [ha.1, ha.2]
      _ = (6 / 5 : ℝ)^n := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ < _ := pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hn)
  have hright (k : ℕ) : likelihood (.inr k) x ≤ (3 / 2 : ℝ)^n := by
    calc
      _ ≤ (∏ _ : Fin n, (3 / 2 : ℝ)) := by
        unfold likelihood factor
        apply Finset.prod_le_prod <;> intro i hi <;>
          cases h : x (k+1) i <;> norm_num [coord, bias, h]
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨.inr j, fun η => ?_⟩, ?_⟩
  · rw [hhit]
    rcases η with a | k
    · exact (hmid a).le
    · exact hright k
  · intro θ hθ
    rcases θ with a | k
    · exact ((hmid a).not_ge (hhit ▸ hθ (.inr j))).elim
    · have hp : p.val ≤ 3/5 := p.property.2
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      change 1 ≤ |(k : ℝ) + 2 - p.val|
      exact le_trans (by linarith) (le_abs_self _)

noncomputable def expBit (b : Bool) : ℝ := if b then 1 else 0

lemma expBitMean (p : unitInterval) : (∫ b, expBit b ∂coin p) = (p : ℝ) := by
  classical
  have he : expBit = ({true} : Set Bool).indicator (fun _ => (1 : ℝ)) := by
    funext b
    cases b <;> simp [expBit]
  rw [he, integral_indicator (measurableSet_singleton _), integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, Measure.restrict_apply_univ, expMass]
  exact ENNReal.toReal_ofReal p.2.1

lemma expBitLp (p : unitInterval) : MemLp expBit 2 (coin p) := by
  apply MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable expBit)) 1
  exact Filter.Eventually.of_forall (fun b => by cases b <;> norm_num [expBit])

lemma expBitVariance (p : unitInterval) : variance expBit (coin p) = (p : ℝ) * (1 - p) := by
  have he : expBit ^ 2 = expBit := by
    funext b
    cases b <;> norm_num [Pi.pow_apply, expBit]
  rw [variance_eq_sub (expBitLp p), he, expBitMean]
  ring

lemma expColumnRisk (n : ℕ) (hn : 0 < n) (p : unitInterval) :
    (∫ a : Col n, ((∑ i, expBit (a i)) / n - p)^2 ∂columnLaw n p) = (p : ℝ) * (1 - p) / n := by
  classical
  let X (i : Fin n) (a : Col n) := expBit (a i)
  let S := ∑ i, X i
  have hSn (a : Col n) : S a = ∑ i, expBit (a i) := by simp [S, X, Finset.sum_apply]
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hInt (i : Fin n) : Integrable (X i) (columnLaw n p) :=
    (MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable (X i))) 1
      (Filter.Eventually.of_forall (fun a => by cases h : a i <;> norm_num [X, expBit, h])) : MemLp (X i) 2 (columnLaw n p)).integrable (by norm_num)
  have hMean (i : Fin n) : (∫ a, X i a ∂columnLaw n p) = (p : ℝ) := by
    have hp := measurePreserving_eval (μ := fun _ : Fin n => coin p) i
    have hh := integral_map (μ := Measure.pi (fun _ : Fin n => coin p)) hp.measurable.aemeasurable
      (measurable_of_countable expBit).aestronglyMeasurable
    rw [hp.map_eq, expBitMean] at hh
    exact hh.symm
  have hSum : (∫ a, S a ∂columnLaw n p) = (n : ℝ) * p := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hInt i)]
    simp [hMean, nsmul_eq_mul]
  have hAvg : (∫ a, S a * (n : ℝ)⁻¹ ∂columnLaw n p) = (p : ℝ) := by
    rw [integral_mul_const, hSum]
    field_simp
  have hVar : variance S (columnLaw n p) = (n : ℝ) * (p * (1 - p)) := by
    unfold S X columnLaw
    rw [variance_sum_pi (fun _ : Fin n => expBitLp p)]
    simp [expBitVariance, nsmul_eq_mul]
  simp only [← hSn, div_eq_mul_inv]
  rw [← hAvg, ← variance_eq_integral (measurable_of_countable _).aemeasurable, variance_mul_const, hVar, hAvg]
  field_simp
  <;> ring

lemma expRisk (n : ℕ) (hn : 0 < n) (p : Mid) :
    (∫ x, (estimate x-p.val)^2 ∂law n (.inl p)) = p.val*(1-p.val)/n := by
  let b := bias (.inl p)
  let f (a : Col n) : ℝ := ((∑ i, expBit (a i)) / n - (b : ℝ)) ^ 2
  have hm : Measurable (fun x : Sample n => x 0) := measurable_pi_apply 0
  have hh := integral_map (μ := law n (.inl p)) hm.aemeasurable (measurable_of_countable f).aestronglyMeasurable
  have he : (law n (.inl p)).map (fun x => x 0) = columnLaw n b := expMarg n (.inl p)
  rw [he] at hh
  exact hh.symm.trans (expColumnRisk n hn b)

end OMA.S_mo_180459

open OMA.S_mo_180459

theorem OMA.solution : type_of% @OMA.S_mo_180459.main := by
  constructor
  · intro n θ
    exact ⟨expProb n θ, expMarg n θ⟩
  · intro n hn p
    refine ⟨expRisk n hn p, ?_⟩
    have hh := (withDensity_absolutelyContinuous (reference n) (fun x => ENNReal.ofReal (likelihood (.inl p) x))).ae_le (expHead n)
    filter_upwards [hh] with x hx
    exact expMax hn p x hx
