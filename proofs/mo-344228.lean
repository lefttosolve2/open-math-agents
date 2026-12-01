import OMAStatements.S_mo_344228

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace WalkCounterexample

open OMA.S_mo_344228

noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

lemma half_ne_zero : half ≠ 0 := by
  intro h
  have he := congrArg (fun p : unitInterval => (p : ℝ)) h
  norm_num [half] at he

def magnitude (n : ℕ) : ℝ := (n : ℝ) ^ 2

lemma magnitude_integrable : Integrable magnitude (geometricMeasure half) := by
  apply (integrable_geometricMeasure_iff half_ne_zero).mpr
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ))
    (by norm_num)).mul_right (1 / 2 : ℝ)
  refine h.congr fun n => ?_
  simp only [half, magnitude, Real.norm_of_nonneg (sq_nonneg _)]
  ring

noncomputable def plusLaw : Measure ℝ := (geometricMeasure half).map magnitude

noncomputable def minusLaw : Measure ℝ := (geometricMeasure half).map (fun n => -magnitude n)

noncomputable def symmetricLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • plusLaw + (1 / 2 : ℝ≥0∞) • minusLaw

instance plusProbability : IsProbabilityMeasure plusLaw :=
  Measure.isProbabilityMeasure_map (measurable_of_countable magnitude).aemeasurable

instance minusProbability : IsProbabilityMeasure minusLaw :=
  Measure.isProbabilityMeasure_map (measurable_of_countable (fun n => -magnitude n)).aemeasurable

instance symmetricProbability : IsProbabilityMeasure symmetricLaw where
  measure_univ := by
    simp only [symmetricLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves _

lemma plus_integrable : Integrable (fun x : ℝ => x) plusLaw :=
  (integrable_map_measure (measurable_id.aestronglyMeasurable)
    (measurable_of_countable magnitude).aemeasurable).mpr magnitude_integrable

lemma minus_integrable : Integrable (fun x : ℝ => x) minusLaw :=
  (integrable_map_measure (measurable_id.aestronglyMeasurable)
    (measurable_of_countable (fun n => -magnitude n)).aemeasurable).mpr magnitude_integrable.neg

lemma symmetric_integrable : Integrable (fun x : ℝ => x) symmetricLaw :=
  (plus_integrable.smul_measure (by simp)).add_measure (minus_integrable.smul_measure (by simp))

lemma symmetric_mean : (∫ x : ℝ, x ∂symmetricLaw) = 0 := by
  unfold symmetricLaw
  rw [integral_add_measure (plus_integrable.smul_measure (by simp))
    (minus_integrable.smul_measure (by simp)), integral_smul_measure, integral_smul_measure]
  have hp : (∫ x : ℝ, x ∂plusLaw) = ∫ n, magnitude n ∂geometricMeasure half :=
    integral_map (measurable_of_countable magnitude).aemeasurable measurable_id.aestronglyMeasurable
  have hm : (∫ x : ℝ, x ∂minusLaw) = ∫ n, -magnitude n ∂geometricMeasure half :=
    integral_map (measurable_of_countable (fun n => -magnitude n)).aemeasurable
      measurable_id.aestronglyMeasurable
  rw [hp, hm, integral_neg]
  simp only [smul_neg, add_neg_cancel]

def liftJump (x : ℝ) : Fin 2 → ℝ := ![x, -x]

lemma jump_measurable : Measurable liftJump := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · change Measurable (fun x : ℝ => x)
    exact measurable_id
  · change Measurable (fun x : ℝ => -x)
    exact measurable_id.neg

noncomputable def law : Measure (Fin 2 → ℝ) := symmetricLaw.map liftJump

instance lawProbability : IsProbabilityMeasure law :=
  Measure.isProbabilityMeasure_map jump_measurable.aemeasurable

lemma law_centered (i : Fin 2) :
    Integrable (fun x => x i) law ∧ (∫ x, x i ∂law) = 0 := by
  have hM := (measurable_pi_apply i : Measurable (Function.eval i : (Fin 2 → ℝ) → ℝ))
  have hi : Integrable (fun x => liftJump x i) symmetricLaw := by
    fin_cases i
    · simpa [liftJump] using symmetric_integrable
    · change Integrable (fun x : ℝ => -x) symmetricLaw
      exact symmetric_integrable.neg
  refine ⟨(integrable_map_measure hM.aestronglyMeasurable jump_measurable.aemeasurable).mpr hi, ?_⟩
  rw [law, integral_map jump_measurable.aemeasurable hM.aestronglyMeasurable]
  fin_cases i
  · simpa [liftJump] using symmetric_mean
  · change (∫ x : ℝ, -x ∂symmetricLaw) = 0
    rw [integral_neg, symmetric_mean, neg_zero]

lemma lower_tail_mass {j : ℕ} {threshold : ℝ} (hj : threshold < (j : ℝ) ^ 2) :
    (1 / 2 : ℝ) ^ j / 4 ≤ symmetricLaw.real (Ioi threshold) := by
  have hsubset : ({j} : Set ℕ) ⊆ magnitude ⁻¹' Ioi threshold := by
    intro i hi
    have hi' : i = j := hi
    subst i
    exact hj
  have hl : geometricMeasure half {j} ≤ plusLaw (Ioi threshold) := by
    rw [plusLaw, Measure.map_apply (measurable_of_countable magnitude) measurableSet_Ioi]
    exact measure_mono hsubset
  have hm : (1 / 2 : ℝ≥0∞) * geometricMeasure half {j} ≤ symmetricLaw (Ioi threshold) := by
    simp only [symmetricLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hl (zero_le : (0 : ℝ≥0∞) ≤ 1 / 2)).trans le_self_add
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hm
  rw [ENNReal.toReal_mul, ← measureReal_def, geometricMeasure_real_singleton half_ne_zero] at hreal
  have he : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [he] at hreal
  norm_num [half] at hreal
  change _ ≤ symmetricLaw.real (Ioi threshold) at hreal
  linarith only [hreal]

lemma stays_measurable {d m : ℕ} (k : Fin d → ℝ) : MeasurableSet (@stays d m k) := by
  have he : @stays d m k = ⋂ (s : ℕ) (_ : 0 < s) (_ : s ≤ m) (j : Fin d),
      {x : Fin m → Fin d → ℝ | position x s j ≤ k j} := by
    ext x
    simp [stays]
  rw [he]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
  unfold position
  fun_prop

lemma position_succ {d m : ℕ} (v : Fin m → Fin d → ℝ) (i : Fin m) (j : Fin d) :
    position v (i.val + 1) j = v i j + position v i.val j := by
  have he : Finset.univ.filter (fun l : Fin m => l.val < i.val + 1) =
      insert i (Finset.univ.filter (fun l : Fin m => l.val < i.val)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.ext_iff]
    omega
  simp only [position, he, Finset.sum_insert (by simp : i ∉ Finset.univ.filter
    (fun l : Fin m => l.val < i.val))]

lemma jump_bound {m : ℕ} {k : Fin 2 → ℝ} (hk : ∀ j, 0 < k j)
    (x : Fin m → ℝ) (h : (fun i => liftJump (x i)) ∈ stays k) (i : Fin m) :
    x i ≤ k 0 + k 1 := by
  let v : Fin m → Fin 2 → ℝ := fun i => liftJump (x i)
  have h' : ∀ s : ℕ, 0 < s → s ≤ m → ∀ j : Fin 2, position v s j ≤ k j := h
  have hupper := h' (i.val + 1) (Nat.succ_pos _) i.isLt 0
  have hlower : position v i.val 1 ≤ k 1 := by
    by_cases hi : i.val = 0
    · simpa [position, hi] using (hk 1).le
    · exact h' i.val (Nat.pos_of_ne_zero hi) i.isLt.le 1
  have hop : position v i.val 1 = -position v i.val 0 := by
    unfold position
    simp only [v, liftJump, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_neg_distrib]
  rw [position_succ] at hupper
  rw [hop] at hlower
  change x i + position v i.val 0 ≤ k 0 at hupper
  linarith

lemma survival_upper {m : ℕ} (k : Fin 2 → ℝ) (hk : ∀ j, 0 < k j)
    {threshold : ℝ} (ht : k 0 + k 1 ≤ threshold) :
    (Measure.pi (fun _ : Fin m => law)).real (stays k) ≤
      (symmetricLaw.real (Iic threshold)) ^ m := by
  let μ := Measure.pi (fun _ : Fin m => symmetricLaw)
  let f : (Fin m → ℝ) → (Fin m → Fin 2 → ℝ) := fun x i => liftJump (x i)
  have hmap : μ.map f = Measure.pi (fun _ : Fin m => law) :=
    Measure.pi_map_pi (fun _ => jump_measurable.aemeasurable)
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro i
    exact jump_measurable.comp (measurable_pi_apply i)
  rw [← hmap, measureReal_def, Measure.map_apply hf (stays_measurable k)]
  have hA : f ⁻¹' stays k ⊆ univ.pi (fun _ : Fin m => Iic threshold) := by
    intro x hx
    exact mem_pi.mpr fun i _ => (jump_bound hk x hx i).trans ht
  calc
    _ ≤ μ.real (univ.pi (fun _ : Fin m => Iic threshold)) := measureReal_mono hA
    _ = _ := by
      simp only [μ, measureReal_def, Measure.pi_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]

lemma sq_le_two_pow {j : ℕ} (hj : 4 ≤ j) : (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hj' : 4 ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast
    rw [pow_succ (2 : ℝ) j]
    nlinarith [sq_nonneg ((j : ℝ) - 4)]

end WalkCounterexample

open OMA.S_mo_344228 WalkCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344228.main) := by
  intro H
  obtain ⟨C, _, M, hM⟩ := H 2 (by decide) law inferInstance law_centered
  obtain ⟨j, hj⟩ := exists_nat_gt (max 4 (max (M : ℝ) (max (2 * C * Real.log 4) (8 * Real.log 4))))
  have hj4 : 4 ≤ j := by exact_mod_cast ((le_max_left 4 _).trans hj.le : (4 : ℝ) ≤ (j : ℝ))
  have hjM : M ≤ j := by exact_mod_cast
    ((le_max_left (M : ℝ) _).trans ((le_max_right 4 _).trans hj.le))
  have hjC : 2 * C * Real.log 4 < (j : ℝ) :=
    (le_max_left _ _).trans_lt ((le_max_right (M : ℝ) _).trans_lt ((le_max_right 4 _).trans_lt hj))
  have hjlog : 8 * Real.log 4 < (j : ℝ) :=
    (le_max_right _ _).trans_lt ((le_max_right (M : ℝ) _).trans_lt ((le_max_right 4 _).trans_lt hj))
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  let m := 4 ^ j
  have hlog : Real.log (m : ℝ) = (j : ℝ) * Real.log 4 := by
    simp only [m, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hjm : j ≤ m := by
    have hp : (2 : ℝ) ^ j ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hsq := (sq_le_two_pow hj4).trans hp
    have hjR : 4 ≤ (j : ℝ) := by exact_mod_cast hj4
    have h : (j : ℝ) ≤ (4 : ℝ) ^ j := by
      nlinarith [mul_nonneg hjp.le (show 0 ≤ (j : ℝ) - 1 by linarith)]
    exact_mod_cast h
  have hm1 : 1 < m := by omega
  obtain ⟨k, hk, hp⟩ := hM m hm1 (hjM.trans hjm)
  let threshold := 2 * C * Real.log (m : ℝ)
  have hth : k 0 + k 1 ≤ threshold := by
    unfold threshold
    linarith [(hk 0).2, (hk 1).2]
  have hlt : threshold < (j : ℝ) ^ 2 := by
    rw [show threshold = 2 * C * Real.log (m : ℝ) from rfl, hlog]
    nlinarith [mul_lt_mul_of_pos_right hjC hjp]
  let q : ℝ := (1 / 2) ^ j / 4
  have htail : q ≤ symmetricLaw.real (Ioi threshold) := lower_tail_mass hlt
  have hle : symmetricLaw.real (Iic threshold) ≤ 1 - q := by
    have hc : (Ioi threshold)ᶜ = Iic threshold := compl_Ioi
    rw [← hc, measureReal_compl measurableSet_Ioi, probReal_univ]
    exact sub_le_sub_left htail _
  have hbase : symmetricLaw.real (Iic threshold) ≤ Real.exp (-q) :=
    hle.trans (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-q))
  have hsup := survival_upper (m := m) k (fun i => (hk i).1) hth
  have hexp : (Measure.pi (fun _ : Fin m => law)).real (stays k) ≤ Real.exp (-(m : ℝ) * q) := by
    calc
      _ ≤ (symmetricLaw.real (Iic threshold)) ^ m := hsup
      _ ≤ Real.exp (-q) ^ m := pow_le_pow_left₀ ENNReal.toReal_nonneg hbase _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hmq : (m : ℝ) * q = (2 : ℝ) ^ j / 4 := by
    change ((4 ^ j : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ j / 4) = _
    push_cast
    rw [← mul_div_assoc, ← mul_pow]
    norm_num
  have hdecay : 2 * Real.log (m : ℝ) < (m : ℝ) * q := by
    rw [hlog, hmq]
    nlinarith [sq_le_two_pow hj4, mul_lt_mul_of_pos_right hjlog hjp]
  have hsmall : Real.exp (-(m : ℝ) * q) < 1 / (m : ℝ) ^ 2 := by
    have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    calc
      _ < Real.exp (-(2 * Real.log (m : ℝ))) := Real.exp_lt_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, show 2 * Real.log (m : ℝ) = (↑(2 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hm, one_div]
  exact (not_lt_of_ge hp) (hexp.trans_lt hsmall)
