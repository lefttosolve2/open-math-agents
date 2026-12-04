import OMAStatements.S_mo_71471

namespace OMA.X_mo_71471

open MeasureTheory Finset OMA.S_mo_71471

private noncomputable def interval (b a : ℝ) : Measure ℝ := volume.restrict (Set.Ioc b a)
private noncomputable def box (b a : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => interval b a)

private instance interval_finite (b a : ℝ) : IsFiniteMeasure (interval b a) := by
  unfold interval
  infer_instance

private instance box_finite (b a : ℝ) (n : ℕ) : IsFiniteMeasure (box b a n) := by
  unfold box
  infer_instance

private theorem compact_integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (b a : ℝ) :
    Integrable f (box b a n) := by
  unfold box interval
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  apply (hf.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc))).mono_set
  exact fun x hx i hi => ⟨(hx i hi).1.le, (hx i hi).2⟩

private theorem moment_integral {b a : ℝ} (hab : b ≤ a) (j : ℕ) :
    (∫ x, x^j ∂interval b a) = moment b a j := by
  rw [interval, ← intervalIntegral.integral_of_le hab, integral_pow]
  rfl

private theorem integral_two_sums {α ι κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : Finset ι) (Q : Finset κ) (f : ι → κ → α → ℝ)
    (h : ∀ p ∈ P, ∀ q ∈ Q, Integrable (f p q) μ) :
    (∫ x, ∑ p ∈ P, ∑ q ∈ Q, f p q x ∂μ) =
      ∑ p ∈ P, ∑ q ∈ Q, ∫ x, f p q x ∂μ := by
  rw [integral_finsetSum P (fun p hp => integrable_finsetSum Q (h p hp))]
  exact sum_congr rfl fun p hp => integral_finsetSum Q (h p hp)

private noncomputable def raw {n : ℕ} (k m : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i ^ 2)^k * (∑ i, x i)^m

private theorem moment_continuous (n k m : ℕ) : Continuous (raw (n := n) k m) := by
  unfold raw
  fun_prop

private theorem box_formula {b a : ℝ} (hab : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i) := by
  let P := piAntidiag (univ : Finset (Fin n)) k
  let Q := piAntidiag (univ : Finset (Fin n)) m
  let F (p q : Fin n → ℕ) (x : Fin n → ℝ) :=
    (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
      ∏ i, x i ^ (2*p i+q i)
  have hexp (x : Fin n → ℝ) : raw k m x = ∑ p ∈ P, ∑ q ∈ Q, F p q x := by
    unfold raw
    rw [sum_pow_eq_sum_piAntidiag, sum_pow_eq_sum_piAntidiag, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    unfold F
    simp_rw [pow_add, pow_mul]
    rw [prod_mul_distrib]
    ring
  change (∫ x, raw k m x ∂box b a n) = _
  simp_rw [hexp]
  rw [integral_two_sums P Q F]
  · refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    unfold F
    rw [integral_const_mul]
    congr 1
    unfold box
    rw [integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n => interval b a)
      (fun i (x : ℝ) => x^(2*p i+q i))]
    exact prod_congr rfl fun i _ => moment_integral hab _
  · intro p _ q _
    apply compact_integrable
    unfold F
    fun_prop

private theorem box_succ {b a : ℝ} (hab : b ≤ a) (n k m : ℕ) :
    boxMoment b a (n+1) k m =
      ∑ p ∈ range (k+1), ∑ q ∈ range (m+1),
        (k.choose p : ℝ) * (m.choose q : ℝ) *
        moment b a (2*p+q) * boxMoment b a n (k-p) (m-q) := by
  let μ := interval b a
  let ν := box b a n
  let _ : IsFiniteMeasure μ := interval_finite b a
  let _ : IsFiniteMeasure ν := box_finite b a n
  let F (p q : ℕ) (x : ℝ × (Fin n → ℝ)) :=
    ((k.choose p : ℝ) * (m.choose q : ℝ)) *
      (x.1^(2*p+q) * raw (k-p) (m-q) x.2)
  change (∫ x, raw k m x ∂Measure.pi (fun _ : Fin (n+1) => μ)) = _
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp']
  have he (x : ℝ × (Fin n → ℝ)) :
      raw k m ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm x)
        = ∑ p ∈ range (k+1), ∑ q ∈ range (m+1), F p q x := by
    unfold raw
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [add_pow, add_pow, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    unfold F raw
    rw [pow_add, pow_mul]
    ring
  simp_rw [he]
  change (∫ x, ∑ p ∈ range (k+1), ∑ q ∈ range (m+1), F p q x ∂μ.prod ν) = _
  rw [integral_two_sums _ _ F]
  · refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    unfold F
    rw [integral_const_mul, integral_prod_mul (μ := μ) (ν := ν)
      (fun x : ℝ => x^(2*p+q)) (raw (k-p) (m-q))]
    change _ * ((∫ x, x^(2*p+q) ∂interval b a) * boxMoment b a n (k-p) (m-q)) = _
    rw [moment_integral hab]
    ring
  · intro p _ q _
    unfold F
    apply Integrable.const_mul
    apply Integrable.mul_prod
    · exact ((continuous_id.pow (2*p+q)).continuousOn.integrableOn_compact
        (μ := volume) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact compact_integrable (moment_continuous n _ _) b a

private theorem box_zero (b a : ℝ) (k m : ℕ) :
    boxMoment b a 0 k m = if k = 0 ∧ m = 0 then 1 else 0 := by
  simp only [boxMoment, univ_eq_empty, sum_empty]
  by_cases hk : k = 0 <;> by_cases hm : m = 0 <;>
    simp [MeasureTheory.measureReal_def, hk, hm]

private theorem forward_recurrence {b a : ℝ} (hab : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m = boxTable b a n k m := by
  induction n generalizing k m with
  | zero => rw [box_zero, boxTable]
  | succ n ih =>
    rw [box_succ hab, boxTable]
    simp_rw [ih]

private theorem moment_rev (b a : ℝ) (j : ℕ) : moment b a j = -moment a b j := by
  unfold moment
  rw [← neg_div, neg_sub]

private theorem table_rev (b a : ℝ) (n k m : ℕ) :
    boxTable b a n k m = (-1 : ℝ)^n * boxTable a b n k m := by
  induction n generalizing k m with
  | zero => simp [boxTable]
  | succ n ih =>
    rw [boxTable, boxTable, mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    rw [moment_rev b a, ih, pow_succ]
    ring

private theorem formula_rev (b a : ℝ) (n k m : ℕ) :
    (∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i)) =
      (-1 : ℝ)^n *
        ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
          ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
            (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
              ∏ i, moment a b (2 * p i + q i) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  simp_rw [moment_rev b a]
  rw [Finset.prod_neg, card_univ, Fintype.card_fin]
  ring

end OMA.X_mo_71471

open OMA.S_mo_71471 OMA.X_mo_71471 in
theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  unfold orientedBoxMoment
  by_cases h : b ≤ a
  · rw [if_pos h]
    exact ⟨forward_recurrence h n k m, box_formula h n k m⟩
  · rw [if_neg h]
    exact ⟨by rw [table_rev b a, forward_recurrence (le_of_not_ge h)],
      by rw [formula_rev b a, box_formula (le_of_not_ge h)]⟩
