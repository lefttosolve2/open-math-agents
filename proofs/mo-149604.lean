import OMAStatements.S_mo_149604

-- Problem: Sum of binomial coefficients weighted by a lower incomplete regularized gamma function
-- Upstream: formal-conjectures statements/mo-149604.lean:0 (declaration OMA.S_mo_149604.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_149604

lemma hasDerivAt_G (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x => Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ))
      (-(Real.exp (-x) * x ^ k / (k.factorial : ℝ))) x := by
  have hE : ∀ y : ℝ, HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-y) * (-1)) y := fun y =>
    (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
  induction k with
  | zero =>
    have h : (fun x : ℝ => Real.exp (-x) * ∑ j ∈ Finset.range (0 + 1), x ^ j / (j.factorial : ℝ))
        = fun x => Real.exp (-x) := by
      funext y; simp
    rw [h]
    convert hE x using 1
    simp
  | succ k ih =>
    have h : (fun x : ℝ => Real.exp (-x) * ∑ j ∈ Finset.range (k + 1 + 1), x ^ j / (j.factorial : ℝ))
        = fun x => Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ) +
          Real.exp (-x) * (x ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      funext y; rw [Finset.sum_range_succ]; ring
    rw [h]
    have h2 := (hE x).mul ((hasDerivAt_pow (k + 1) x).div_const (((k + 1).factorial : ℕ) : ℝ))
    refine (ih.add h2).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma integral_eq (k : ℕ) (t : ℝ) :
    (∫ x in 0..t, Real.exp (-x) * x ^ k) = (k.factorial : ℝ) *
      (1 - Real.exp (-t) * ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)) := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
      (fun x => -((k.factorial : ℝ) * (Real.exp (-x) *
        ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ))))
      (Real.exp (-x) * x ^ k) x := by
    intro x _
    refine (((hasDerivAt_G k x).const_mul (k.factorial : ℝ)).neg).congr_deriv ?_
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_neg, neg_neg]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · simp [Finset.sum_range_succ']
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

lemma P_eq (k : ℕ) (t : ℝ) :
    P k t = 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
  cases k with
  | zero => simp [P]
  | succ k =>
    simp only [P]
    rw [integral_eq, Real.Gamma_nat_eq_factorial]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

lemma S_eq (n : ℕ) (a t : ℝ) :
    S n a t = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k *
        (1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
  unfold S
  apply Finset.sum_congr rfl
  intro k _
  rw [P_eq]

lemma q_le_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤ 1 := by
  have h1 := Real.sum_le_exp_of_nonneg ht k
  calc Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)
      ≤ Real.exp (-t) * Real.exp t := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

lemma q_lower (k m : ℕ) (hk : k ≤ m) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (t * (r - 1)) / r ^ m := by
  have hA : ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      (∑ j ∈ Finset.range k, (t * r) ^ j / (j.factorial : ℝ)) / r ^ m := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hjm : j ≤ m := by
      have := Finset.mem_range.mp hj
      omega
    have hp : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1 hjm
    have hrm : 0 < r ^ m := by positivity
    have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    rw [mul_pow, le_div_iff₀ hrm, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hf.le
    exact mul_le_mul_of_nonneg_left hp (pow_nonneg ht j)
  have hB : ∑ j ∈ Finset.range k, (t * r) ^ j / (j.factorial : ℝ) ≤ Real.exp (t * r) :=
    Real.sum_le_exp_of_nonneg (by positivity) k
  have hrm : 0 < r ^ m := by positivity
  calc Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)
      ≤ Real.exp (-t) * (Real.exp (t * r) / r ^ m) := by
        gcongr
        exact hA.trans (by gcongr)
    _ = Real.exp (t * (r - 1)) / r ^ m := by
        rw [← mul_div_assoc, ← Real.exp_add]
        ring_nf

lemma exp_tail (k : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) :
    Real.exp t ≤ ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) +
      Real.exp (t * s) / s ^ k := by
  have hsum : HasSum (fun j : ℕ => t ^ j / (j.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  apply le_of_tendsto' hsum.tendsto_sum_nat
  intro N
  have hsk : 0 < s ^ k := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => j < k)]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact hj.2
    · intro j _ _
      positivity
  · calc ∑ j ∈ (Finset.range N).filter (fun j => ¬ j < k), t ^ j / (j.factorial : ℝ)
        ≤ ∑ j ∈ (Finset.range N).filter (fun j => ¬ j < k),
            (t * s) ^ j / (j.factorial : ℝ) / s ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          have hjk : k ≤ j := by omega
          have hp : s ^ k ≤ s ^ j := pow_le_pow_right₀ hs hjk
          have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
          rw [mul_pow, le_div_iff₀ hsk, div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hf.le
          exact mul_le_mul_of_nonneg_left hp (pow_nonneg ht j)
      _ ≤ ∑ j ∈ Finset.range N, (t * s) ^ j / (j.factorial : ℝ) / s ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro j _ _
          have : 0 ≤ t * s := by positivity
          positivity
      _ ≤ Real.exp (t * s) / s ^ k := by
          rw [← Finset.sum_div]
          gcongr
          exact Real.sum_le_exp_of_nonneg (by positivity) N

lemma Q_upper (k m : ℕ) (hk : m + 1 ≤ k) {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) :
    1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  have h := exp_tail k ht hs
  have hp : s ^ (m + 1) ≤ s ^ k := pow_le_pow_right₀ hs hk
  have hs0 : 0 < s ^ (m + 1) := by positivity
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp (-t) * Real.exp (t * s) = Real.exp (t * (s - 1)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  calc 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)
      = Real.exp (-t) * (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
        rw [mul_sub, he]
    _ ≤ Real.exp (-t) * (Real.exp (t * s) / s ^ k) := by
        gcongr
        linarith
    _ ≤ Real.exp (-t) * (Real.exp (t * s) / s ^ (m + 1)) := by
        gcongr
    _ = Real.exp (t * (s - 1)) / s ^ (m + 1) := by
        rw [← mul_div_assoc, he2]

/-- An exact finite formula, counterexamples to both proposed cutoffs,
and bounds valid at every cutoff. The counterexamples use t = 1,
c = 1/2 and n = 2, so both cutoffs in the question are 1. -/
theorem main_proof :
    (∀ (n : ℕ) (a t : ℝ), 0 < t →
      S n a t = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k *
        (1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ))) ∧
    (S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1) ∧
    (∀ (n m : ℕ) (a t r s : ℝ), 0 ≤ a → 0 < t → 0 < r → r ≤ 1 → 1 ≤ s →
      (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤ S n a t ∧
      S n a t ≤ binomCut n m a + Real.exp (t * (s - 1)) / s ^ (m + 1) *
        ((1 + a) ^ n - binomCut n m a)) := by
  refine ⟨fun n a t _ => S_eq n a t, ?_, ?_⟩
  · have e1 := Real.exp_one_gt_d9
    have e2 := Real.exp_one_lt_d9
    have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hpos := Real.exp_pos 1
    have hb1 : binomCut 2 1 1 = 3 := by
      simp [binomCut, Finset.sum_filter, Finset.sum_range_succ]
      norm_num
    have hb2 : binomCut 2 1 10 = 21 := by
      simp [binomCut, Finset.sum_filter, Finset.sum_range_succ]
      norm_num
    rw [hb1, hb2, S_eq, S_eq]
    simp [Finset.sum_range_succ, Nat.choose, hinv]
    constructor
    · rw [← sub_pos]
      field_simp
      norm_num at e1 e2 ⊢
      nlinarith
    · rw [← sub_pos]
      field_simp
      norm_num at e1 e2 ⊢
      nlinarith
  · intro n m a t r s ha ht hr hr1 hs
    rw [S_eq]
    have hQ0 : ∀ k, 0 ≤ 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) :=
      fun k => by linarith [q_le_one k ht.le]
    have hQ1 : ∀ k, 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤ 1 :=
      fun k => by
        have : 0 ≤ Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
          apply mul_nonneg (Real.exp_pos _).le
          apply Finset.sum_nonneg
          intro j _
          positivity
        linarith
    have hC : ∀ k, 0 ≤ (n.choose k : ℝ) * a ^ k := fun k => by positivity
    constructor
    · unfold binomCut
      rw [Finset.mul_sum]
      calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
            (1 - Real.exp (t * (r - 1)) / r ^ m) * ((n.choose k : ℝ) * a ^ k)
          ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), (n.choose k : ℝ) * a ^ k *
              (1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
            apply Finset.sum_le_sum
            intro k hk
            simp only [Finset.mem_filter] at hk
            have := q_lower k m hk.2 ht.le hr hr1
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (by linarith) (hC k)
        _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro k _ _
            exact mul_nonneg (hC k) (hQ0 k)
    · have hbin : (1 + a) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k := by
        rw [add_comm, add_pow]
        apply Finset.sum_congr rfl
        intro k _
        simp
        ring
      have hsplit : (1 + a) ^ n - binomCut n m a =
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), (n.choose k : ℝ) * a ^ k := by
        rw [hbin, binomCut, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
          (fun k => k ≤ m)]
        ring
      rw [hsplit, Finset.mul_sum, binomCut,
        ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m)]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro k _
        exact mul_le_of_le_one_right (hC k) (hQ1 k)
      · apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_filter] at hk
        have := Q_upper k m (by omega) ht.le hs
        rw [mul_comm (Real.exp (t * (s - 1)) / s ^ (m + 1))]
        exact mul_le_mul_of_nonneg_left this (hC k)


end OMA.S_mo_149604

theorem OMA.solution : type_of% @OMA.S_mo_149604.main :=
  OMA.S_mo_149604.main_proof
