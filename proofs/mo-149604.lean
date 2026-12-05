import OMAStatements.S_mo_149604
import Mathlib

namespace OMAHelper149604

/-- The Poisson upper tail in closed form. -/
noncomputable def Q (k : ℕ) (t : ℝ) : ℝ :=
  1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)

lemma hasDeriv_G (k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => Real.exp (-y) * ∑ j ∈ Finset.range (k + 1), y ^ j / (j.factorial : ℝ))
      (-(Real.exp (-x) * x ^ k / (k.factorial : ℝ))) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg' x).exp
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    have h2 : HasDerivAt (fun y : ℝ => y ^ (k + 1) / ((k + 1).factorial : ℝ))
        (((k + 1 : ℕ) : ℝ) * x ^ k / ((k + 1).factorial : ℝ)) x := by
      simpa using (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
    have h3 := ih.add (h1.mul h2)
    have hf : (fun y : ℝ => Real.exp (-y) *
          ∑ j ∈ Finset.range (k + 1 + 1), y ^ j / (j.factorial : ℝ)) =
        (fun y : ℝ => Real.exp (-y) * ∑ j ∈ Finset.range (k + 1), y ^ j / (j.factorial : ℝ)) +
          (fun y : ℝ => Real.exp (-y)) *
            (fun y : ℝ => y ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      funext y
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [Finset.sum_range_succ _ (k + 1)]
      ring
    rw [hf]
    refine h3.congr_deriv ?_
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma integral_eq (k : ℕ) (t : ℝ) :
    ∫ x in (0:ℝ)..t, Real.exp (-x) * x ^ k =
      (k.factorial : ℝ) *
        (1 - Real.exp (-t) * ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)) := by
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) t, HasDerivAt
      (fun y : ℝ => -(k.factorial : ℝ) *
        (Real.exp (-y) * ∑ j ∈ Finset.range (k + 1), y ^ j / (j.factorial : ℝ)))
      (Real.exp (-x) * x ^ k) x := by
    intro x _
    refine ((hasDeriv_G k x).const_mul (-(k.factorial : ℝ))).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ k)
      MeasureTheory.volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h0 : ∑ j ∈ Finset.range (k + 1), (0:ℝ) ^ j / (j.factorial : ℝ) = 1 := by
    rw [Finset.sum_range_succ']
    simp
  simp only [h0]
  simp
  ring

lemma P_eq (k : ℕ) (t : ℝ) : OMA.S_mo_149604.P k t = Q k t := by
  cases k with
  | zero => simp [OMA.S_mo_149604.P, Q]
  | succ k =>
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    simp only [OMA.S_mo_149604.P, Q]
    rw [integral_eq, Real.Gamma_nat_eq_factorial]
    field_simp

lemma Q_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ Q k t := by
  unfold Q
  have h1 := Real.sum_le_exp_of_nonneg ht k
  have h2 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t)).le
  linarith

lemma Q_le_one {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : Q k t ≤ 1 := by
  unfold Q
  have h1 : 0 ≤ ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have h3 := mul_nonneg (Real.exp_pos (-t)).le h1
  linarith

lemma Q_anti {t : ℝ} (ht : 0 ≤ t) {k l : ℕ} (h : k ≤ l) : Q l t ≤ Q k t := by
  unfold Q
  have hs : ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      ∑ j ∈ Finset.range l, t ^ j / (j.factorial : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun j _ _ => by positivity)
  have h3 := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-t)).le
  linarith

lemma Q_lower {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr1 : r ≤ 1) (m : ℕ) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ Q m t := by
  unfold Q
  have key : r ^ m * ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ) ≤ Real.exp (t * r) := by
    calc r ^ m * ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ)
        = ∑ j ∈ Finset.range m, r ^ m * (t ^ j / (j.factorial : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range m, (t * r) ^ j / (j.factorial : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjm : j ≤ m := (Finset.mem_range.mp hj).le
          have h1 : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1 hjm
          have h2 : 0 ≤ t ^ j / (j.factorial : ℝ) := by positivity
          have h3 := mul_le_mul_of_nonneg_right h1 h2
          have h4 : (t * r) ^ j / (j.factorial : ℝ) = r ^ j * (t ^ j / (j.factorial : ℝ)) := by
            rw [mul_pow]; ring
          rw [h4]
          exact h3
      _ ≤ Real.exp (t * r) := Real.sum_le_exp_of_nonneg (by positivity) m
  have hexp : Real.exp (t * (r - 1)) = Real.exp (t * r) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  have hrm : 0 < r ^ m := by positivity
  have h5 : Real.exp (-t) * ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (t * r) * Real.exp (-t) / r ^ m := by
    rw [le_div_iff₀ hrm]
    have h6 := mul_le_mul_of_nonneg_left key (Real.exp_pos (-t)).le
    linarith
  linarith

lemma tail_key {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) (M : ℕ) :
    s ^ M * (Real.exp t - ∑ j ∈ Finset.range M, t ^ j / (j.factorial : ℝ)) ≤
      Real.exp (t * s) := by
  have hs0 : 0 ≤ s := by linarith
  have hlim : Filter.Tendsto
      (fun N : ℕ => s ^ M * (∑ j ∈ Finset.range N, t ^ j / (j.factorial : ℝ) -
        ∑ j ∈ Finset.range M, t ^ j / (j.factorial : ℝ)))
      Filter.atTop
      (nhds (s ^ M * (Real.exp t - ∑ j ∈ Finset.range M, t ^ j / (j.factorial : ℝ)))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp t).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h
    exact (h.sub_const _).const_mul _
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop M] with N hN
  rw [← Finset.sum_Ico_eq_sub _ hN, Finset.mul_sum]
  calc ∑ j ∈ Finset.Ico M N, s ^ M * (t ^ j / (j.factorial : ℝ))
      ≤ ∑ j ∈ Finset.Ico M N, (t * s) ^ j / (j.factorial : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : M ≤ j := (Finset.mem_Ico.mp hj).1
        have h1 : s ^ M ≤ s ^ j := pow_le_pow_right₀ hs hjm
        have h2 : 0 ≤ t ^ j / (j.factorial : ℝ) := by positivity
        have h3 := mul_le_mul_of_nonneg_right h1 h2
        have h4 : (t * s) ^ j / (j.factorial : ℝ) = s ^ j * (t ^ j / (j.factorial : ℝ)) := by
          rw [mul_pow]; ring
        rw [h4]
        exact h3
    _ ≤ ∑ j ∈ Finset.range N, (t * s) ^ j / (j.factorial : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        · intro j _ _
          positivity
    _ ≤ Real.exp (t * s) := Real.sum_le_exp_of_nonneg (by positivity) N

lemma Q_upper {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s) (M : ℕ) :
    Q M t ≤ Real.exp (t * (s - 1)) / s ^ M := by
  unfold Q
  have key := tail_key ht hs M
  have hexp : Real.exp (t * (s - 1)) = Real.exp (t * s) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have hsm : 0 < s ^ M := by positivity
  have h1 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  rw [hexp, le_div_iff₀ hsm]
  have h2 : (1 - Real.exp (-t) * ∑ j ∈ Finset.range M, t ^ j / (j.factorial : ℝ)) * s ^ M =
      Real.exp (-t) *
        (s ^ M * (Real.exp t - ∑ j ∈ Finset.range M, t ^ j / (j.factorial : ℝ))) := by
    linear_combination (-(s ^ M)) * h1
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left key (Real.exp_pos (-t)).le
  linarith

lemma S_eq (n : ℕ) (a t : ℝ) :
    OMA.S_mo_149604.S n a t =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k * Q k t := by
  unfold OMA.S_mo_149604.S
  exact Finset.sum_congr rfl (fun k _ => by rw [P_eq])

lemma B_eq (n m : ℕ) (a : ℝ) :
    OMA.S_mo_149604.binomCut n m a =
      ∑ k ∈ Finset.range (n + 1), if k ≤ m then (n.choose k : ℝ) * a ^ k else 0 := by
  unfold OMA.S_mo_149604.binomCut
  rw [Finset.sum_filter]

lemma pow_eq (n : ℕ) (a : ℝ) :
    (1 + a) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [mul_comm]

lemma exp_neg_one_bounds : (1 : ℝ) / 4 < Real.exp (-1) ∧ Real.exp (-1) < 2 / 5 := by
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-1)
  have hlt := Real.exp_one_lt_d9
  have hgt := Real.exp_one_gt_d9
  constructor <;> nlinarith

lemma part2 :
    OMA.S_mo_149604.S 2 1 1 < OMA.S_mo_149604.binomCut 2 1 1 ∧
      OMA.S_mo_149604.binomCut 2 1 10 < OMA.S_mo_149604.S 2 10 1 := by
  obtain ⟨hlo, hhi⟩ := exp_neg_one_bounds
  constructor
  · rw [S_eq, B_eq]
    simp only [Q]
    norm_num [Finset.sum_range_succ, Nat.choose]
    linarith
  · rw [S_eq, B_eq]
    simp only [Q]
    norm_num [Finset.sum_range_succ, Nat.choose]
    linarith

lemma part3 (n m : ℕ) (a t r s : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 1 ≤ s) :
    (1 - Real.exp (t * (r - 1)) / r ^ m) * OMA.S_mo_149604.binomCut n m a ≤
        OMA.S_mo_149604.S n a t ∧
      OMA.S_mo_149604.S n a t ≤ OMA.S_mo_149604.binomCut n m a +
        Real.exp (t * (s - 1)) / s ^ (m + 1) *
          ((1 + a) ^ n - OMA.S_mo_149604.binomCut n m a) := by
  constructor
  · rw [S_eq, B_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hc : 0 ≤ (n.choose k : ℝ) * a ^ k := by positivity
    split_ifs with hkm
    · have h1 := Q_lower ht.le hr hr1 m
      have h2 := Q_anti ht.le hkm
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hc
    · rw [mul_zero]
      exact mul_nonneg hc (Q_nonneg ht.le k)
  · have hsum : OMA.S_mo_149604.binomCut n m a +
        Real.exp (t * (s - 1)) / s ^ (m + 1) *
          ((1 + a) ^ n - OMA.S_mo_149604.binomCut n m a) =
        ∑ k ∈ Finset.range (n + 1),
          ((if k ≤ m then (n.choose k : ℝ) * a ^ k else 0) +
            Real.exp (t * (s - 1)) / s ^ (m + 1) *
              ((n.choose k : ℝ) * a ^ k -
                (if k ≤ m then (n.choose k : ℝ) * a ^ k else 0))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← B_eq, ← pow_eq]
    rw [hsum, S_eq]
    apply Finset.sum_le_sum
    intro k hk
    have hc : 0 ≤ (n.choose k : ℝ) * a ^ k := by positivity
    split_ifs with hkm
    · have h1 := Q_le_one ht.le k
      have h2 := mul_le_mul_of_nonneg_left h1 hc
      simp only [sub_self, mul_zero, add_zero]
      linarith
    · have hkm' : m + 1 ≤ k := by omega
      have h1 := Q_anti ht.le hkm'
      have h2 := Q_upper ht.le hs (m + 1)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hc
      simp only [sub_zero, zero_add]
      linarith

end OMAHelper149604

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨?_, OMAHelper149604.part2, ?_⟩
  · intro n a t _
    rw [OMAHelper149604.S_eq]
    rfl
  · intro n m a t r s ha ht hr hr1 hs
    exact OMAHelper149604.part3 n m a t r s ha ht hr hr1 hs
