import OMAStatements.S_arxiv_2311_13071

namespace OMA.X_arxiv_2311_13071

open OMA.S_arxiv_2311_13071 Finset

noncomputable def expTerm (n : ℕ) (x : ℝ) : ℝ := x ^ n / (n.factorial : ℝ)

noncomputable def coefficientTerm (n k : ℕ) (u x : ℝ) : ℝ :=
  if 2 * k ≤ n then expTerm k u * expTerm (n - 2 * k) x else 0

noncomputable def coefficient (n : ℕ) (u x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), coefficientTerm n k u x

lemma fact_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by positivity

lemma h_coefficient (n : ℕ) (t x : ℝ) :
    h n t x = (n.factorial : ℝ) * coefficient n (-t / 2) x := by
  rw [h, coefficient, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases hk : 2 * k ≤ n
  · simp only [coefficientTerm, if_pos hk, expTerm]
    have hf : ((n - 2 * k).factorial : ℝ) * (n.descFactorial (2 * k) : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hk
    rw [← hf]
    field_simp [fact_ne]
  · simp [coefficientTerm, hk, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hk)]

lemma expTerm_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (expTerm (n + 1)) (expTerm n x) x := by
  have heq : ((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1) / ((n + 1).factorial : ℝ) =
      expTerm n x := by
    rw [expTerm, Nat.factorial_succ, Nat.cast_mul, show n + 1 - 1 = n by omega]
    field_simp [fact_ne]
  rw [← heq]
  exact (hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ)

lemma term_deriv_x (n k : ℕ) (u x : ℝ) :
    HasDerivAt (fun z => coefficientTerm (n + 1) k u z) (coefficientTerm n k u x) x := by
  by_cases hk : 2 * k ≤ n
  · simp only [coefficientTerm, if_pos hk, if_pos (show 2 * k ≤ n + 1 by omega),
      show n + 1 - 2 * k = (n - 2 * k) + 1 by omega]
    exact (expTerm_deriv (n - 2 * k) x).const_mul _
  · by_cases hk' : 2 * k ≤ n + 1
    · have hh : n + 1 - 2 * k = 0 := by omega
      simpa [coefficientTerm, hk, hk', hh, expTerm] using
        hasDerivAt_const x (expTerm k u)
    · simpa [coefficientTerm, hk, hk'] using hasDerivAt_const x (0 : ℝ)

lemma term_deriv_u (n k : ℕ) (u x : ℝ) :
    HasDerivAt (fun v => coefficientTerm (n + 2) (k + 1) v x) (coefficientTerm n k u x) u := by
  have hk' : 2 * (k + 1) ≤ n + 2 ↔ 2 * k ≤ n := by omega
  by_cases hk : 2 * k ≤ n
  · simp only [coefficientTerm, hk', if_pos hk,
      show n + 2 - 2 * (k + 1) = n - 2 * k by omega]
    exact (expTerm_deriv k u).mul_const _
  · simpa [coefficientTerm, hk', hk] using hasDerivAt_const u (0 : ℝ)

lemma coefficient_last_zero (n : ℕ) (u x : ℝ) : coefficientTerm n (n + 1) u x = 0 := by
  simp [coefficientTerm, show ¬ (2 * (n + 1) ≤ n) by omega]

lemma coefficient_long_sum (n : ℕ) (u x : ℝ) :
    (∑ k ∈ range (n + 2), coefficientTerm n k u x) = coefficient n u x := by
  rw [sum_range_succ, coefficient_last_zero, add_zero, coefficient]

lemma coefficient_deriv_x (n : ℕ) (u x : ℝ) :
    HasDerivAt (fun z => coefficient (n + 1) u z) (coefficient n u x) x := by
  have hd := HasDerivAt.fun_sum (u := range (n + 2)) (fun k _ => term_deriv_x n k u x)
  rw [coefficient_long_sum] at hd
  exact hd

lemma coefficient_deriv_u (n : ℕ) (u x : ℝ) :
    HasDerivAt (fun v => coefficient (n + 2) v x) (coefficient n u x) u := by
  have hd := HasDerivAt.fun_sum (u := range (n + 2)) (fun k _ => term_deriv_u n k u x)
  rw [coefficient_long_sum] at hd
  have heq : (fun v => coefficient (n + 2) v x) =
       fun v => (∑ k ∈ range (n + 2), coefficientTerm (n + 2) (k + 1) v x) + expTerm (n + 2) x := by
    funext v
    rw [coefficient, sum_range_succ']
    simp [coefficientTerm, expTerm]
  rw [heq]
  exact hd.add_const _

lemma hasSum_expTerm (x : ℝ) : HasSum (fun n => expTerm n x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hs := NormedSpace.expSeries_summable (𝕂 := ℝ) x
  simpa only [NormedSpace.expSeries_apply_eq_div' (𝕂 := ℝ) x, expTerm] using hs.hasSum

def degree (p : ℕ × ℕ) : ℕ := 2 * p.1 + p.2

def validIndices (n : ℕ) : Finset ℕ := (range (n + 1)).filter fun k => 2 * k ≤ n

def fiberEquiv (n : ℕ) : {p : ℕ × ℕ // degree p = n} ≃ ↥(validIndices n) where
  toFun p := ⟨p.val.1, by
    have hp := p.property
    simp only [validIndices, mem_filter, mem_range]
    unfold degree at hp
    omega⟩
  invFun k := ⟨(k.val, n - 2 * k.val), by
    have hk := (mem_filter.mp k.property).2
    dsimp [degree]
    omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hp := p.property
      change n - 2 * p.val.1 = p.val.2
      unfold degree at hp
      omega
  right_inv _ := rfl

lemma hasSum_coefficients (u x : ℝ) :
    HasSum (fun n => coefficient n u x) (Real.exp u * Real.exp x) := by
  have hu := hasSum_expTerm u
  have hx := hasSum_expTerm x
  have hp := hu.mul hx (summable_mul_of_summable_norm hu.summable.norm hx.summable.norm)
  have hs := (Equiv.sigmaFiberEquiv degree).hasSum_iff.mpr hp
  apply hs.sigma
  intro n
  apply (fiberEquiv n).symm.hasSum_iff.mp
  change HasSum (fun k : ↥(validIndices n) => expTerm k.val u * expTerm (n - 2 * k.val) x)
    (coefficient n u x)
  have hfin := hasSum_fintype (fun k : ↥(validIndices n) =>
    expTerm k.val u * expTerm (n - 2 * k.val) x)
  rw [Finset.sum_coe_sort (f := fun k => expTerm k u * expTerm (n - 2 * k) x), validIndices, Finset.sum_filter] at hfin
  exact hfin

lemma coefficient_scale (α u x : ℝ) (n : ℕ) :
    coefficient n (α ^ 2 * u) (α * x) = α ^ n * coefficient n u x := by
  rw [coefficient, coefficient, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases hk : 2 * k ≤ n
  · simp only [coefficientTerm, if_pos hk, expTerm, mul_pow, ← pow_mul]
    rw [show α ^ n = α ^ (2 * k) * α ^ (n - 2 * k) by
      rw [← pow_add, Nat.add_sub_of_le hk]]
    ring
  · simp [coefficientTerm, hk]

lemma hasSum_hermite (α t x : ℝ) :
    HasSum (fun n => α ^ n / (n.factorial : ℝ) * h n t x) (Real.exp (α * x - α ^ 2 * t / 2)) := by
  rw [show α * x - α ^ 2 * t / 2 = α ^ 2 * (-t / 2) + α * x by ring, Real.exp_add]
  have heq : (fun n => coefficient n (α ^ 2 * (-t / 2)) (α * x)) =
      fun n => α ^ n / (n.factorial : ℝ) * h n t x := by
    funext n
    rw [coefficient_scale, h_coefficient]
    field_simp [fact_ne]
  rw [← heq]
  exact hasSum_coefficients _ _

lemma initial (t x : ℝ) : h 0 t x = 1 ∧ h 1 t x = x := by
  norm_num [h, Finset.sum_range_succ, Nat.descFactorial]

lemma deriv_x (n : ℕ) (t x : ℝ) :
    deriv (fun z => h (n + 1) t z) x = ((n + 1).factorial : ℝ) * coefficient n (-t / 2) x := by
  simp_rw [h_coefficient]
  exact ((coefficient_deriv_x n (-t / 2) x).const_mul _).deriv

lemma deriv_t (n : ℕ) (t x : ℝ) :
    deriv (fun s => h (n + 2) s x) t =
      ((n + 2).factorial : ℝ) * (coefficient n (-t / 2) x * (-1 / 2)) := by
  simp_rw [h_coefficient]
  have ht : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) t := by
    simpa using (hasDerivAt_id t).neg.div_const 2
  exact (((coefficient_deriv_u n (-t / 2) x).comp t ht).const_mul _).deriv

lemma heat (n : ℕ) (t x : ℝ) :
    deriv (fun s => h n s x) t + 1 / 2 * deriv (fun y => deriv (fun z => h n t z) y) x = 0 := by
  cases n with
  | zero => simp only [fun s => (initial s x).1, fun z => (initial t z).1, deriv_const, mul_zero, add_zero]
  | succ n =>
    cases n with
    | zero =>
      simp only [fun s => (initial s x).2, fun z => (initial t z).2, deriv_const, deriv_id'',
        mul_zero, add_zero]
    | succ n =>
      change deriv (fun s => h (n + 2) s x) t +
        1 / 2 * deriv (fun y => deriv (fun z => h (n + 2) t z) y) x = 0
      rw [deriv_t]
      simp_rw [deriv_x (n + 1)]
      rw [((coefficient_deriv_x n (-t / 2) x).const_mul ((n + 2).factorial : ℝ)).deriv]
      ring

lemma at_origin (n : ℕ) (hn : 1 ≤ n) : h n 0 0 = 0 := by
  rw [h_coefficient, neg_zero, zero_div, coefficient]
  have hs : (∑ k ∈ range (n + 1), coefficientTerm n k 0 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rcases k with rfl | k
    · simp [coefficientTerm, expTerm, show n ≠ 0 by omega]
    · simp [coefficientTerm, expTerm, zero_pow (Nat.succ_ne_zero k)]
  rw [hs, mul_zero]

end OMA.X_arxiv_2311_13071

open OMA.S_arxiv_2311_13071 OMA.X_arxiv_2311_13071

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_13071.main := by
  refine ⟨hasSum_hermite, initial, heat, ?_, at_origin⟩
  intro n t x hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, deriv_x, h_coefficient, Nat.factorial_succ, Nat.cast_mul]
  ring
