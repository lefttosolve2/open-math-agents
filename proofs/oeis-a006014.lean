import OMAStatements.S_oeis_a006014

namespace OMA.A006014
open S_oeis_a006014 Finset PowerSeries

lemma first_size (n : ℕ) : (firstTable n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => cases n <;> [rfl; simp [firstTable, ih, Nat.add_assoc]]

lemma second_size (n : ℕ) : (secondTable n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [secondTable]; split <;> simp [ih]

lemma first_get (n i : ℕ) (h : i ≤ n) : (firstTable n).getD i 0 = a006014 i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | _
    · rfl
    rcases n with _ | n
    · obtain rfl : i = 0 := by omega
      rfl
    · rw [firstTable]
      simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_push,
        if_neg (by rw [first_size]; omega : ¬i = (firstTable (n + 1)).size)] using ih (by omega)

lemma second_get (n i : ℕ) (h : i ≤ n) : (secondTable n).getD i 0 = a379818 i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | _
    · rfl
    have hne : ¬i = (secondTable n).size := by rw [second_size]; omega
    rw [secondTable]
    split <;> simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_push, if_neg hne] using ih (by omega)

lemma a_recur (n : ℕ) :
    a006014 (n + 2) = (n + 2) * a006014 (n + 1) + ∑ i ∈ range n, a006014 (i + 1) * a006014 (n - i) := by
  change (firstTable (n + 2)).getD (n + 2) 0 = _
  rw [firstTable, Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos (first_size _).symm,
    Option.getD_some, first_get _ _ le_rfl]
  exact congrArg _ (sum_congr rfl fun i hi => by
    rw [mem_range] at hi; exact congrArg₂ (· * ·) (first_get _ _ (by omega)) (first_get _ _ (by omega)))

lemma a025_le (n : ℕ) : a025480 n ≤ n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rw [a025480]; split
  · omega
  · exact (ih (n / 2) (by omega)).trans (by omega)

lemma f_odd (k : ℕ) : a379818 (2 * k + 1) = a379818 k := by
  change (secondTable (2 * k + 1)).getD (2 * k + 1) 0 = _
  rw [secondTable, if_pos (by omega), show (2 * k + 1) / 2 = k by omega,
    Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos (second_size _).symm, Option.getD_some]
  exact second_get _ _ (by omega)

lemma f_even (k : ℕ) (hk : 0 < k) :
    let d := 2 ^ k.factorization 2
    a379818 (2 * k) = a379818 k + a379818 (k - d) + a379818 (2 * k - d) + a379818 (a025480 (k - 1)) := by
  dsimp only
  change (secondTable (2 * k)).getD (2 * k) 0 = _
  have heq : 2 * k = 2 * k - 1 + 1 := by omega
  conv_lhs => rw [heq, secondTable]
  simp only [← heq, if_neg (by omega : ¬2 * k % 2 = 1), show 2 * k / 2 = k by omega]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos (by rw [second_size]; omega), Option.getD_some]
  have := a025_le (k - 1); have : 0 < 2 ^ k.factorization 2 := by positivity
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (second_get _ _ (by omega)) (second_get _ _ (by omega))) (second_get _ _ (by omega))) (second_get _ _ (by omega))

lemma a025_dyadic (j k : ℕ) : a025480 (2 ^ j * (2 * k + 1) - 1) = k := by
  induction j with
  | zero => rw [a025480]; simp
  | succ j ih =>
    have : 0 < 2 ^ j * (2 * k + 1) := by positivity
    rw [pow_succ', mul_assoc, a025480, if_neg (by omega),
      show (2 * (2 ^ j * (2 * k + 1)) - 1) / 2 = 2 ^ j * (2 * k + 1) - 1 by omega, ih]

lemma f_dyadic (j k : ℕ) :
    a379818 (2 ^ (j + 1) * (2 * k + 1)) =
      a379818 (2 ^ j * (2 * k + 1)) + a379818 (2 ^ (j + 1) * k) +
      a379818 (2 ^ j * (2 * (2 * k) + 1)) + a379818 k := by
  have hv : (2 ^ j * (2 * k + 1)).factorization 2 = j := by
    rw [Nat.factorization_mul (by positivity) (by omega)]
    simp [Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2 * k + 1)]
  have h := f_even (2 ^ j * (2 * k + 1)) (by positivity)
  dsimp only at h; rw [hv, a025_dyadic] at h
  rwa [show 2 * (2 ^ j * (2 * k + 1)) = 2 ^ (j + 1) * (2 * k + 1) by ring,
    show 2 ^ j * (2 * k + 1) - 2 ^ j = 2 ^ (j + 1) * k by rw [mul_add, mul_one, Nat.add_sub_cancel, pow_succ]; ring,
    show 2 ^ (j + 1) * (2 * k + 1) - 2 ^ j = 2 ^ j * (2 * (2 * k) + 1) by
      rw [show 2 ^ (j + 1) * (2 * k + 1) = 2 ^ j * (2 * (2 * k) + 1) + 2 ^ j by ring, Nat.add_sub_cancel]] at h

def shift (u : ℕ → ℚ) (i : ℕ) : ℚ := u (i + 1)

def prepend (u : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => u i

def bt (j : ℕ) (u : ℕ → ℚ) : ℚ := ∑ i ∈ range (j + 1), (j.choose i : ℚ) * u i

lemma bt_succ (j : ℕ) (u : ℕ → ℚ) : bt (j + 1) u = bt j u + bt j (shift u) := by
  simpa [bt, shift, Nat.add_assoc] using sum_choose_succ_mul (fun i _ => u i) j

lemma bt_prepend_shift (j : ℕ) (u : ℕ → ℚ) : bt j u = u 0 + bt j (prepend (shift u)) := by
  simp only [bt, sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, prepend, shift, add_zero, mul_zero]
  ac_rfl

def expr (j : ℕ) (u : ℕ → ℚ) : ℚ := bt (j + 2) (prepend u) - u (j + 1) - bt j u

lemma expr_succ (j : ℕ) (u : ℕ → ℚ) : expr (j + 1) u = expr j u + u (j + 1) + expr j (shift u) + u 0 := by
  unfold expr
  rw [show j + 1 + 2 = j + 2 + 1 by omega, bt_succ (j + 2), bt_succ j,
    show shift (prepend u) = u from rfl, bt_prepend_shift (j + 2) u]
  unfold shift; ring

def dyad (k j : ℕ) : ℚ := a379818 (2 ^ j * k)

lemma dyad_step (j k : ℕ) : dyad (2 * k + 1) j = expr j (dyad k) := by
  have : ∀ j k, (a379818 (2 ^ j * (2 * k + 1)) : ℚ) = expr j (dyad k) := by
    intro j k; induction j generalizing k with
    | zero => simp [f_odd, expr, bt, prepend, dyad, sum_range_succ]; ring
    | succ j ih =>
      rw [f_dyadic, expr_succ, Nat.cast_add, Nat.cast_add, Nat.cast_add, ih, ih,
        show dyad (2 * k) = shift (dyad k) by funext i; simp [dyad, shift, pow_succ, mul_assoc]]
      simp [dyad]
  exact this j k

lemma pair_sum (u : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (2 * n), u i = (∑ i ∈ range n, u (2 * i)) + ∑ i ∈ range n, u (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    ring

def prefixSum (m j : ℕ) : ℚ := ∑ k ∈ range (2 ^ m), dyad k j

def step (u : ℕ → ℚ) (j : ℕ) : ℚ := bt (j + 2) (prepend u) - bt j u

lemma step_lin (a b : ℚ) (u v : ℕ → ℚ) : step (a • u - b • v) = a • step u - b • step v := by
  funext j
  have h (i : ℕ) : prepend (a • u - b • v) i = a * prepend u i - b * prepend v i := by
    cases i <;> simp [prepend, smul_eq_mul]
  simp only [step, bt, h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
    mul_left_comm _ a, mul_left_comm _ b, ← mul_sum]
  ring

lemma prefix_succ (m : ℕ) : prefixSum (m + 1) = step (prefixSum m) := by
  funext j
  change ∑ k ∈ range (2 ^ (m + 1)), dyad k j = _
  rw [pow_succ', pair_sum]
  have heven (k) : dyad (2 * k) j = dyad k (j + 1) := by simp [dyad, pow_succ, mul_assoc]
  have hprep (i) : prepend (prefixSum m) i = ∑ k ∈ range (2 ^ m), prepend (dyad k) i := by
    cases i <;> simp [prepend, prefixSum]
  simp only [heven, dyad_step, expr, sum_sub_distrib, step]
  have hB (q) : ∑ k ∈ range (2 ^ m), bt q (dyad k) = bt q (prefixSum m) := by
    simp only [bt, prefixSum, mul_sum, sum_comm (s := range (2 ^ m))]
  have hP (q) : ∑ k ∈ range (2 ^ m), bt q (prepend (dyad k)) = bt q (prepend (prefixSum m)) := by
    simp only [bt, hprep, mul_sum, sum_comm (s := range (2 ^ m))]
  rw [show ∑ k ∈ range (2 ^ m), dyad k (j + 1) = prefixSum m (j + 1) from rfl, hB, hP]; ring

def geo (t : ℚ) (j : ℕ) : ℚ := t ^ j

lemma bt_geo (t : ℚ) (j : ℕ) : bt j (geo t) = (1 + t) ^ j := by
  rw [add_comm, add_pow]; simp [bt, geo, mul_comm]

lemma step_geo (t : ℚ) (ht : t ≠ 0) : step (geo t) = (t + 1 + 1 / t) • geo (t + 1) - (1 / t) • geo 1 := by
  funext j
  have h (i) : t * prepend (geo t) i = prepend (shift (geo t)) i := by
    cases i <;> simp [prepend, shift, geo, pow_succ']
  have hbg : t * bt (j + 2) (prepend (geo t)) = (1 + t) ^ (j + 2) - 1 := by
    have heq : t * bt (j + 2) (prepend (geo t)) = bt (j + 2) (prepend (shift (geo t))) := by
      simp only [bt, mul_sum, mul_left_comm t, h]
    have hg0 : geo t 0 = 1 := pow_zero t
    linarith [heq, bt_prepend_shift (j + 2) (geo t), bt_geo t (j + 2), hg0]
  have hbg' : bt (j + 2) (prepend (geo t)) = ((1 + t) ^ (j + 2) - 1) / t :=
    (eq_div_iff ht).2 (by rw [mul_comm, hbg])
  change bt (j + 2) (prepend (geo t)) - bt j (geo t) = (t + 1 + 1 / t) * (t + 1) ^ j - 1 / t * 1 ^ j
  rw [bt_geo, hbg', pow_add, one_pow, add_comm 1 t]
  field_simp; ring

def alpha (t : ℕ) : ℚ := t + 1 + 1 / (t : ℚ)

def run : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, t => alpha t * run n (t + 1) - 1 / (t : ℚ) * run n 1

lemma prefix_run (n : ℕ) : prefixSum n 0 = run n 1 := by
  have hlin (k : ℕ) (a b : ℚ) (u v : ℕ → ℚ) : step^[k] (a • u - b • v) = a • step^[k] u - b • step^[k] v := by
    induction k generalizing u v with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, step_lin, ih]
  have hp : prefixSum n = step^[n] (geo 1) := by
    induction n with
    | zero => funext j; simp [prefixSum, dyad, geo]; rfl
    | succ n ih => rw [prefix_succ, ih, Function.iterate_succ_apply']
  have hr (k t : ℕ) (ht : 0 < t) : (step^[k] (geo t)) 0 = run k t := by
    induction k generalizing t with
    | zero => simp [geo, run]
    | succ k ih =>
      rw [Function.iterate_succ_apply, step_geo _ (mod_cast ht.ne'), hlin, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        show ((t : ℚ) + 1) = ((t + 1 : ℕ) : ℚ) by push_cast; ring,
        ih (t + 1) (by omega), show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, ih 1 (by omega)]
      simp [run, alpha]
  rw [hp, show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, hr n 1 (by omega)]

def path (n t : ℕ) : ℚ := ∏ i ∈ range n, alpha (t + i)

lemma path_head (n t : ℕ) : path (n + 1) t = alpha t * path n (t + 1) := by
  simp only [path, prod_range_succ', add_zero, ← add_assoc]; ac_rfl

lemma run_expansion (n t : ℕ) (ht : 0 < t) :
    run n t = path n t - ∑ i ∈ range n, path i t / (t + i : ℕ) * run (n - (i + 1)) 1 := by
  induction n generalizing t with
  | zero => simp [run, path]
  | succ n ih =>
    rw [run, ih (t + 1) (by omega), path_head, sum_range_succ']
    simp only [path, prod_range_zero, add_zero, Nat.add_sub_cancel, mul_sub, mul_sum]
    have hsum : (∑ i ∈ range n, alpha t * ((∏ k ∈ range i, alpha (t + 1 + k)) / (t + 1 + i : ℕ) * run (n - (i + 1)) 1)) =
        ∑ i ∈ range n, path (i + 1) t / (t + (i + 1) : ℕ) * run (n + 1 - (i + 2)) 1 :=
      sum_congr rfl fun i _ => by
        rw [path_head, path, show t + (i + 1) = t + 1 + i by omega, show n + 1 - (i + 2) = n - (i + 1) by omega]; ring
    rw [hsum]; unfold path; ring

def qCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 => path n 1 / (n + 1 : ℚ)

noncomputable def qSeries : PowerSeries ℚ := mk qCoeff
noncomputable def fSeries : PowerSeries ℚ := mk fun n => run n 1
noncomputable def pSeries : PowerSeries ℚ := mk fun n => path n 1

lemma derivative_q : derivative ℚ qSeries = pSeries := by
  ext n; simp only [coeff_derivative, qSeries, pSeries, qCoeff, coeff_mk]
  exact div_mul_cancel₀ _ (by positivity)

lemma multiply_q : qSeries * fSeries = pSeries := by
  ext n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i qSeries * coeff j fSeries), sum_range_succ']
  simp only [qSeries, fSeries, pSeries, coeff_mk, qCoeff, Nat.sub_zero, one_mul]
  have h := run_expansion n 1 (by decide)
  simp only [Nat.cast_add, Nat.cast_one, add_comm 1] at h ⊢; linarith

lemma q_equation :
    derivative ℚ qSeries = qSeries + 2 * (X * derivative ℚ qSeries) + X ^ 2 * derivative ℚ (derivative ℚ qSeries) := by
  ext n
  have hqr : ((n + 1 : ℕ) : ℚ) * qCoeff (n + 1) = ((n : ℚ) ^ 2 + n + 1) * qCoeff n := by
    rcases n with _ | n
    · simp [qCoeff, path]
    · simp only [qCoeff, path, prod_range_succ, alpha, Nat.cast_add, Nat.cast_one]; field_simp; ring
  have hx : coeff n (X * derivative ℚ qSeries) = n * qCoeff n := by
    cases n <;> [simp; simp [coeff_succ_X_mul, coeff_derivative, qSeries, mul_comm]]
  have hx2 : coeff n (X ^ 2 * derivative ℚ (derivative ℚ qSeries)) = n * (n - 1) * qCoeff n := by
    rcases n with _ | _ | n
    · simp [coeff_X_pow_mul']
    · norm_num [coeff_X_pow_mul']
    · rw [show n + 1 + 1 = n + 2 by omega, coeff_X_pow_mul _ 2 n, coeff_derivative, coeff_derivative]
      simp only [qSeries, coeff_mk, show n + 1 + 1 = n + 2 by omega]; push_cast; ring
  have h2 (y : PowerSeries ℚ) : coeff n (2 * y) = 2 * coeff n y := by rw [two_mul, map_add, two_mul]
  rw [map_add, map_add, h2, hx, hx2]
  simp only [coeff_derivative, qSeries, coeff_mk]
  rw [Nat.cast_succ] at hqr; linear_combination hqr

lemma f_equation : fSeries = 1 + 2 * (X * fSeries) + X ^ 2 * (derivative ℚ fSeries + fSeries ^ 2) := by
  have hQ : derivative ℚ qSeries = qSeries * fSeries := derivative_q.trans multiply_q.symm
  have hD : derivative ℚ (derivative ℚ qSeries) = derivative ℚ qSeries * fSeries + qSeries * derivative ℚ fSeries := by
    rw [hQ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hQ]; ring
  have h := q_equation; nth_rewrite 1 [hQ] at h; rw [hD, hQ] at h
  exact mul_left_cancel₀ (a := qSeries)
    (fun h0 => by have := congrArg (coeff 0) h0; norm_num [qSeries, qCoeff] at this)
    (by linear_combination h)

lemma run_recur (n : ℕ) :
    run (n + 1) 1 = (n + 2 : ℕ) * run n 1 + ∑ i ∈ range n, run i 1 * run (n - (i + 1)) 1 := by
  have h := congrArg (coeff (n + 1)) f_equation
  have h2 (d) (y : PowerSeries ℚ) : coeff d (2 * y) = 2 * coeff d y := by rw [two_mul, map_add, two_mul]
  rcases n with _ | n
  · norm_num [h2, fSeries, coeff_succ_X_mul, coeff_X_pow_mul'] at h ⊢; linarith
  · rw [map_add, map_add, h2, coeff_succ_X_mul, coeff_X_pow_mul', if_pos (by omega : 2 ≤ n + 1 + 1),
      show n + 1 + 1 - 2 = n by omega, map_add, pow_two, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i fSeries * coeff j fSeries)] at h
    simp only [coeff_derivative, coeff_one, show n + 1 + 1 ≠ 0 by omega, if_false,
      zero_add, fSeries, coeff_mk, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h ⊢
    rw [show ∑ i ∈ range (n + 1), run i 1 * run (n - i) 1 = ∑ i ∈ range (n + 1), run i 1 * run (n + 1 - (i + 1)) 1 from
      sum_congr rfl fun i _ => by congr 2; omega] at h
    linarith

lemma a_eq_run (n : ℕ) : (a006014 (n + 1) : ℚ) = run n 1 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | n
  · norm_num [a006014, firstTable, run]
  · rw [a_recur, run_recur]; push_cast; rw [ih n (by omega)]
    exact congrArg _ (sum_congr rfl fun i hi => by
      rw [mem_range] at hi
      rw [show n - i = n - (i + 1) + 1 by omega, ih i (by omega), ih (n - (i + 1)) (by omega)])

end OMA.A006014

open OMA.A006014 OMA.S_oeis_a006014 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a006014.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (a_eq_run m).trans (prefix_run m).symm
  simp only [prefixSum, dyad, pow_zero, one_mul] at h
  simpa [Nat.add_sub_cancel] using (mod_cast h : a006014 (m + 1) = ∑ k ∈ range (2 ^ m), a379818 k)
