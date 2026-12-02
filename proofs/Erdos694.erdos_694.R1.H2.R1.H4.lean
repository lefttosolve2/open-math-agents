import OMAReductions.R_Erdos694_erdos_694_R1_H2_R1
import Mathlib

/-!
# Effective Mertens bound for all real arguments

The elementary weighted prime estimates and partial-summation identity through
`reciprocal_identity` are adapted from @carterleffen's preliminary sieve proof,
https://github.com/lefttosolve2/open-math-agents/pull/36806.
We retain the telescoping tail estimate to obtain the quantitative remainder,
then interpolate across the unit intervals between successive integers.
The parent reduction also records an earlier formalization, `sum_inv_prime_explicit`
in the merged proof of Erdos50.erdos_50_singular.R1.H2.R1.H2.R1.H1.
-/

open Filter Topology Finset Real

namespace MertensQuantitative

lemma stirling_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn0.le n
  rw [div_le_iff₀ hf] at h
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h'
  linarith

lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    rw [Nat.mem_primesLE]
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp), hpp⟩
  · intro p _ hp
    rw [Finsupp.notMem_support_iff] at hp
    simp [hp]

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ (n.factorial).factorization p := by
  rw [Nat.factorization_factorial hp (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 1 ∈ Finset.Ico 1 (n + 1) := by rw [Finset.mem_Ico]; omega
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simpa using this

lemma mertens_first_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
      (by exact_mod_cast Nat.factorial_le_pow n)
  have h2 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p ≤
      Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_primesLE]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have h3 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial).factorization p : ℝ) := by
      exact_mod_cast div_le_factorization_factorial hpp n
    have h4 : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by
      exact_mod_cast Nat.lt_div_mul_add hpp.pos
    have h5 : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp0]; linarith
    linarith
  have h6 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p =
      n * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h7 : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have h8 : n * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left h8 hn0

lemma mertens_log_succ_le (x : ℝ) (hx : 0 < x) : Real.log (x + 1) ≤ Real.log x + 1 / x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  have h' : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

lemma mertens_tail_step (x : ℝ) (hx : 1 < x) :
    Real.log x / (x * (x - 1)) + (Real.log (x + 1) + 1) / x ≤ (Real.log x + 1) / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have h1 : Real.log (x + 1) - Real.log x ≤ 1 / x := by linarith [mertens_log_succ_le x hx0]
  have h2 : (x - 1) * (Real.log (x + 1) - Real.log x) ≤ (x - 1) * (1 / x) :=
    mul_le_mul_of_nonneg_left h1 hx1.le
  have h3 : (x - 1) * (1 / x) ≤ 1 := by rw [mul_one_div, div_le_one hx0]; linarith
  have key : (Real.log x + 1) / (x - 1) - Real.log x / (x * (x - 1)) -
      (Real.log (x + 1) + 1) / x =
      (1 - (x - 1) * (Real.log (x + 1) - Real.log x)) / (x * (x - 1)) := by
    field_simp; ring
  have h4 : 0 ≤ (1 - (x - 1) * (Real.log (x + 1) - Real.log x)) / (x * (x - 1)) :=
    div_nonneg (by linarith) (by positivity)
  linarith

lemma mertens_tail_bound (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 (n + 1), Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) +
      (Real.log ((n : ℝ) + 2) + 1) / ((n : ℝ) + 1) ≤ Real.log 2 + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := mertens_tail_step ((k : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have e0 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have e1 : (k : ℝ) + 2 - 1 = k + 1 := by ring
    have e2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 2 + 1 := by push_cast; ring
    have e3 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [e0, e2, e3]; rw [e1] at h ⊢; linarith

lemma mertens_first_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - (2 + Real.log 2) ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := stirling_lower n hn
  have h2 : Real.log (n.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE n, (n : ℝ) / ((p : ℝ) - 1) * Real.log p := by
    rw [log_factorial_eq_sum_primesLE]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have h3 : ((n.factorial).factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp n
    have h4 : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_sub hpp.one_le, Nat.cast_one] at h4
    linarith
  have h5 : ∑ p ∈ Nat.primesLE n, (n : ℝ) / ((p : ℝ) - 1) * Real.log p =
      n * ∑ p ∈ Nat.primesLE n, Real.log p / p +
        n * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      linarith
    field_simp; ring
  have h6 : ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ Real.log 2 + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hsub : Nat.primesLE (k + 1) ⊆ Finset.Icc 2 (k + 1) := by
      rw [Nat.primesLE_eq_filter_Icc_two]; exact Finset.filter_subset _ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun m : ℕ => Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))) (fun m hm _ => by
        rw [Finset.mem_Icc] at hm
        have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
        exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith)))
    have hb := mertens_tail_bound k
    have hpos : 0 ≤ (Real.log ((k : ℝ) + 2) + 1) / ((k : ℝ) + 1) :=
      div_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith)])
        (by positivity)
    linarith
  have h7 : n * (Real.log n - (2 + Real.log 2)) ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / p := by
    have := mul_le_mul_of_nonneg_left h6 hn0.le
    nlinarith
  exact le_of_mul_le_mul_left h7 hn0

lemma mertens_first_explicit (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ Nat.primesLE n, Real.log p / p - Real.log n| ≤ 2 + Real.log 2 := by
  rw [abs_le]
  have h1 := mertens_first_upper n hn
  have h2 := mertens_first_lower n hn
  have h3 : Real.log 4 ≤ 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  constructor <;> linarith

lemma primesLE_sum_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Nat.primesLE (n + 1), f p =
      ∑ p ∈ Nat.primesLE n, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert (Nat.notMem_primesLE n)]; ring
  · simp

lemma mertens_sum_by_parts (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p =
      (∑ p ∈ Nat.primesLE n, Real.log p / p) * (1 / Real.log (n : ℝ)) +
        ∑ m ∈ Finset.Ico 2 n, (∑ p ∈ Nat.primesLE m, Real.log p / p) *
          (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : Nat.primesLE 2 = {2} := by decide
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [h2]; field_simp
  | succ n hn ih =>
    rw [primesLE_sum_succ, primesLE_sum_succ, Finset.sum_Ico_succ_top hn, ih]
    have hx : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hl : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))).ne'
    split_ifs with hp
    · have e : (∑ p ∈ Nat.primesLE n, Real.log p / p +
            Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          (∑ p ∈ Nat.primesLE n, Real.log p / p) * (1 / Real.log ((n + 1 : ℕ) : ℝ)) +
            1 / ((n + 1 : ℕ) : ℝ) := by field_simp
      rw [e]; ring
    · ring

lemma mertens_loglog_step (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ u + 1 / 2) :
    u * (1 / u - 1 / v) ≤ Real.log v - Real.log u ∧
      Real.log v - Real.log u ≤ (u + 1 / 2) * (1 / u - 1 / v) := by
  have hv0 : 0 < v := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < v / u by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < v / u by positivity)
  rw [Real.log_div hv0.ne' hu.ne'] at h1 h2
  constructor
  · have e : u * (1 / u - 1 / v) = 1 - (v / u)⁻¹ := by field_simp
    linarith
  · have e : (u + 1 / 2) * (1 / u - 1 / v) - (v / u - 1) =
        (v - u) * (u + 1 / 2 - v) / (u * v) := by field_simp
    have h3 : 0 ≤ (v - u) * (u + 1 / 2 - v) / (u * v) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith

noncomputable def primeLogWeight (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesLE, Real.log p / p

noncomputable def logStep (n : ℕ) : ℝ :=
  1 / Real.log (n + 2 : ℕ) - 1 / Real.log (n + 1 + 2 : ℕ)

lemma logStep_nonneg (n : ℕ) : 0 ≤ logStep n := by
  unfold logStep
  apply sub_nonneg.mpr
  refine one_div_le_one_div_of_le (Real.log_pos (by norm_cast; omega)) ?_
  exact Real.log_le_log (by positivity) (by norm_cast; omega)

lemma summable_logStep : Summable logStep := by
  refine summable_of_sum_range_le logStep_nonneg (c := 1 / Real.log 2) fun n => ?_
  simp only [logStep]
  rw [Finset.sum_range_sub']
  have h : 0 ≤ 1 / Real.log (n + 2 : ℕ) :=
    div_nonneg zero_le_one (Real.log_natCast_nonneg _)
  simp only [zero_add, Nat.cast_ofNat]
  linarith

noncomputable def mertensIncrement (n : ℕ) : ℝ :=
  primeLogWeight (n + 2) * logStep n -
    (Real.log (Real.log (n + 1 + 2 : ℕ)) - Real.log (Real.log (n + 2 : ℕ)))

lemma norm_mertensIncrement_le (n : ℕ) :
    ‖mertensIncrement n‖ ≤ (2 + Real.log 2 + 1 / 2) * logStep n := by
  let k := n + 2
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by dsimp [k]; omega)
  let u := Real.log (k : ℝ)
  let v := Real.log ((k + 1 : ℕ) : ℝ)
  have hu : 0 < u := Real.log_pos (by linarith)
  have huv : u ≤ v := Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
  have hv : v ≤ u + 1 / 2 := by
    dsimp [u, v]
    push_cast
    have h1 := mertens_log_succ_le (k : ℝ) (by linarith)
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk
    linarith
  have hw : 1 / u - 1 / v = logStep n := by
    have h : n + 1 + 2 = k + 1 := rfl
    simp [logStep, u, v, k, h]
  obtain ⟨hlo, hhi⟩ := mertens_loglog_step u v hu huv hv
  rw [hw] at hlo hhi
  have hs : |primeLogWeight k - u| ≤ 2 + Real.log 2 :=
    mertens_first_explicit k (by dsimp [k]; omega)
  rw [abs_le] at hs
  have hsw1 := mul_le_mul_of_nonneg_right hs.1 (logStep_nonneg n)
  have hsw2 := mul_le_mul_of_nonneg_right hs.2 (logStep_nonneg n)
  have hstep : n + 1 + 2 = k + 1 := rfl
  unfold mertensIncrement
  rw [hstep, Real.norm_eq_abs, abs_le]
  change -((2 + Real.log 2 + 1 / 2) * logStep n) ≤
      primeLogWeight k * logStep n - (Real.log v - Real.log u) ∧ _
  constructor <;> linarith

lemma reciprocal_identity (n : ℕ) :
    (∑ p ∈ (n + 2).primesLE, (1 : ℝ) / p) - Real.log (Real.log (n + 2 : ℕ)) =
      (primeLogWeight (n + 2) / Real.log (n + 2 : ℕ) - Real.log (Real.log 2)) +
        ∑ k ∈ Finset.range n, mertensIncrement k := by
  rw [mertens_sum_by_parts _ (by omega), Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, mertensIncrement]
  rw [Finset.sum_sub_distrib]
  have hn : (∑ k ∈ Finset.range n, (Real.log (Real.log (k + 1 + 2 : ℕ)) -
      Real.log (Real.log (k + 2 : ℕ)))) =
      Real.log (Real.log (n + 2 : ℕ)) - Real.log (Real.log 2) := by
    rw [Finset.sum_range_sub (fun k : ℕ => Real.log (Real.log (k + 2 : ℕ))) n]
    rfl
  rw [hn]
  have heq (k : ℕ) : k + 2 + 1 = k + 1 + 2 := by omega
  simp only [primeLogWeight, logStep, Nat.add_comm 2, heq, div_eq_mul_inv, one_mul]
  ring

lemma shift_logStep_sum (n m : ℕ) :
    ∑ j ∈ Finset.range m, logStep (j+n) =
      1 / Real.log (n + 2 : ℕ) - 1 / Real.log (m+n+2 : ℕ) := by
  unfold logStep
  have e (j : ℕ) : j + n + 1 = j + 1 + n := by omega
  simp_rw [e]
  simpa only [zero_add] using
    Finset.sum_range_sub' (fun j : ℕ => 1 / Real.log (j + n + 2 : ℕ)) m

lemma tail_bound (n : ℕ) :
    |∑' j, mertensIncrement (j+n)| ≤ 4 / Real.log (n+2 : ℕ) := by
  have hs : Summable mertensIncrement :=
    (summable_logStep.mul_left (2 + Real.log 2 + 1 / 2)).of_norm_bounded norm_mertensIncrement_le
  have ht : Summable (fun j => mertensIncrement (j+n)) := (summable_nat_add_iff n).2 hs
  refine le_of_tendsto ht.hasSum.tendsto_sum_nat.abs (Eventually.of_forall fun m => ?_)
  calc
    |∑ j ∈ range m, mertensIncrement (j+n)| ≤ ∑ j ∈ range m, |mertensIncrement (j+n)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range m, 4 * logStep (j+n) := by
      apply Finset.sum_le_sum
      intro j _
      exact (norm_mertensIncrement_le (j+n)).trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.log_two_lt_d9]) (logStep_nonneg _))
    _ = 4 * (1 / Real.log (n + 2 : ℕ) - 1 / Real.log (m+n+2 : ℕ)) := by
      rw [← Finset.mul_sum, shift_logStep_sum]
    _ ≤ 4 / Real.log (n+2 : ℕ) := by
      have h := div_nonneg (zero_le_one' ℝ) (Real.log_natCast_nonneg (m+n+2))
      simp only [div_eq_mul_inv, one_mul] at h ⊢
      linarith

lemma integer_estimate :
    ∃ B : ℝ, ∀ m : ℕ, 2 ≤ m →
      |(∑ p ∈ m.primesLE, (1 : ℝ) / p) - Real.log (Real.log m) - B| ≤ 7 / Real.log m := by
  have hs : Summable mertensIncrement :=
    (summable_logStep.mul_left (2 + Real.log 2 + 1 / 2)).of_norm_bounded norm_mertensIncrement_le
  refine ⟨1 - Real.log (Real.log 2) + ∑' k, mertensIncrement k, ?_⟩
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
  have hv : 0 < Real.log (n+2 : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < n+2 by omega))
  have hweight : |primeLogWeight (n+2) - Real.log (n+2 : ℕ)| ≤ 3 :=
    (mertens_first_explicit (n+2) (by omega)).trans (by linarith [Real.log_two_lt_d9])
  rw [reciprocal_identity n, ← hs.sum_add_tsum_nat_add n]
  have heq : primeLogWeight (n+2) / Real.log (n+2 : ℕ) - Real.log (Real.log 2) +
      ∑ k ∈ range n, mertensIncrement k - (1 - Real.log (Real.log 2) +
      ((∑ k ∈ range n, mertensIncrement k) + ∑' j, mertensIncrement (j+n))) =
      (primeLogWeight (n+2) - Real.log (n+2 : ℕ)) / Real.log (n+2 : ℕ) -
      ∑' j, mertensIncrement (j+n) := by rw [sub_div, div_self hv.ne']; ring
  rw [heq]
  calc
    _ ≤ |(primeLogWeight (n+2) - Real.log (n+2 : ℕ)) / Real.log (n+2 : ℕ)| +
        |∑' j, mertensIncrement (j+n)| := abs_sub _ _
    _ ≤ 3 / Real.log (n+2 : ℕ) + 4 / Real.log (n+2 : ℕ) := by
      rw [abs_div, abs_of_pos hv]
      exact add_le_add (div_le_div_of_nonneg_right hweight hv.le) (tail_bound n)
    _ = _ := by ring

lemma quantitative_mertens_sixteen :
    ∃ B : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
        ≤ 16 / Real.log x := by
  obtain ⟨B, hB⟩ := integer_estimate
  refine ⟨B, ?_⟩
  intro x hx
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := (Nat.le_floor_iff (by linarith)).2 (by norm_num; linarith)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ)+1 := Nat.lt_floor_add_one x
  have hp : 0 < (n : ℝ) := by linarith
  have hv : 0 < Real.log n := Real.log_pos (by linarith)
  have hw : 0 < Real.log x := Real.log_pos (by linarith)
  have hvw : Real.log n ≤ Real.log x := Real.log_le_log hp hnx
  have hdiff : Real.log x ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul hp.ne' (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hv2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hloglog : |Real.log (Real.log x) - Real.log (Real.log n)| ≤ 1 / Real.log n := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv hvw))]
    have ha := Real.log_le_sub_one_of_pos (div_pos hw hv)
    rw [Real.log_div hw.ne' hv.ne'] at ha
    refine ha.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne', one_mul]
    linarith [Real.log_two_lt_d9]
  have hprimes : (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime = n.primesLE := by
    ext p
    simp [Nat.mem_primesLE, n]
  rw [hprimes]
  have hr := abs_sub ((∑ p ∈ n.primesLE, (1 : ℝ)/p) - Real.log (Real.log n) - B)
    (Real.log (Real.log x) - Real.log (Real.log n))
  have heq : (∑ p ∈ n.primesLE, (1 : ℝ)/p) - Real.log (Real.log x) - B =
      ((∑ p ∈ n.primesLE, (1 : ℝ)/p) - Real.log (Real.log n) - B) -
      (Real.log (Real.log x) - Real.log (Real.log n)) := by ring
  rw [heq]
  refine hr.trans ((add_le_add (hB n hn) hloglog).trans ?_)
  rw [← add_div, div_le_div_iff₀ hv hw]
  linarith

end MertensQuantitative

theorem OMA.solution : OMA.R_Erdos694_erdos_694_R1_H2_R1.H4 := by
  obtain ⟨B, hB⟩ := MertensQuantitative.quantitative_mertens_sixteen
  exact ⟨B, 16, by norm_num, hB⟩
