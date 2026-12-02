import OMAStatements.S_oeis_a207409
import Mathlib

/-!
# Proof of OEIS A207409 (Mike Jones's Prime-Remainder Triangle Conjecture)

We prove that for every `n >= 2`, writing `p = p_n` (the 1-based n-th prime), there is a unique
column `k in [1, n)` maximizing `p_n mod p_k`, and for `n > 2`, `k > 1` and `p_n mod p_{k-1}` is odd.

Proof structure:
1. Using `ArithmeticFunction.vonMangoldt_sum`, `T(n) = sum_{k=1}^n log k = sum_{m=1}^n psi(n / m)`.
   Applying Chebyshev's 30-identity `E(n) = T(n) - T(n/2) - T(n/3) - T(n/5) + T(n/30)` and
   period-30 Abel summation yields `psi(n) - psi(n / 6) <= E(n) <= psi(n)`.
2. Elementary induction with `Real.log_le_sub_one_of_pos` (no Stirling or integrals) gives
   `n log n - n + 1 <= T(n) <= n log n - n + log n + 1`, yielding
   `A * n - 5 log n - 1 <= E(n) <= A * n + 5 log n` for `n >= 30`, with
   `A = (7/15) log 2 + (3/10) log 3 + (1/6) log 5 in [0.921, 0.922]`.
3. Strong induction gives the linear bound `psi(n) <= (57/50) * n + 920` for all `n`.
   Combined with `Chebyshev.psi_sub_theta_le`, `theta(4x/3) > theta(x)` for `x >= 146000`.
   A 37-prime ladder covers `9 <= x < 146000`, giving a prime in `(x, 4x/3]` for all `x >= 9`.
4. For `p_n >= 29`, there is a prime in `(p_n/2, 2p_n/3)` and a prime in `(p_n/3, p_n/2)`.
   Thus the smallest prime `p_k > p_n/2` satisfies `p_n mod p_k = p_n - p_k > p_n/3`, strictly
   beating every other prime remainder, while `p_{k-1} in (p_n/3, p_n/2)` gives
   `p_n mod p_{k-1} = p_n - 2 * p_{k-1}`, which is odd. Small cases `2 <= n <= 9` are checked directly.
-/

namespace A207409Proof

open Finset Real ArithmeticFunction Chebyshev Nat
open scoped BigOperators Nat.Prime

/-! ### Section 1: Chebyshev's 30-identity via `vonMangoldt_sum` and Abel summation -/

noncomputable def T (n : ℕ) : ℝ :=
  ∑ k ∈ Ioc 0 n, Real.log (k : ℝ)

lemma Te (n : ℕ) :
    T n = ∑ m ∈ Ioc 0 n, psi ((n / m : ℕ) : ℝ) := by
  unfold T
  have h1 : ∑ k ∈ Ioc 0 n, Real.log (k : ℝ) =
      ∑ k ∈ Ioc 0 n, ∑ d ∈ k.divisors, Λ d := by
    refine sum_congr rfl fun k _ => ?_
    exact (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
  rw [h1]
  let S : Finset (ℕ × ℕ) := (Ioc 0 n ×ˢ Ioc 0 n).filter fun p => p.1 * p.2 ≤ n
  have hlhs : (∑ k ∈ Ioc 0 n, ∑ d ∈ k.divisors, Λ d) = ∑ p ∈ S, Λ p.2 := by
    rw [sum_sigma']
    refine sum_nbij (fun q => (q.1 / q.2, q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨hk0, hkn⟩, ⟨hdvd, _⟩⟩
      have hdpos : 0 < q.2 := Nat.pos_of_dvd_of_pos hdvd hk0
      have hqpos : 0 < q.1 / q.2 := Nat.div_pos (Nat.le_of_dvd hk0 hdvd) hdpos
      have hmul : (q.1 / q.2) * q.2 = q.1 := Nat.div_mul_cancel hdvd
      simp only [S, mem_filter, mem_product, mem_Ioc]
      exact ⟨⟨⟨hqpos, le_trans (Nat.div_le_self _ _) hkn⟩,
        ⟨hdpos, le_trans (Nat.le_of_dvd hk0 hdvd) hkn⟩⟩, hmul.symm ▸ hkn⟩
    · intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_coe, mem_sigma, mem_Ioc, Nat.mem_divisors] at hq1 hq2
      simp only [Prod.mk.injEq] at heq
      have h2 : q1.2 = q2.2 := heq.2
      have h1' : q1.1 = q2.1 := by
        calc q1.1 = (q1.1 / q1.2) * q1.2 := (Nat.div_mul_cancel hq1.2.1).symm
          _ = (q2.1 / q2.2) * q2.2 := by rw [heq.1, heq.2]
          _ = q2.1 := Nat.div_mul_cancel hq2.2.1
      exact Sigma.ext h1' (heq_of_eq h2)
    · intro p hp
      simp only [S, Finset.mem_coe, mem_filter, mem_product, mem_Ioc] at hp
      rcases hp with ⟨⟨⟨hm0, _⟩, ⟨hd0, _⟩⟩, hle⟩
      refine ⟨⟨p.1 * p.2, p.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_sigma, mem_Ioc, Nat.mem_divisors]
        exact ⟨⟨Nat.mul_pos hm0 hd0, hle⟩, ⟨dvd_mul_left p.2 p.1, (Nat.mul_pos hm0 hd0).ne'⟩⟩
      · exact Prod.ext (Nat.mul_div_cancel p.1 hd0) rfl
    · intro _ _; rfl
  have hrhs : (∑ p ∈ S, Λ p.2) = ∑ m ∈ Ioc 0 n, psi ((n / m : ℕ) : ℝ) := by
    simp only [S, sum_filter, sum_product]
    refine sum_congr rfl fun m hm => ?_
    rw [← sum_filter, psi, Nat.floor_natCast]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [mem_filter, mem_Ioc]
    have hm0 : 0 < m := (mem_Ioc.1 hm).1
    constructor
    · rintro ⟨⟨hd0, _⟩, hle⟩
      exact ⟨hd0, (Nat.le_div_iff_mul_le hm0).2 (by linarith)⟩
    · rintro ⟨hd0, hdle⟩
      have hmul : m * d ≤ n := by
        have := (Nat.le_div_iff_mul_le hm0).1 hdle
        linarith
      exact ⟨⟨hd0, le_trans (Nat.le_mul_of_pos_left d hm0) hmul⟩, hmul⟩
  rw [hlhs, hrhs]

lemma Td (n d : ℕ) (hd : 0 < d) :
    T (n / d) = ∑ m ∈ Ioc 0 n, if d ∣ m then psi ((n / m : ℕ) : ℝ) else 0 := by
  rw [Te, ← sum_filter]
  refine sum_nbij (fun r => d * r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_Ioc] at hr
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨Nat.mul_pos hd hr.1, ?_⟩, dvd_mul_right d r⟩
    have := (Nat.le_div_iff_mul_le hd).1 hr.2
    linarith
  · intro r1 _ r2 _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    simp only [Finset.mem_coe, mem_filter, mem_Ioc] at hm
    rcases hm with ⟨⟨hm0, hmn⟩, ⟨r, rfl⟩⟩
    have hr0 : 0 < r := Nat.pos_of_mul_pos_left hm0
    refine ⟨r, ?_, rfl⟩
    simp only [Finset.mem_coe, mem_Ioc]
    exact ⟨hr0, (Nat.le_div_iff_mul_le hd).2 (by linarith)⟩
  · intro r _
    rw [Nat.div_div_eq_div_mul]

def c (m : ℕ) : ℤ :=
  1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

def S (k : ℕ) : ℤ :=
  ∑ m ∈ Ioc 0 k, c m

lemma Cm (m : ℕ) : c (m + 30) = c m := by
  have h2 : (2 ∣ m + 30) ↔ (2 ∣ m) := by omega
  have h3 : (3 ∣ m + 30) ↔ (3 ∣ m) := by omega
  have h5 : (5 ∣ m + 30) ↔ (5 ∣ m) := by omega
  have h30 : (30 ∣ m + 30) ↔ (30 ∣ m) := by omega
  simp only [c, h2, h3, h5, h30]

lemma Ss (k : ℕ) : S (k + 1) = S k + c (k + 1) := by
  unfold S
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le k)]

lemma Sa (k : ℕ) : S (k + 30) = S k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 30 = (k + 30) + 1 by omega, Ss (k + 30), Ss k, ih,
      show k + 30 + 1 = (k + 1) + 30 by omega, Cm]

lemma Se (k : ℕ) : S k = S (k % 30) := by
  have hmul : ∀ q r : ℕ, S (r + 30 * q) = S r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 30 * (q + 1) = (r + 30 * q) + 30 by ring, Sa, ih]
  have hdiv := Nat.div_add_mod k 30
  conv_lhs => rw [← hdiv, add_comm, hmul (k / 30) (k % 30)]

lemma Sb (k : ℕ) : 0 ≤ S k ∧ S k ≤ 1 := by
  rw [Se]
  have hk : k % 30 < 30 := Nat.mod_lt k (by norm_num)
  revert hk
  generalize k % 30 = r
  revert r
  decide

lemma Sl (m : ℕ) (h1 : 1 ≤ m) (h5 : m ≤ 5) : S m = 1 := by
  interval_cases m <;> decide

lemma Sc (g : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, (c m : ℝ) * g m =
      (∑ m ∈ Ioc 0 N, (S m : ℝ) * (g m - g (m + 1))) + (S N : ℝ) * g (N + 1) := by
  induction N with
  | zero => simp [S]
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), Finset.sum_Ioc_succ_top (Nat.zero_le N), ih]
    have hS : (S (N + 1) : ℝ) = (S N : ℝ) + (c (N + 1) : ℝ) := by exact_mod_cast Ss N
    rw [hS]
    ring

noncomputable def E (n : ℕ) : ℝ :=
  T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30)

lemma Ee (n : ℕ) :
    E n = ∑ m ∈ Ioc 0 n, (S m : ℝ) *
      (psi ((n / m : ℕ) : ℝ) - psi ((n / (m + 1) : ℕ) : ℝ)) := by
  have hE : E n = ∑ m ∈ Ioc 0 n, (c m : ℝ) * psi ((n / m : ℕ) : ℝ) := by
    unfold E
    rw [Te n, Td n 2 (by norm_num), Td n 3 (by norm_num),
      Td n 5 (by norm_num), Td n 30 (by norm_num)]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [c]
    split_ifs <;> push_cast <;> ring
  rw [hE, Sc (fun m => psi ((n / m : ℕ) : ℝ)) n]
  have hzero : n / (n + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_succ_self n)
  rw [hzero, Nat.cast_zero, psi_zero, mul_zero, add_zero]

lemma E_le_psi (n : ℕ) : E n ≤ psi (n : ℝ) := by
  rw [Ee]
  let g : ℕ → ℝ := fun m => psi ((n / m : ℕ) : ℝ)
  have hstep : ∀ m ∈ Ioc 0 n, (S m : ℝ) * (g m - g (m + 1)) ≤ 1 * (g m - g (m + 1)) := by
    intro m hm
    have hdiff : 0 ≤ g m - g (m + 1) := sub_nonneg.2 (psi_mono (by
      exact_mod_cast Nat.div_le_div_left (Nat.le_succ m) (mem_Ioc.1 hm).1))
    have hS1 : (S m : ℝ) ≤ 1 := by exact_mod_cast (Sb m).2
    exact mul_le_mul_of_nonneg_right hS1 hdiff
  have htele : ∀ N : ℕ, ∑ m ∈ Ioc 0 N, (g m - g (m + 1)) = g 1 - g (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih]; ring
  calc ∑ m ∈ Ioc 0 n, (S m : ℝ) * (g m - g (m + 1))
      ≤ ∑ m ∈ Ioc 0 n, 1 * (g m - g (m + 1)) := sum_le_sum hstep
    _ = g 1 - g (n + 1) := by simp_rw [one_mul]; exact htele n
    _ = psi (n : ℝ) := by
      simp only [g, Nat.div_one, Nat.div_eq_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
        psi_zero, sub_zero]

lemma Pp (n : ℕ) (hn : 5 ≤ n) :
    psi (n : ℝ) - psi ((n / 6 : ℕ) : ℝ) ≤ E n := by
  rw [Ee]
  let g : ℕ → ℝ := fun m => psi ((n / m : ℕ) : ℝ)
  have hnonneg : ∀ m ∈ Ioc 0 n, 0 ≤ (S m : ℝ) * (g m - g (m + 1)) := by
    intro m hm
    have hdiff : 0 ≤ g m - g (m + 1) := sub_nonneg.2 (psi_mono (by
      exact_mod_cast Nat.div_le_div_left (Nat.le_succ m) (mem_Ioc.1 hm).1))
    have hS0 : (0 : ℝ) ≤ S m := by exact_mod_cast (Sb m).1
    exact mul_nonneg hS0 hdiff
  have hsub : Ioc 0 5 ⊆ Ioc 0 n := Ioc_subset_Ioc_right hn
  have h5 : ∑ m ∈ Ioc 0 5, (S m : ℝ) * (g m - g (m + 1)) = g 1 - g 6 := by
    have h1 : ∑ m ∈ Ioc 0 5, (S m : ℝ) * (g m - g (m + 1)) = ∑ m ∈ Ioc 0 5, (g m - g (m + 1)) := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Ioc] at hm
      have hSm : (S m : ℝ) = 1 := by exact_mod_cast Sl m hm.1 hm.2
      rw [hSm, one_mul]
    rw [h1]
    have hI : Ioc 0 5 = {1, 2, 3, 4, 5} := by decide
    rw [hI]
    simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, sum_singleton]
    ring
  calc psi (n : ℝ) - psi ((n / 6 : ℕ) : ℝ)
      = g 1 - g 6 := by simp [g]
    _ = ∑ m ∈ Ioc 0 5, (S m : ℝ) * (g m - g (m + 1)) := h5.symm
    _ ≤ ∑ m ∈ Ioc 0 n, (S m : ℝ) * (g m - g (m + 1)) := sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnonneg m hm)

/-! ### Section 2: Stirling-free bounds on `T n` and `E n` -/

lemma Tbnd (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ T n ∧ T n ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [T]
  | succ k hk ih =>
    have hT : T (k + 1) = T k + Real.log ((k + 1 : ℕ) : ℝ) := by
      unfold T
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [hT, Nat.cast_add, Nat.cast_one]
    constructor
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
      have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hk_pos.le
        have hsimp : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by field_simp; ring
        linarith
      linarith [ih.1]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hmul : ((k : ℝ) + 1) * (Real.log k - Real.log ((k : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hlog hk1_pos.le
        have hsimp : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      linarith [ih.2]

lemma Xb {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ (b * Real.log b - b) - (a * Real.log a - a) ∧
    (b * Real.log b - b) - (a * Real.log a - a) ≤ (b - a) * Real.log b := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  constructor
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
    have h1 : b * (Real.log a - Real.log b) ≤ a - b := by
      have := mul_le_mul_of_nonneg_left hlog hb_pos.le
      have hsimp : b * (a / b - 1) = a - b := by field_simp
      linarith
    have h2 : 0 ≤ (b - a) * Real.log a := mul_nonneg (sub_nonneg.2 hab) (Real.log_nonneg ha)
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
    have h1 : a * (Real.log b - Real.log a) ≤ b - a := by
      have := mul_le_mul_of_nonneg_left hlog ha_pos.le
      have hsimp : a * (b / a - 1) = b - a := by field_simp
      linarith
    linarith

lemma Tb (n d : ℕ) (hd : 1 ≤ d) (hnd : d ≤ n) :
    ((n : ℝ) / (d : ℝ)) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ) -
      Real.log ((n : ℝ) / (d : ℝ)) + 1 ≤ T (n / d) ∧
    T (n / d) ≤ ((n : ℝ) / (d : ℝ)) * Real.log ((n : ℝ) / (d : ℝ)) - (n : ℝ) / (d : ℝ) +
      Real.log ((n : ℝ) / (d : ℝ)) + 1 := by
  let m := n / d
  have hm1 : 1 ≤ m := Nat.div_pos hnd hd
  have hma : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hd_pos : (0 : ℝ) < d := by positivity
  have hmx : (m : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self n d
  have hxm1 : (n : ℝ) / (d : ℝ) - (m : ℝ) ≤ 1 := by
    have hlt : n < d * (m + 1) := by
      have hdm : d * m + n % d = n := Nat.div_add_mod n d
      have hmod := Nat.mod_lt n (by omega : 0 < d)
      nlinarith
    have hltR : (n : ℝ) < (d : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have hT := Tbnd m hm1
  have hdiff := Xb hma hmx
  have hlog_le : Real.log (m : ℝ) ≤ Real.log ((n : ℝ) / (d : ℝ)) :=
    Real.log_le_log (by linarith) hmx
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / (d : ℝ)) := Real.log_nonneg (le_trans hma hmx)
  have hprod : ((n : ℝ) / (d : ℝ) - (m : ℝ)) * Real.log ((n : ℝ) / (d : ℝ)) ≤
      Real.log ((n : ℝ) / (d : ℝ)) := by
    nlinarith
  constructor
  · linarith [hT.1, hdiff.2]
  · linarith [hT.2, hdiff.1]

noncomputable def A : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

lemma Lf : (1609437 / 1000000 : ℝ) < Real.log 5 ∧ Real.log 5 < (1609438 / 1000000 : ℝ) := by
  have h := Real.log_five_near_10
  rw [abs_sub_le_iff] at h
  constructor <;> linarith

lemma Ab : (921 / 1000 : ℝ) ≤ A ∧ A ≤ (922 / 1000 : ℝ) := by
  unfold A
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5 := Lf
  constructor <;> linarith

lemma Eb (n : ℕ) (hn : 30 ≤ n) :
    A * (n : ℝ) - 5 * Real.log n - 1 ≤ E n ∧
    E n ≤ A * (n : ℝ) + 5 * Real.log n := by
  have h1 := Tbnd n (by omega)
  have h2 := Tb n 2 (by norm_num) (by omega)
  have h3 := Tb n 3 (by norm_num) (by omega)
  have h5 := Tb n 5 (by norm_num) (by omega)
  have h30 := Tb n 30 (by norm_num) (by omega)
  norm_num at h2 h3 h5 h30
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hmain : (n : ℝ) * Real.log n - n -
      (((n : ℝ) / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2) -
      (((n : ℝ) / 3) * Real.log ((n : ℝ) / 3) - (n : ℝ) / 3) -
      (((n : ℝ) / 5) * Real.log ((n : ℝ) / 5) - (n : ℝ) / 5) +
      (((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30) = A * (n : ℝ) := by
    rw [Real.log_div hn_pos.ne' (by norm_num), Real.log_div hn_pos.ne' (by norm_num),
      Real.log_div hn_pos.ne' (by norm_num), Real.log_div hn_pos.ne' (by norm_num), hlog30]
    unfold A
    ring
  have hl2 : Real.log ((n : ℝ) / 2) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith)
  have hl3 : Real.log ((n : ℝ) / 3) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith)
  have hl5 : Real.log ((n : ℝ) / 5) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith)
  have hl30 : Real.log ((n : ℝ) / 30) ≤ Real.log n := Real.log_le_log (by positivity) (by linarith)
  unfold E
  constructor <;> linarith

/-! ### Section 3: Linear upper bound on `psi`, Nagura's `(x, 4x/3]` theorem, and 37-prime ladder -/

lemma Ln {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / 1000 + 6 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 1000))
  rw [Real.log_div hx.ne' (by norm_num)] at h
  have h1000 : Real.log (1000 : ℝ) = 3 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (1000 : ℝ) = (2 : ℝ) ^ 3 * (5 : ℝ) ^ 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have h2u := Real.log_two_lt_d9
  have h5u := Lf.2
  linarith

lemma psi_le_linear (n : ℕ) :
    psi (n : ℝ) ≤ (57 / 50 : ℝ) * (n : ℝ) + 920 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 1350
    · by_cases hn0 : n = 0
      · subst hn0; simp [psi_zero]
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        have hth : theta (n : ℝ) ≤ Real.log 4 * n :=
          theta_le_log4_mul_x (by positivity)
        have hdiff : psi (n : ℝ) - theta (n : ℝ) ≤ 2 * √(n : ℝ) * Real.log n :=
          psi_sub_theta_le hn1
        have hlog4 : Real.log (4 : ℝ) < 139 / 100 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
          have := Real.log_two_lt_d9
          norm_num at *; linarith
        have hnR : (n : ℝ) ≤ 1350 := by exact_mod_cast (le_of_lt hn)
        have hsqrt : √(n : ℝ) ≤ 37 := by
          rw [Real.sqrt_le_iff]; constructor <;> linarith
        have hlogn : Real.log (n : ℝ) ≤ 735 / 100 := by
          have := Ln (by linarith : (0 : ℝ) < n)
          linarith
        have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
        have h2sl : 2 * √(n : ℝ) * Real.log (n : ℝ) ≤ 2 * 37 * (735 / 100) := by nlinarith
        nlinarith
    · push Not at hn
      have hE_ge := Pp n (by omega)
      have hE_le := (Eb n (by omega)).2
      have hA_le := Ab.2
      have hlt : n / 6 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih (n / 6) hlt
      have hdiv6 : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
        exact_mod_cast Nat.div_mul_le_self n 6
      have hlogn := Ln (by positivity : (0 : ℝ) < n)
      have hnR : (1350 : ℝ) ≤ n := by exact_mod_cast hn
      have hAn : A * (n : ℝ) ≤ (922 / 1000 : ℝ) * (n : ℝ) := by nlinarith
      linarith

lemma Exl (x : ℕ) (hx : 146000 ≤ x) :
    ∃ p, p.Prime ∧ x < p ∧ 3 * p ≤ 4 * x := by
  let m : ℕ := (4 * x) / 3
  have hm_lo : 194666 ≤ m := by omega
  have h3m : 3 * m ≤ 4 * x := Nat.mul_div_le (4 * x) 3
  have hx_le : (x : ℝ) ≤ (3 / 4 : ℝ) * ((m : ℝ) + 1) := by
    have : 4 * x ≤ 3 * (m + 1) := by omega
    have hR : (4 : ℝ) * x ≤ 3 * ((m : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hm_ge30 : 30 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hth_x : theta (x : ℝ) ≤ (57 / 50 : ℝ) * x + 920 :=
    le_trans (theta_le_psi _) (psi_le_linear x)
  have hpsi_m : A * m - 5 * Real.log m - 1 ≤ psi (m : ℝ) :=
    le_trans (Eb m hm_ge30).1 (E_le_psi m)
  have hdiff_m : psi (m : ℝ) - theta (m : ℝ) ≤ 2 * √(m : ℝ) * Real.log m :=
    psi_sub_theta_le hm1
  let s : ℝ := √(√(m : ℝ))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = √(m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = (m : ℝ) := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (√(m : ℝ)) ^ 2 := by rw [hs2]
      _ = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hs21 : (21 : ℝ) ≤ s := by
    have h21_4 : (21 : ℝ) ^ 4 ≤ (m : ℝ) := by
      have : (194481 : ℝ) ≤ m := by exact_mod_cast (show 194481 ≤ m by omega)
      linarith
    have h441 : (441 : ℝ) ≤ √(m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hm_pos.le]; linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
  have hs_pos : 0 < s := by linarith
  have hlogm : Real.log (m : ℝ) ≤ s / 4 + 712 / 100 := by
    have hlog4 : Real.log (m : ℝ) = 4 * Real.log s := by
      rw [← hs4, Real.log_pow]; norm_num
    have ht := Real.log_le_sub_one_of_pos (div_pos hs_pos (by norm_num : (0 : ℝ) < 16))
    rw [Real.log_div hs_pos.ne' (by norm_num)] at ht
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
    have h2u := Real.log_two_lt_d9
    linarith
  have hA_lo := Ab.1
  have hth_lt : theta (x : ℝ) < theta (m : ℝ) := by
    let t : ℝ := s - 21
    have ht0 : 0 ≤ t := sub_nonneg.2 hs21
    have hs_eq : s = t + 21 := by ring
    have hpoly : 0 < (66 / 1000 : ℝ) * s ^ 4 - (1 / 2 : ℝ) * s ^ 3 -
        (1424 / 100 : ℝ) * s ^ 2 - (5 / 4 : ℝ) * s - 958 := by
      rw [hs_eq]
      have hexp : (66 / 1000 : ℝ) * (t + 21) ^ 4 - (1 / 2 : ℝ) * (t + 21) ^ 3 -
          (1424 / 100 : ℝ) * (t + 21) ^ 2 - (5 / 4 : ℝ) * (t + 21) - 958 =
          (33 / 500 : ℝ) * t ^ 4 + (1261 / 250 : ℝ) * t ^ 3 +
          (16112 / 125 : ℝ) * t ^ 2 + (592037 / 500 : ℝ) * t + 235289 / 250 := by ring
      rw [hexp]
      positivity
    have h2sl : 2 * √(m : ℝ) * Real.log m ≤ 2 * s ^ 2 * (s / 4 + 712 / 100) := by
      rw [← hs2]
      exact mul_le_mul_of_nonneg_left hlogm (by positivity)
    have hAm : (921 / 1000 : ℝ) * s ^ 4 ≤ A * (m : ℝ) := by
      rw [hs4]; nlinarith
    have hx_s : (x : ℝ) ≤ (3 / 4 : ℝ) * (s ^ 4 + 1) := by
      rw [hs4]; exact hx_le
    linarith
  by_contra hno
  push Not at hno
  have hfilt : (Ioc 0 m).filter Nat.Prime = (Ioc 0 x).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hp0, hpm⟩, hpr⟩
      refine ⟨⟨hp0, ?_⟩, hpr⟩
      by_contra hgt
      push Not at hgt
      have := hno p hpr hgt
      omega
    · rintro ⟨⟨hp0, hpx⟩, hpr⟩
      exact ⟨⟨hp0, by omega⟩, hpr⟩
  have heq : theta (m : ℝ) = theta (x : ℝ) := by
    simp only [theta, Nat.floor_natCast, hfilt]
  linarith

lemma L {a b : ℕ} (hb : b.Prime) (h3 : 3 * b ≤ 4 * a)
    (hrest : ∀ x, b ≤ x → x < 146000 → ∃ p, p.Prime ∧ x < p ∧ 3 * p ≤ 4 * x)
    (x : ℕ) (ha : a ≤ x) (hhi : x < 146000) :
    ∃ p, p.Prime ∧ x < p ∧ 3 * p ≤ 4 * x := by
  by_cases hxb : x < b
  · exact ⟨b, hb, hxb, by omega⟩
  · exact hrest x (by omega) hhi

lemma Ex (x : ℕ) (hx : 9 ≤ x) :
    ∃ p, p.Prime ∧ x < p ∧ 3 * p ≤ 4 * x := by
  by_cases hbig : 146000 ≤ x
  · exact Exl x hbig
  · push Not at hbig
    revert x hx hbig
    refine L (b := 11) (by norm_num) (by omega) ?_
    refine L (b := 13) (by norm_num) (by omega) ?_
    refine L (b := 17) (by norm_num) (by omega) ?_
    refine L (b := 19) (by norm_num) (by omega) ?_
    refine L (b := 23) (by norm_num) (by omega) ?_
    refine L (b := 29) (by norm_num) (by omega) ?_
    refine L (b := 37) (by norm_num) (by omega) ?_
    refine L (b := 47) (by norm_num) (by omega) ?_
    refine L (b := 61) (by norm_num) (by omega) ?_
    refine L (b := 79) (by norm_num) (by omega) ?_
    refine L (b := 103) (by norm_num) (by omega) ?_
    refine L (b := 137) (by norm_num) (by omega) ?_
    refine L (b := 181) (by norm_num) (by omega) ?_
    refine L (b := 241) (by norm_num) (by omega) ?_
    refine L (b := 317) (by norm_num) (by omega) ?_
    refine L (b := 421) (by norm_num) (by omega) ?_
    refine L (b := 557) (by norm_num) (by omega) ?_
    refine L (b := 739) (by norm_num) (by omega) ?_
    refine L (b := 983) (by norm_num) (by omega) ?_
    refine L (b := 1307) (by norm_num) (by omega) ?_
    refine L (b := 1741) (by norm_num) (by omega) ?_
    refine L (b := 2311) (by norm_num) (by omega) ?_
    refine L (b := 3079) (by norm_num) (by omega) ?_
    refine L (b := 4099) (by norm_num) (by omega) ?_
    refine L (b := 5449) (by norm_num) (by omega) ?_
    refine L (b := 7253) (by norm_num) (by omega) ?_
    refine L (b := 9661) (by norm_num) (by omega) ?_
    refine L (b := 12853) (by norm_num) (by omega) ?_
    refine L (b := 17137) (by norm_num) (by omega) ?_
    refine L (b := 22817) (by norm_num) (by omega) ?_
    refine L (b := 30403) (by norm_num) (by omega) ?_
    refine L (b := 40531) (by norm_num) (by omega) ?_
    refine L (b := 54037) (by norm_num) (by omega) ?_
    refine L (b := 72047) (by norm_num) (by omega) ?_
    refine L (b := 96059) (by norm_num) (by omega) ?_
    refine L (b := 128053) (by norm_num) (by omega) ?_
    refine L (b := 170711) (by norm_num) (by omega) ?_
    intro x hlo hhi
    omega

/-! ### Section 4: Small primes and proof of `OMA.S_oeis_a207409.main` -/

lemma npe {i q : ℕ} (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) :
    nth Nat.Prime i = q := by
  rw [← hc]
  exact nth_count hq

lemma p5 : nth Nat.Prime 5 = 13 := npe (by norm_num) (by decide)
lemma p6 : nth Nat.Prime 6 = 17 := npe (by norm_num) (by decide)
lemma p7 : nth Nat.Prime 7 = 19 := npe (by norm_num) (by decide)
lemma p8 : nth Nat.Prime 8 = 23 := npe (by norm_num) (by decide)
lemma p9 : nth Nat.Prime 9 = 29 := npe (by norm_num) (by decide)

lemma m1 {p q : ℕ} (h1 : q < p) (h2 : p < 2 * q) : p % q = p - q := by
  have hdiv : p / q = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have h := Nat.div_add_mod p q
  rw [hdiv] at h
  omega

lemma m2 {p q : ℕ} (h1 : 2 * q < p) (h2 : p < 3 * q) :
    p % q = p - 2 * q := by
  have hdiv : p / q = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have h := Nat.div_add_mod p q
  rw [hdiv] at h
  omega

theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    ∃ k ∈ Ico 1 n,
      (∀ j ∈ Ico 1 n, j ≠ k → OMA.S_oeis_a207409.entry n j < OMA.S_oeis_a207409.entry n k) ∧
      (2 < n → 1 < k ∧ Odd (OMA.S_oeis_a207409.entry n (k - 1))) := by
  intro n hn
  by_cases hsmall : n ≤ 9
  · interval_cases n
    · refine ⟨1, by simp, fun j hj hne => by simp at hj; omega, fun h => by omega⟩
    · refine ⟨2, by simp, fun j hj hne => ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rcases mem_Ico.1 hj with ⟨hj1, hj2⟩
        have : j = 1 := by omega
        subst this
        simp [OMA.S_oeis_a207409.entry]
      · simp [OMA.S_oeis_a207409.entry]
    · refine ⟨3, by simp, fun j hj hne => ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rcases mem_Ico.1 hj with ⟨hj1, hj2⟩
        interval_cases j <;> simp_all [OMA.S_oeis_a207409.entry]
      · simp [OMA.S_oeis_a207409.entry]
    · refine ⟨4, by simp, fun j hj hne => ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rcases mem_Ico.1 hj with ⟨hj1, hj2⟩
        interval_cases j <;> simp_all [OMA.S_oeis_a207409.entry]
      · simp [OMA.S_oeis_a207409.entry]
    · refine ⟨4, by simp, fun j hj hne => ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rcases mem_Ico.1 hj with ⟨hj1, hj2⟩
        interval_cases j <;> simp_all [OMA.S_oeis_a207409.entry, p5]
      · simp [OMA.S_oeis_a207409.entry, p5]; decide
    · refine ⟨5, by simp, fun j hj hne => ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rcases mem_Ico.1 hj with ⟨hj1, hj2⟩
        interval_cases j <;> simp_all [OMA.S_oeis_a207409.entry, p5, p6]
      · simp [OMA.S_oeis_a207409.entry, p6]; decide
    · refine ⟨5, by simp, fun j hj hne => ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rcases mem_Ico.1 hj with ⟨hj1, hj2⟩
        interval_cases j <;> simp_all [OMA.S_oeis_a207409.entry, p5, p6, p7]
      · simp [OMA.S_oeis_a207409.entry, p7]; decide
    · refine ⟨6, by simp, fun j hj hne => ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rcases mem_Ico.1 hj with ⟨hj1, hj2⟩
        interval_cases j <;> simp_all [OMA.S_oeis_a207409.entry, p5, p6, p7, p8]
      · simp [OMA.S_oeis_a207409.entry, p8]
  · push Not at hsmall
    let p := nth Nat.Prime (n - 1)
    have hp_prime : p.Prime := prime_nth_prime (n - 1)
    have hstrict : StrictMono (nth Nat.Prime) := nth_strictMono infinite_setOfPred_prime
    have hp29 : 29 ≤ p := by
      have : nth Nat.Prime 9 ≤ nth Nat.Prime (n - 1) := hstrict.monotone (by omega)
      rwa [p9] at this
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    rcases Ex (p / 2) (by omega) with ⟨q1, hq1_pr, hq1_lo, hq1_hi⟩
    rcases Ex (p / 3) (by omega) with ⟨q2, hq2_pr, hq2_lo, hq2_hi⟩
    have hq1_3lt : 3 * q1 < 2 * p := by
      have hle : 3 * q1 ≤ 2 * p := by omega
      have hne : 3 * q1 ≠ 2 * p := by
        intro heq
        have h3dvd : 3 ∣ 2 * p := ⟨q1, by omega⟩
        have h3p : 3 ∣ p := (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).1 h3dvd |>.resolve_left (by norm_num)
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp_prime).1 h3p
        omega
      omega
    have hq1_lt_p : q1 < p := by omega
    have hq2_2lt : 2 * q2 < p := by omega
    have hq2_3gt : p < 3 * q2 := by omega
    have hidx_of_prime : ∀ {q : ℕ}, q.Prime → q < p →
        ∃ j ∈ Ico 1 n, nth Nat.Prime (j - 1) = q := by
      intro q hq hqp
      let i := Nat.count Nat.Prime q
      have hnth : nth Nat.Prime i = q := nth_count hq
      have hi_lt : i < n - 1 := by
        by_contra hge
        push Not at hge
        have := hstrict.monotone hge
        rw [hnth] at this
        omega
      refine ⟨i + 1, ?_, ?_⟩
      · simp only [mem_Ico]; omega
      · simpa using hnth
    rcases hidx_of_prime hq1_pr hq1_lt_p with ⟨j1, hj1_mem, hj1_eq⟩
    rcases hidx_of_prime hq2_pr (by omega) with ⟨j2, hj2_mem, hj2_eq⟩
    let Sset := (Ico 1 n).filter fun j => p / 2 < nth Nat.Prime (j - 1)
    have hS_ne : Sset.Nonempty := ⟨j1, mem_filter.2 ⟨hj1_mem, by rw [hj1_eq]; exact hq1_lo⟩⟩
    let k := Sset.min' hS_ne
    have hk_S : k ∈ Sset := min'_mem Sset hS_ne
    have hk_mem : k ∈ Ico 1 n := (mem_filter.1 hk_S).1
    have hpk_lo : p / 2 < nth Nat.Prime (k - 1) := (mem_filter.1 hk_S).2
    have hk_le_j1 : k ≤ j1 := min'_le Sset j1 (mem_filter.2 ⟨hj1_mem, by rw [hj1_eq]; exact hq1_lo⟩)
    have hpk_le_q1 : nth Nat.Prime (k - 1) ≤ q1 := by
      rw [← hj1_eq]
      exact hstrict.monotone (by omega)
    have hpk_lt_p : nth Nat.Prime (k - 1) < p := lt_of_le_of_lt hpk_le_q1 hq1_lt_p
    have hpk_2gt : p < 2 * nth Nat.Prime (k - 1) := by omega
    have hentry_k : OMA.S_oeis_a207409.entry n k = p - nth Nat.Prime (k - 1) :=
      m1 hpk_lt_p hpk_2gt
    have h3ek : p < 3 * OMA.S_oeis_a207409.entry n k := by
      rw [hentry_k]; omega
    refine ⟨k, hk_mem, ?_, ?_⟩
    · intro j hj hne
      simp only [mem_Ico] at hj hk_mem
      by_cases hjk : k < j
      · have hpk_lt_pj : nth Nat.Prime (k - 1) < nth Nat.Prime (j - 1) := hstrict (by omega)
        have hpj_lt_p : nth Nat.Prime (j - 1) < p := hstrict (by omega)
        have hpj_2gt : p < 2 * nth Nat.Prime (j - 1) := by omega
        rw [OMA.S_oeis_a207409.entry, m1 hpj_lt_p hpj_2gt, hentry_k]
        omega
      · have hj_lt_k : j < k := by omega
        have hpj_le : nth Nat.Prime (j - 1) ≤ p / 2 := by
          by_contra hgt
          push Not at hgt
          have hjS : j ∈ Sset := mem_filter.2 ⟨mem_Ico.2 hj, hgt⟩
          have := min'_le Sset j hjS
          omega
        have hpj_2lt : 2 * nth Nat.Prime (j - 1) < p := by
          rcases hp_odd with ⟨r, hr⟩
          omega
        by_cases h3j : 3 * nth Nat.Prime (j - 1) ≤ p
        · have hmod : OMA.S_oeis_a207409.entry n j < nth Nat.Prime (j - 1) :=
            Nat.mod_lt p (prime_nth_prime (j - 1)).pos
          omega
        · push Not at h3j
          have hmod : OMA.S_oeis_a207409.entry n j = p - 2 * nth Nat.Prime (j - 1) :=
            m2 hpj_2lt h3j
          omega
    · intro _
      have hj2_lt_k : j2 < k := by
        by_contra hge
        push Not at hge
        have : nth Nat.Prime (k - 1) ≤ nth Nat.Prime (j2 - 1) := hstrict.monotone (by omega)
        rw [hj2_eq] at this
        omega
      simp only [mem_Ico] at hj2_mem hk_mem
      have hk1 : 1 < k := by omega
      refine ⟨hk1, ?_⟩
      have hkm1_ge : q2 ≤ nth Nat.Prime (k - 1 - 1) := by
        rw [← hj2_eq]
        exact hstrict.monotone (by omega)
      have hkm1_le : nth Nat.Prime (k - 1 - 1) ≤ p / 2 := by
        by_contra hgt
        push Not at hgt
        have hmemS : k - 1 ∈ Sset := mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hgt⟩
        have := min'_le Sset (k - 1) hmemS
        omega
      have h2lt : 2 * nth Nat.Prime (k - 1 - 1) < p := by
        rcases hp_odd with ⟨r, hr⟩
        omega
      have h3gt : p < 3 * nth Nat.Prime (k - 1 - 1) := by omega
      have hmod : OMA.S_oeis_a207409.entry n (k - 1) = p - 2 * nth Nat.Prime (k - 1 - 1) :=
        m2 h2lt h3gt
      rw [hmod]
      rcases hp_odd with ⟨r, hr⟩
      refine ⟨r - nth Nat.Prime (k - 1 - 1), ?_⟩
      omega

end A207409Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a207409.main :=
  A207409Proof.main_proof
