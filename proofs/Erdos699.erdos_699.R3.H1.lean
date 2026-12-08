import OMAReductions.R_Erdos699_erdos_699_R3
import Mathlib

-- Step Erdos699.erdos_699.R3.H1: hypothesis H1 of reduction Erdos699.erdos_699.R3
-- Credit: built directly on @goldjoshua81-dev (reductions/Erdos699.erdos_699.R3.lean),
-- @TheLittleOne1234 (Chebyshev-weight machinery, proofs/OeisA110835.conjecture.R2.H1.lean),
-- @witeg4 (midpoint inequality), @rickmanelius, @marcusbuffett, Paul Lee, and MaxDKaos.

/-!
# Erdős Problem 699, band `3 i < j ≤ 4 i`

Proves `OMA.R_Erdos699_erdos_699_R3.H1`: for all `1 ≤ i`, `3 i < j ≤ 4 i`, `j ≤ n / 2`, there is
a prime `p ≥ i` dividing `Nat.gcd (n.choose i) (n.choose j)`.

Structure (extending `reductions/Erdos699.erdos_699.R3.lean` from `j ≤ 3 i` to `3 i < j ≤ 4 i`):
* `i < 4000`: kernel-checked sparse prime chain to `769,999` (`fin4`) plus a decided witness table
  for `i ≤ 33` (`n ≤ 1625`, 15 witness primes up to `61`).
* `4000 ≤ i < 600,000`:
  - `n ≤ 16 i`: a kernel-checked 11-smooth Lucas prime chain of 105 primes with ratio `16 / 15`
    covering `[20,000, 9,391,537]`, giving a prime in `(n - i, n]` (`window`).
  - `n > 16 i`: the midpoint inequality, `gcd ≤ primorial(i) · n^{π(√n+1)}`,
    `E699N3.log_primorial_le`, and `7 π(x) ≤ 2 x` are incompatible (`tail16`).
* `i ≥ 600,000`:
  - `n ≤ 11 i`: a prime in `(x, 11 x / 10]` for every `x ≥ 3,000,000` (`nagura11`), combining a
    143-prime 7-smooth Lucas chain up to `2^40` with the explicit Chebyshev bounds
    `0.950833 N - 339 √N ≤ ψ N ≤ 1.044304 N + 539 √N` (`E699H1N`, adapted verbatim from
    `reductions/Erdos699.erdos_699.R3.lean`).
  - `n > 11 i`: a compact 10-term weight system on divisors of `210` giving
    `log (primorial i) ≤ 1.073967 i + 10 (log i + 1)^2` (`psi_cheb210`), combined with the
    midpoint inequality and `gcd_cap4` (`tail11`).
-/

/-! ### Explicit Chebyshev bounds (adapted from `reductions/Erdos699.erdos_699.R3.lean`) -/
section
/-! Chebyshev-weight machinery adapted from TheLittleOne1234's proof OeisA110835.conjecture.R2.H1 (open-math-agents main). -/
open Real Finset ArithmeticFunction

namespace E699H1N

/-- `T N = log N!`. -/
private noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
private noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
private def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
private noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

end E699H1N

namespace E699H1N

/-- `g y = y log y - y`. -/
private noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
private noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end E699H1N

namespace E699H1N

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push_neg at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

end E699H1N

namespace E699H1N

end E699H1N

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace E699H1N

/-- A weight system: a list of pairs `(d, c)`, meaning `∑ c ⌊t/d⌋`. -/
private abbrev Weights := List (ℕ × ℤ)

private def fW : Weights → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW W k

private noncomputable def CW : Weights → ℕ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * T (N / p.1) + CW W N

theorem CW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℕ) :
    CW W N = ∑ n ∈ Ioc 0 N, Λ n * (fW W (N / n) : ℝ) := by
  induction W with
  | nil => simp [CW, fW]
  | cons p W ih =>
    rw [CW, ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), T_div N p.1 (hW p (by simp)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- Runs: a list of triples `(α, β, w)`, meaning `w · 1[α ≤ t < β]`. -/
private abbrev Runs := List (ℕ × ℕ × ℕ)

private def hR : Runs → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR R k

private noncomputable def SR : Runs → ℕ → ℝ
  | [], _ => 0
  | r :: R, N => (r.2.2 : ℝ) * (S (N / r.1) - S (N / r.2.1)) + SR R N

theorem run_sum (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S (N / α) - S (N / β) := by
  rw [S_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
    · rintro ⟨hlo, hhi⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hnN : n ≤ N := hhi.trans (Nat.div_le_self N α)
      refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn0).mpr
          (by have := (Nat.le_div_iff_mul_le (by omega)).mp hhi; linarith)
      · exact (Nat.div_lt_iff_lt_mul hn0).mpr
          (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlo; linarith)

theorem SR_eq (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n * (hR R (N / n) : ℝ) = SR R N := by
  induction R with
  | nil => simp [hR, SR]
  | cons r R ih =>
    have hr := hR1 r (by simp)
    rw [SR, ← ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq)),
      ← run_sum r.1 r.2.1 N hr.1 hr.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hR, Int.cast_add]
    split_ifs <;> push_cast <;> ring

/-- Lower-bound structure: if `fW + hR ≤ Q` pointwise, then `CW + SR ≤ Q ψ`. -/
theorem lower_struct (W : Weights) (R : Runs) (Q : ℕ) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q) (N : ℕ) :
    CW W N + SR R N ≤ Q * S N := by
  rw [CW_eq W hW, ← SR_eq R hR1, ← Finset.sum_add_distrib, S, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (fW W (N / n) : ℝ) + (hR R (N / n) : ℝ) ≤ Q := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-- Upper-bound structure: if `hR ≤ fW` pointwise, then `SR ≤ CW`. -/
theorem upper_struct (W : Weights) (R : Runs) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR R k ≤ fW W k) (N : ℕ) :
    SR R N ≤ CW W N := by
  rw [CW_eq W hW, ← SR_eq R hR1]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (hR R (N / n) : ℝ) ≤ (fW W (N / n) : ℝ) := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-! ### Periodicity: pointwise conditions from finitely many checks -/

theorem fW_add (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (k : ℕ) :
    fW W (P + k) = fW W P + fW W k := by
  induction W with
  | nil => simp [fW]
  | cons p W ih =>
    simp only [fW]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      Nat.add_div_of_dvd_right (hP p (by simp))]
    push_cast; ring

theorem fW_periodic (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0) (k : ℕ) :
    fW W k = fW W (k % P) := by
  have key : ∀ q r, fW W (P * q + r) = fW W r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show P * (q + 1) + r = P + (P * q + r) by ring, fW_add W P hP, h0, zero_add, ih]
  conv_lhs => rw [← Nat.div_add_mod k P]
  exact key _ _

theorem hR_eq_zero (R : Runs) (B : ℕ) (hB : ∀ r ∈ R, r.2.1 ≤ B) (k : ℕ) (hk : B ≤ k) :
    hR R k = 0 := by
  induction R with
  | nil => simp [hR]
  | cons r R ih =>
    simp only [hR]
    rw [ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))]
    have := hB r (by simp)
    rw [if_neg (by omega)]; simp

/-- Lower pointwise condition from a finite certificate. -/
theorem lower_pt (W : Weights) (R : Runs) (Q P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0)
    (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → fW W k + hR R k ≤ Q)
    (hper : ∀ k < P, fW W k ≤ Q) : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, add_zero, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

/-- Upper pointwise condition from a finite certificate. -/
theorem upper_pt (W : Weights) (R : Runs) (P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → hR R k ≤ fW W k)
    (hper : ∀ k < P, 0 ≤ fW W k) : ∀ k, 1 ≤ k → hR R k ≤ fW W k := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

end E699H1N

namespace E699H1N

private noncomputable def gW : Weights → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g (N / p.1) + gW W N

private noncomputable def meanW : Weights → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW W

private noncomputable def KW : Weights → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW W

private noncomputable def absW : Weights → ℝ
  | [] => 0
  | p :: W => |(p.2 : ℝ)| + absW W

theorem gW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℝ) (hN : 0 < N) :
    gW W N = N * (Real.log N - 1) * meanW W + N * KW W := by
  induction W with
  | nil => simp [gW, meanW, KW]
  | cons p W ih =>
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    simp only [gW, meanW, KW]
    rw [ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), g, Real.log_div hN.ne' hd.ne']
    field_simp
    ring

theorem CW_ge (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    gW W N - absW W * (Real.log N + 1) ≤ CW W N := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem CW_le (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    CW W N ≤ gW W N + absW W * (Real.log N + 1) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem meanW_mul (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (hW : ∀ p ∈ W, 0 < p.1) :
    (P : ℝ) * meanW W = fW W P := by
  induction W with
  | nil => simp [meanW, fW]
  | cons p W ih =>
    simp only [meanW, fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
      (fun q hq => hW q (List.mem_cons_of_mem _ hq)),
      Nat.cast_div (hP p (by simp)) (by exact_mod_cast (hW p (by simp)).ne')]
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    field_simp

/-- With mean zero (`fW W P = 0`), the weighted sum is `K_W · N` up to `O(log N)`. -/
theorem CW_bounds (W : Weights) (P : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (h0 : fW W P = 0) (N : ℕ) (hN : 1 ≤ N) :
    KW W * N - absW W * (Real.log N + 1) ≤ CW W N ∧
    CW W N ≤ KW W * N + absW W * (Real.log N + 1) := by
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hm : meanW W = 0 := by
    have := meanW_mul W P hP hW0
    rw [h0] at this
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
    simpa [hP'] using this
  have hg := gW_eq W hW0 N (by exact_mod_cast hN)
  rw [hm] at hg
  have a := CW_ge W hW N hN
  have b := CW_le W hW N hN
  constructor <;> nlinarith

end E699H1N

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace E699H1N

theorem log_le_sqrt' (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 7359 / 10000 * Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have he : (271813 / 100000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hs hepos)
  rw [Real.log_div hs.ne' hepos.ne', Real.log_exp] at h
  have h2 : Real.sqrt N / Real.exp 1 ≤ Real.sqrt N / (271813 / 100000) :=
    div_le_div_of_nonneg_left hs.le (by norm_num) he
  have h3 : Real.log (Real.sqrt N) ≤ Real.sqrt N / (271813 / 100000) := by linarith
  have h4 : Real.log N = 2 * Real.log (Real.sqrt N) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]; push_cast; ring
  rw [h4]; linarith

theorem log_pow_ratio (p a b : ℕ) (hp : 0 < p) :
    1 - (2 : ℝ) ^ b / (p : ℝ) ^ a ≤ a * Real.log p - b * Real.log 2 ∧
    a * Real.log p - b * Real.log 2 ≤ (p : ℝ) ^ a / 2 ^ b - 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : (0 : ℝ) < (p : ℝ) ^ a / 2 ^ b := by positivity
  have hl : Real.log ((p : ℝ) ^ a / 2 ^ b) = a * Real.log p - b * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hr
    rw [hl, inv_div] at this; exact this
  · have := Real.log_le_sub_one_of_pos hr
    rw [hl] at this; exact this

theorem log3_lo : (1098612247 : ℝ) / 1000000000 ≤ Real.log 3 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log3_hi : Real.log 3 ≤ (1098612331 : ℝ) / 1000000000 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log5_lo : (201179719 : ℝ) / 125000000 ≤ Real.log 5 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log5_hi : Real.log 5 ≤ (201179759 : ℝ) / 125000000 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log7_lo : (389181887 : ℝ) / 200000000 ≤ Real.log 7 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log7_hi : Real.log 7 ≤ (97295543 : ℝ) / 50000000 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log2_lo' : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_hi' : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

theorem log_6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_10 : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_14 : Real.log 14 = Real.log 2 + Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_21 : Real.log 21 = Real.log 3 + Real.log 7 := by
  rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_35 : Real.log 35 = Real.log 5 + Real.log 7 := by
  rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
  rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
  rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

end E699H1N

namespace E699H1N

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end E699H1N

namespace E699H1N

/-- Generic prime chain with ratio `u / v`. -/
private def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

theorem chainR_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

end E699H1N

namespace E699H1N

/-! ## Generic bootstrap rounds (Grok Bot) -/

private def LB (L e : ℝ) : Prop := ∀ N : ℕ, L * N - e * Real.sqrt N ≤ S N
private def UB (U e : ℝ) : Prop := ∀ N : ℕ, S N ≤ U * N + e * Real.sqrt N

private def rt (a : ℕ) : ℕ := Nat.sqrt (a * 1000000)
private noncomputable def rr (a : ℕ) : ℝ := 1000 / (rt a : ℝ)

theorem rt_pos (a : ℕ) (ha : 1 ≤ a) : 0 < rt a := by
  unfold rt
  exact Nat.sqrt_pos.2 (by omega)

theorem rr_nonneg (a : ℕ) : 0 ≤ rr a := by unfold rr; positivity

theorem sqrt_div_le (N a : ℕ) (ha : 1 ≤ a) :
    Real.sqrt ((N / a : ℕ) : ℝ) ≤ rr a * Real.sqrt N := by
  apply sqrt_le_mul _ _ _ (rr_nonneg a)
  have h1 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := floor_le N a
  have hrt : rt a * rt a ≤ a * 1000000 := Nat.sqrt_le (a * 1000000)
  have hrt0 : (0 : ℝ) < rt a := by exact_mod_cast rt_pos a ha
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hrtR : (rt a : ℝ) * rt a ≤ a * 1000000 := by exact_mod_cast hrt
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (N : ℝ) / a ≤ rr a ^ 2 * N := by
    unfold rr
    rw [div_le_iff₀ ha0]
    rw [show ((1000 : ℝ) / (rt a : ℝ)) ^ 2 * N * a = (1000000 * a) * N / ((rt a) * (rt a)) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private noncomputable def gainR (L U : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L / r.1 - U / r.2.1) + gainR L U R

private noncomputable def errR (L eL eU : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L + eL * rr r.1 + eU * rr r.2.1) + errR L eL eU R

theorem SR_ge (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) {L U eL eU : ℝ}
    (hL0 : 0 ≤ L) (hU0 : 0 ≤ U) (heL : 0 ≤ eL) (heU : 0 ≤ eU)
    (hLB : LB L eL) (hUB : UB U eU) (N : ℕ) (hN : 1 ≤ N) :
    gainR L U R * N - errR L eL eU R * Real.sqrt N ≤ SR R N := by
  induction R with
  | nil => simp [gainR, errR, SR]
  | cons r R ih =>
    have ih' := ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq))
    have hr := hR1 r (by simp)
    simp only [gainR, errR, SR]
    have ha := hLB (N / r.1)
    have hb := hUB (N / r.2.1)
    have g1 := cast_div_gt N r.1
    have f2 := floor_le N r.2.1
    have q1 := sqrt_div_le N r.1 hr.1
    have q2 := sqrt_div_le N r.2.1 (le_trans hr.1 hr.2)
    have hs1 := one_le_sqrt_nat N hN
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    have hw : (0 : ℝ) ≤ r.2.2 := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) < r.1 := by exact_mod_cast hr.1
    have hb0 : (0 : ℝ) < r.2.1 := by exact_mod_cast (le_trans hr.1 hr.2)
    have e1 : L * ((N : ℝ) / r.1) - L ≤ L * ((N / r.1 : ℕ) : ℝ) := by nlinarith
    have e2 : U * ((N / r.2.1 : ℕ) : ℝ) ≤ U * ((N : ℝ) / r.2.1) := mul_le_mul_of_nonneg_left f2 hU0
    have e3 : eL * Real.sqrt ((N / r.1 : ℕ) : ℝ) ≤ eL * (rr r.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q1 heL
    have e4 : eU * Real.sqrt ((N / r.2.1 : ℕ) : ℝ) ≤ eU * (rr r.2.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q2 heU
    have e5 : L ≤ L * Real.sqrt N := by nlinarith
    have key : (L / r.1 - U / r.2.1) * N - (L + eL * rr r.1 + eU * rr r.2.1) * Real.sqrt N ≤
        S (N / r.1) - S (N / r.2.1) := by
      have : L / r.1 * N = L * ((N : ℝ) / r.1) := by ring
      have : U / r.2.1 * N = U * ((N : ℝ) / r.2.1) := by ring
      nlinarith
    have := mul_le_mul_of_nonneg_left key hw
    nlinarith

theorem absW_nonneg (W : Weights) : 0 ≤ absW W := by
  induction W with
  | nil => simp [absW]
  | cons p W ih => simp only [absW]; positivity

theorem lower_round (W : Weights) (R : Runs) (Q P : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q)
    {K A G E L1 e1 : ℝ} (hK : K ≤ KW W) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hL1 : Q * L1 ≤ K + G) (he1 : A * (7359 / 10000 + 1) + E ≤ Q * e1) :
    LB L1 e1 := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hs := lower_struct W R Q hW0 hR1 hpt N
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).1
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmain : (Q : ℝ) * (L1 * N - e1 * Real.sqrt N) ≤ Q * S N := by
    have hL1N : (Q : ℝ) * L1 * N ≤ (K + G) * N := mul_le_mul_of_nonneg_right hL1 hN0
    have he1N : (A * (7359 / 10000 + 1) + E) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
      mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

theorem upper_round (W : Weights) (R : Runs) (Q P b0 : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hb0 : 2 ≤ b0)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR ((1, b0, Q) :: R) k ≤ fW W k)
    {K A G E U1 e1 : ℝ} (hK : KW W ≤ K) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hU1 : K - G + Q * U1 / b0 ≤ Q * U1) (he1 : A * (7359 / 10000 + 1) + E + Q * e1 * rr b0 ≤ Q * e1)
    (he0 : 0 ≤ e1) (hU0 : 0 ≤ U1) :
    UB U1 e1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hR1' : ∀ r ∈ ((1, b0, Q) :: R : Runs), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_rfl, by simp; omega⟩
    · exact hR1 r hr
  have hs := upper_struct W ((1, b0, Q) :: R) hW0 hR1' hpt N
  simp only [SR, Nat.div_one] at hs
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).2
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hih := ih (N / b0) (Nat.div_lt_self hN (by omega))
  have f0 := floor_le N b0
  have q0 := sqrt_div_le N b0 (by omega)
  have hb0R : (0 : ℝ) < b0 := by exact_mod_cast (show 0 < b0 by omega)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have t1 : U1 * ((N / b0 : ℕ) : ℝ) ≤ U1 * ((N : ℝ) / b0) := mul_le_mul_of_nonneg_left f0 hU0
  have t2 : e1 * Real.sqrt ((N / b0 : ℕ) : ℝ) ≤ e1 * (rr b0 * Real.sqrt N) :=
    mul_le_mul_of_nonneg_left q0 he0
  have hU1N : (K - G + Q * U1 / b0) * N ≤ Q * U1 * N := mul_le_mul_of_nonneg_right hU1 hN0
  have he1N : (A * (7359 / 10000 + 1) + E + Q * e1 * rr b0) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
    mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
  have hdiv : (Q : ℝ) * U1 / b0 * N = Q * (U1 * ((N : ℝ) / b0)) := by
    field_simp
  have hmain : (Q : ℝ) * S N ≤ Q * (U1 * N + e1 * Real.sqrt N) := by
    push_cast at hs
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

end E699H1N
end

/-! ### from B3ChebLib.lean -/
section
/-! Erdős 699, band j ≤ 3i: infrastructure for weight systems on divisors of 13860 (Grok Bot). -/

namespace E699H1N
open Real Finset

/-- Nat evaluation of a nonnegative weight list. -/
private def evN : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: W, k => p.2 * (k / p.1) + evN W k

private def posW (L : List (ℕ × ℕ)) : Weights := L.map (fun p => (p.1, (p.2 : ℤ)))
private def negW (L : List (ℕ × ℕ)) : Weights := L.map (fun p => (p.1, -(p.2 : ℤ)))

theorem fW_append (A B : Weights) (k : ℕ) : fW (A ++ B) k = fW A k + fW B k := by
  induction A with
  | nil => simp [fW]
  | cons p A ih => simp only [List.cons_append, fW, ih]; ring

theorem fW_posW (L : List (ℕ × ℕ)) (k : ℕ) : fW (posW L) k = (evN L k : ℤ) := by
  induction L with
  | nil => simp [posW, fW, evN]
  | cons p L ih => simp only [posW, List.map_cons, fW, evN] at ih ⊢; rw [ih]; push_cast; ring

theorem fW_negW (L : List (ℕ × ℕ)) (k : ℕ) : fW (negW L) k = -(evN L k : ℤ) := by
  induction L with
  | nil => simp [negW, fW, evN]
  | cons p L ih => simp only [negW, List.map_cons, fW, evN] at ih ⊢; rw [ih]; push_cast; ring

private def mkW (A B : List (ℕ × ℕ)) : Weights := posW A ++ negW B

theorem fW_mkW (A B : List (ℕ × ℕ)) (k : ℕ) : fW (mkW A B) k = (evN A k : ℤ) - evN B k := by
  rw [mkW, fW_append, fW_posW, fW_negW]; ring

theorem KW_append (A B : Weights) : KW (A ++ B) = KW A + KW B := by
  induction A with
  | nil => simp [KW]
  | cons p A ih => simp only [List.cons_append, KW, ih]; ring

theorem absW_append (A B : Weights) : absW (A ++ B) = absW A + absW B := by
  induction A with
  | nil => simp [absW]
  | cons p A ih => simp only [List.cons_append, absW, ih]; ring

/-- Sum of a Nat weight list. -/
private def sumN : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: L => p.2 + sumN L

theorem absW_mkW (A B : List (ℕ × ℕ)) : absW (mkW A B) = (sumN A + sumN B : ℕ) := by
  rw [mkW, absW_append]
  have h1 : ∀ L : List (ℕ × ℕ), absW (posW L) = (sumN L : ℝ) := by
    intro L; induction L with
    | nil => simp [posW, absW, sumN]
    | cons p L ih => simp only [posW, List.map_cons, absW, sumN] at ih ⊢; rw [ih]; push_cast
                     rw [abs_of_nonneg (by positivity)]
  have h2 : ∀ L : List (ℕ × ℕ), absW (negW L) = (sumN L : ℝ) := by
    intro L; induction L with
    | nil => simp [negW, absW, sumN]
    | cons p L ih => simp only [negW, List.map_cons, absW, sumN] at ih ⊢; rw [ih]; push_cast
                     rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [h1, h2]; push_cast; ring

/-! ### Chunked Nat loops for the kernel -/

private def loopAll (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, a => f a && loopAll f n (a + 1)

theorem loopAll_sound (f : ℕ → Bool) : ∀ (n a : ℕ), loopAll f n a = true → ∀ k, a ≤ k → k < a + n → f k = true
  | 0, a, _, k, h1, h2 => by omega
  | n + 1, a, h, k, h1, h2 => by
    simp only [loopAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact loopAll_sound f n (a + 1) h.2 k (by omega) (by omega)

/-! ### Exponent-form logarithms for 13860-smooth numbers -/

theorem log_smooth (a b c d e : ℕ) :
    Real.log ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) =
      a * Real.log 2 + b * Real.log 3 + c * Real.log 5 + d * Real.log 7 + e * Real.log 11 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

/-! ### Bounds for log 11 via `log 11 = 2 log 2 + 2 log 5 - 2 log 3 + log (1 - 1/100)` -/

theorem log11_eq : Real.log 11 = 2 * Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 + Real.log (99 / 100) := by
  have h : (11 : ℝ) = 2 ^ 2 * 5 ^ 2 * (99 / 100) / 3 ^ 2 := by norm_num
  conv_lhs => rw [h]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

theorem log099_bounds : -(12060403 / 1200000000 : ℝ) - 1 / 9900000000 ≤ Real.log (99 / 100) ∧
    Real.log (99 / 100) ≤ -(12060403 / 1200000000 : ℝ) + 1 / 9900000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 100) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end E699H1N
end

/-! ### from B3RH.lean -/
section
/-! Erdős 699, band j ≤ 3i: bootstrap rounds on divisors of 13860 (generated). -/

namespace E699H1N
open Real Finset

theorem lg_2 : Real.log (2 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (2 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 0 0 0 0]
  push_cast; ring

theorem lg_3 : Real.log (3 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (3 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 1 0 0 0]
  push_cast; ring

theorem lg_4 : Real.log (4 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 0 0 0 0]
  push_cast; ring

theorem lg_5 : Real.log (5 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (5 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 0 1 0 0]
  push_cast; ring

theorem lg_6 : Real.log (6 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (6 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 1 0 0 0]
  push_cast; ring

theorem lg_7 : Real.log (7 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (7 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 0 0 1 0]
  push_cast; ring

theorem lg_9 : Real.log (9 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (9 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 2 0 0 0]
  push_cast; ring

theorem lg_10 : Real.log (10 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (10 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 0 1 0 0]
  push_cast; ring

theorem lg_11 : Real.log (11 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (11 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 0 0 0 1]
  push_cast; ring

theorem lg_12 : Real.log (12 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 1 0 0 0]
  push_cast; ring

theorem lg_14 : Real.log (14 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (14 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 0 0 1 0]
  push_cast; ring

theorem lg_15 : Real.log (15 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (15 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 1 1 0 0]
  push_cast; ring

theorem lg_18 : Real.log (18 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (18 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 2 0 0 0]
  push_cast; ring

theorem lg_20 : Real.log (20 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 0 1 0 0]
  push_cast; ring

theorem lg_21 : Real.log (21 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (21 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 1 0 1 0]
  push_cast; ring

theorem lg_22 : Real.log (22 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (22 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 0 0 0 1]
  push_cast; ring

theorem lg_28 : Real.log (28 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (28 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 0 0 1 0]
  push_cast; ring

theorem lg_30 : Real.log (30 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (30 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 1 1 0 0]
  push_cast; ring

theorem lg_33 : Real.log (33 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (33 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 1 0 0 1]
  push_cast; ring

theorem lg_35 : Real.log (35 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (35 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 0 1 1 0]
  push_cast; ring

theorem lg_36 : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (36 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 2 0 0 0]
  push_cast; ring

theorem lg_42 : Real.log (42 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (42 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 1 0 1 0]
  push_cast; ring

theorem lg_44 : Real.log (44 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (44 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 0 0 0 1]
  push_cast; ring

theorem lg_45 : Real.log (45 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (45 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 2 1 0 0]
  push_cast; ring

theorem lg_55 : Real.log (55 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (55 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 0 1 0 1]
  push_cast; ring

theorem lg_60 : Real.log (60 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (60 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 1 1 0 0]
  push_cast; ring

theorem lg_63 : Real.log (63 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (63 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 2 0 1 0]
  push_cast; ring

theorem lg_66 : Real.log (66 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (66 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 1 0 0 1]
  push_cast; ring

theorem lg_70 : Real.log (70 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (70 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 0 1 1 0]
  push_cast; ring

theorem lg_77 : Real.log (77 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (77 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 0 0 1 1]
  push_cast; ring

theorem lg_84 : Real.log (84 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (84 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 1 0 1 0]
  push_cast; ring

theorem lg_90 : Real.log (90 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (90 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 2 1 0 0]
  push_cast; ring

theorem lg_99 : Real.log (99 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (99 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 2 0 0 1]
  push_cast; ring

theorem lg_105 : Real.log (105 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (105 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 1 1 1 0]
  push_cast; ring

theorem lg_110 : Real.log (110 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (110 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 0 1 0 1]
  push_cast; ring

theorem lg_126 : Real.log (126 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (126 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 2 0 1 0]
  push_cast; ring

theorem lg_132 : Real.log (132 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (132 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 1 0 0 1]
  push_cast; ring

theorem lg_140 : Real.log (140 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (140 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 0 1 1 0]
  push_cast; ring

theorem lg_154 : Real.log (154 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (154 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 0 0 1 1]
  push_cast; ring

theorem lg_165 : Real.log (165 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (165 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 1 1 0 1]
  push_cast; ring

theorem lg_180 : Real.log (180 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (180 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 2 1 0 0]
  push_cast; ring

theorem lg_198 : Real.log (198 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (198 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 2 0 0 1]
  push_cast; ring

theorem lg_210 : Real.log (210 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (210 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 1 1 1 0]
  push_cast; ring

theorem lg_220 : Real.log (220 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (220 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 0 1 0 1]
  push_cast; ring

theorem lg_231 : Real.log (231 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (231 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 1 0 1 1]
  push_cast; ring

theorem lg_252 : Real.log (252 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (252 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 2 0 1 0]
  push_cast; ring

theorem lg_308 : Real.log (308 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (308 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 0 0 1 1]
  push_cast; ring

theorem lg_315 : Real.log (315 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (315 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 2 1 1 0]
  push_cast; ring

theorem lg_330 : Real.log (330 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (330 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 1 1 0 1]
  push_cast; ring

theorem lg_385 : Real.log (385 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (385 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 0 1 1 1]
  push_cast; ring

theorem lg_396 : Real.log (396 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (396 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 2 0 0 1]
  push_cast; ring

theorem lg_420 : Real.log (420 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (420 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 1 1 1 0]
  push_cast; ring

theorem lg_462 : Real.log (462 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (462 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 1 0 1 1]
  push_cast; ring

theorem lg_495 : Real.log (495 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (495 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 2 1 0 1]
  push_cast; ring

theorem lg_630 : Real.log (630 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (630 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 2 1 1 0]
  push_cast; ring

theorem lg_660 : Real.log (660 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (660 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 1 1 0 1]
  push_cast; ring

theorem lg_693 : Real.log (693 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (693 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 2 0 1 1]
  push_cast; ring

theorem lg_770 : Real.log (770 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (770 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 0 1 1 1]
  push_cast; ring

theorem lg_924 : Real.log (924 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (924 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 1 0 1 1]
  push_cast; ring

theorem lg_990 : Real.log (990 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (990 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 2 1 0 1]
  push_cast; ring

theorem lg_1155 : Real.log (1155 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1155 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 1 1 1 1]
  push_cast; ring

theorem lg_1260 : Real.log (1260 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (1260 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 2 1 1 0]
  push_cast; ring

theorem lg_1386 : Real.log (1386 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1386 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 2 0 1 1]
  push_cast; ring

theorem lg_1540 : Real.log (1540 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1540 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 0 1 1 1]
  push_cast; ring

theorem lg_1980 : Real.log (1980 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1980 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 2 1 0 1]
  push_cast; ring

theorem lg_2310 : Real.log (2310 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2310 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 1 1 1 1]
  push_cast; ring

theorem lg_2772 : Real.log (2772 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2772 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 2 0 1 1]
  push_cast; ring

theorem lg_3465 : Real.log (3465 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (3465 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 2 1 1 1]
  push_cast; ring

theorem lg_4620 : Real.log (4620 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (4620 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 1 1 1 1]
  push_cast; ring

theorem lg_6930 : Real.log (6930 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (6930 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 2 1 1 1]
  push_cast; ring

theorem lg_13860 : Real.log (13860 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (13860 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 2 1 1 1]
  push_cast; ring

theorem log11_lo : (((2373915917999 : ℝ) / 990000000000) : ℝ) ≤ Real.log 11 := by
  rw [log11_eq]; linarith [log099_bounds.1, log2_lo', log5_lo, log3_hi]
theorem log11_hi : Real.log 11 ≤ (((2373916719109 : ℝ) / 990000000000) : ℝ) := by
  rw [log11_eq]; linarith [log099_bounds.2, log2_hi', log5_hi, log3_lo]


end E699H1N
end

/-! ### from B3S_L0.lean -/
section
namespace E699H1N
open Real Finset

theorem rt_1 : rt 1 = 1000 := by decide +kernel
theorem rt_10 : rt 10 = 3162 := by decide +kernel
theorem rt_13 : rt 13 = 3605 := by decide +kernel
theorem rt_14 : rt 14 = 3741 := by decide +kernel
theorem rt_15 : rt 15 = 3872 := by decide +kernel
theorem rt_17 : rt 17 = 4123 := by decide +kernel
theorem rt_19 : rt 19 = 4358 := by decide +kernel
theorem rt_20 : rt 20 = 4472 := by decide +kernel
theorem rt_21 : rt 21 = 4582 := by decide +kernel
theorem rt_23 : rt 23 = 4795 := by decide +kernel
theorem rt_24 : rt 24 = 4898 := by decide +kernel
theorem rt_28 : rt 28 = 5291 := by decide +kernel
theorem rt_29 : rt 29 = 5385 := by decide +kernel
theorem rt_31 : rt 31 = 5567 := by decide +kernel
theorem rt_35 : rt 35 = 5916 := by decide +kernel
theorem rt_36 : rt 36 = 6000 := by decide +kernel
theorem rt_40 : rt 40 = 6324 := by decide +kernel

private def L0_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 6), (14, 6), (21, 8), (33, 6), (35, 2), (36, 6), (44, 4), (45, 2), (55, 6), (60, 8), (77, 2), (84, 8), (90, 5), (126, 12), (140, 2), (154, 7), (198, 7), (210, 15), (220, 2), (315, 4), (330, 15), (462, 5), (495, 6), (693, 18), (770, 12), (924, 4), (1155, 12), (1260, 17), (1980, 19), (2772, 11), (4620, 17), (6930, 32), (13860, 9)]
private def L0_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 6), (18, 6), (20, 2), (30, 6), (42, 14), (63, 6), (66, 2), (70, 8), (99, 5), (105, 4), (110, 6), (132, 4), (165, 11), (180, 9), (231, 9), (252, 13), (385, 8), (420, 11), (630, 12), (660, 4), (990, 17), (1386, 21), (1540, 6), (2310, 26), (3465, 16)]
private def WL0 : Weights := mkW L0_p L0_n
private def RL0 : Runs := []

theorem WL0_pos : ∀ p ∈ WL0, 1 ≤ p.1 := by decide +kernel
theorem WL0_pos0 : ∀ p ∈ WL0, 0 < p.1 := by decide +kernel
theorem WL0_dvd : ∀ p ∈ WL0, p.1 ∣ 13860 := by decide +kernel
theorem WL0_mean : fW WL0 13860 = 0 := by rw [WL0, fW_mkW]; decide +kernel
theorem RL0_ok : ∀ r ∈ RL0, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RL0_B : ∀ r ∈ RL0, r.2.1 ≤ 1 := by decide +kernel

theorem L0_c0 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 0 = true := by decide +kernel
theorem L0_c1 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 1980 = true := by decide +kernel
theorem L0_c2 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 3960 = true := by decide +kernel
theorem L0_c3 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 5940 = true := by decide +kernel
theorem L0_c4 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 7920 = true := by decide +kernel
theorem L0_c5 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 9900 = true := by decide +kernel
theorem L0_c6 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 11880 = true := by decide +kernel
theorem L0_per : ∀ k < 13860, fW WL0 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L0_p k) (6 + evN L0_n k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 L0_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 L0_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 L0_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 L0_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 L0_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 L0_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 L0_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL0, fW_mkW]
  omega

theorem L0_small : ∀ k < 1, 1 ≤ k → fW WL0 k + hR RL0 k ≤ 6 := by decide +kernel
theorem L0_pt : ∀ k, 1 ≤ k → fW WL0 k + hR RL0 k ≤ 6 :=
  lower_pt WL0 RL0 6 13860 1 (by norm_num) WL0_dvd WL0_mean RL0_B L0_small L0_per

set_option maxRecDepth 20000 in
theorem L0_KW : ((220883195110747 : ℝ) / 38981250000000) ≤ KW WL0 := by
  simp only [WL0, L0_p, L0_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L0_abs : absW WL0 ≤ 569 := by
  rw [WL0, absW_mkW]; norm_num [sumN, L0_p, L0_n]

theorem LB_L0 : LB ((944399 : ℝ) / 1000000) ((165 : ℝ) / 1) :=
  lower_round WL0 RL0 6 13860 (by norm_num) (by norm_num) WL0_pos WL0_dvd WL0_mean RL0_ok L0_pt
    (G := 0) (E := 0) L0_KW L0_abs (fun N _ => by simp [SR, RL0])
    (by norm_num)
    (by norm_num)


end E699H1N
end

/-! ### from B3S_U0.lean -/
section
namespace E699H1N
open Real Finset

private def U0_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (15, 2), (22, 2), (33, 1), (35, 1), (36, 2), (55, 2), (60, 2), (90, 4), (99, 3), (126, 4), (140, 2), (154, 4), (210, 6), (220, 2), (231, 3), (330, 7), (396, 3), (495, 5), (693, 1), (770, 3), (924, 1), (1155, 2), (1260, 3), (1980, 2)]
private def U0_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 2), (20, 2), (30, 4), (45, 2), (66, 1), (70, 1), (77, 2), (105, 3), (110, 4), (132, 2), (165, 3), (180, 3), (198, 4), (252, 5), (308, 4), (385, 3), (420, 2), (462, 3), (630, 6), (660, 2), (990, 6), (1386, 1), (1540, 2), (2310, 1), (2772, 2), (3465, 3), (4620, 4), (13860, 7)]
private def WU0 : Weights := mkW U0_p U0_n
private def RU0 : Runs := []

theorem WU0_pos : ∀ p ∈ WU0, 1 ≤ p.1 := by decide +kernel
theorem WU0_pos0 : ∀ p ∈ WU0, 0 < p.1 := by decide +kernel
theorem WU0_dvd : ∀ p ∈ WU0, p.1 ∣ 13860 := by decide +kernel
theorem WU0_mean : fW WU0 13860 = 0 := by rw [WU0, fW_mkW]; decide +kernel
theorem RU0_ok : ∀ r ∈ RU0, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RU0_B : ∀ r ∈ RU0, r.2.1 ≤ 21 := by decide +kernel

theorem U0_c0 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 0 = true := by decide +kernel
theorem U0_c1 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 1980 = true := by decide +kernel
theorem U0_c2 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 3960 = true := by decide +kernel
theorem U0_c3 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 5940 = true := by decide +kernel
theorem U0_c4 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 7920 = true := by decide +kernel
theorem U0_c5 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 9900 = true := by decide +kernel
theorem U0_c6 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 11880 = true := by decide +kernel
theorem U0_per : ∀ k < 13860, 0 ≤ fW WU0 k := by
  intro k hk
  have key : Nat.ble (evN U0_n k) (evN U0_p k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 U0_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 U0_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 U0_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 U0_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 U0_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 U0_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 U0_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU0, fW_mkW]
  omega

theorem U0_small : ∀ k < 21, 1 ≤ k → hR ((1, 21, 2) :: RU0) k ≤ fW WU0 k := by decide +kernel
theorem U0_B' : ∀ r ∈ ((1, 21, 2) :: RU0 : Runs), r.2.1 ≤ 21 := by decide +kernel
theorem U0_pt : ∀ k, 1 ≤ k → hR ((1, 21, 2) :: RU0) k ≤ fW WU0 k :=
  upper_pt WU0 ((1, 21, 2) :: RU0) 13860 21 (by norm_num) WU0_dvd WU0_mean U0_B' U0_small U0_per

set_option maxRecDepth 20000 in
theorem U0_KW : KW WU0 ≤ ((2500821066185807 : ℝ) / 1247400000000000) := by
  simp only [WU0, U0_p, U0_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U0_abs : absW WU0 ≤ 167 := by
  rw [WU0, absW_mkW]; norm_num [sumN, U0_p, U0_n]

theorem UB_U0 : UB ((210507 : ℝ) / 200000) ((186 : ℝ) / 1) :=
  upper_round WU0 RU0 2 13860 21 (by norm_num) (by norm_num) (by norm_num) WU0_pos WU0_dvd WU0_mean RU0_ok U0_pt
    (G := 0) (E := 0) U0_KW U0_abs (fun N _ => by simp [SR, RU0])
    (by norm_num [rr, rt_21])
    (by norm_num [rr, rt_21])
    (by norm_num) (by norm_num)


end E699H1N
end

/-! ### from B3S_L1.lean -/
section
namespace E699H1N
open Real Finset

private def L1_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 2), (14, 2), (15, 4), (21, 6), (33, 6), (35, 4), (36, 4), (44, 2), (55, 6), (60, 4), (84, 6), (90, 4), (110, 2), (126, 8), (140, 2), (154, 6), (198, 6), (210, 12), (315, 8), (330, 6), (495, 4), (660, 2), (693, 8), (770, 6), (924, 8), (1155, 14), (1260, 2), (1540, 4), (1980, 8), (2772, 6), (4620, 6), (6930, 8), (13860, 18)]
private def L1_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 2), (18, 6), (30, 4), (42, 8), (63, 2), (66, 4), (70, 4), (99, 2), (105, 10), (132, 6), (165, 10), (180, 6), (220, 4), (231, 4), (252, 8), (385, 6), (420, 6), (630, 8), (990, 14), (1386, 14), (2310, 10), (3465, 6)]
private def WL1 : Weights := mkW L1_p L1_n
private def RL1 : Runs := [(10, 13, 4), (14, 17, 4), (15, 17, 2), (20, 29, 2), (20, 40, 2), (24, 31, 2)]

theorem WL1_pos : ∀ p ∈ WL1, 1 ≤ p.1 := by decide +kernel
theorem WL1_pos0 : ∀ p ∈ WL1, 0 < p.1 := by decide +kernel
theorem WL1_dvd : ∀ p ∈ WL1, p.1 ∣ 13860 := by decide +kernel
theorem WL1_mean : fW WL1 13860 = 0 := by rw [WL1, fW_mkW]; decide +kernel
theorem RL1_ok : ∀ r ∈ RL1, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RL1_B : ∀ r ∈ RL1, r.2.1 ≤ 40 := by decide +kernel

theorem L1_c0 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 0 = true := by decide +kernel
theorem L1_c1 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 1980 = true := by decide +kernel
theorem L1_c2 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 3960 = true := by decide +kernel
theorem L1_c3 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 5940 = true := by decide +kernel
theorem L1_c4 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 7920 = true := by decide +kernel
theorem L1_c5 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 9900 = true := by decide +kernel
theorem L1_c6 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 11880 = true := by decide +kernel
theorem L1_per : ∀ k < 13860, fW WL1 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L1_p k) (6 + evN L1_n k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 L1_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 L1_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 L1_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 L1_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 L1_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 L1_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 L1_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL1, fW_mkW]
  omega

theorem L1_small : ∀ k < 40, 1 ≤ k → fW WL1 k + hR RL1 k ≤ 6 := by decide +kernel
theorem L1_pt : ∀ k, 1 ≤ k → fW WL1 k + hR RL1 k ≤ 6 :=
  lower_pt WL1 RL1 6 13860 40 (by norm_num) WL1_dvd WL1_mean RL1_B L1_small L1_per

set_option maxRecDepth 20000 in
theorem L1_KW : ((247358357375249 : ℝ) / 44550000000000) ≤ KW WL1 := by
  simp only [WL1, L1_p, L1_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L1_abs : absW WL1 ≤ 380 := by
  rw [WL1, absW_mkW]; norm_num [sumN, L1_p, L1_n]

theorem LB_L1 : LB ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) :=
  lower_round WL1 RL1 6 13860 (by norm_num) (by norm_num) WL1_pos WL1_dvd WL1_mean RL1_ok L1_pt
    (G := (gainR ((944399 : ℝ) / 1000000) ((210507 : ℝ) / 200000) RL1)) (E := (errR ((944399 : ℝ) / 1000000) ((165 : ℝ) / 1) ((186 : ℝ) / 1) RL1)) L1_KW L1_abs (SR_ge RL1 RL1_ok (L := ((944399 : ℝ) / 1000000)) (U := ((210507 : ℝ) / 200000)) (eL := ((165 : ℝ) / 1)) (eU := ((186 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L0 UB_U0)
    (by norm_num [gainR, errR, RL1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num [gainR, errR, RL1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])


end E699H1N
end

/-! ### from B3S_U1.lean -/
section
namespace E699H1N
open Real Finset

private def U1_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (14, 2), (15, 2), (21, 2), (22, 2), (55, 1), (60, 2), (84, 3), (90, 2), (99, 2), (126, 5), (140, 3), (210, 7), (220, 3), (315, 2), (330, 3), (396, 5), (462, 2), (495, 4), (693, 3), (770, 4), (1155, 4), (1260, 3), (1980, 2), (6930, 2)]
private def U1_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 1), (20, 2), (28, 2), (30, 4), (35, 1), (36, 1), (42, 4), (44, 1), (45, 1), (63, 2), (70, 1), (105, 3), (110, 1), (132, 1), (154, 1), (165, 1), (198, 3), (231, 3), (252, 4), (385, 4), (420, 6), (630, 6), (660, 2), (924, 2), (990, 6), (1386, 2), (1540, 1), (2310, 2), (2772, 1), (3465, 6), (4620, 2), (13860, 10)]
private def WU1 : Weights := mkW U1_p U1_n
private def RU1 : Runs := [(13, 35, 2), (17, 36, 1), (23, 35, 1), (23, 36, 1)]

theorem WU1_pos : ∀ p ∈ WU1, 1 ≤ p.1 := by decide +kernel
theorem WU1_pos0 : ∀ p ∈ WU1, 0 < p.1 := by decide +kernel
theorem WU1_dvd : ∀ p ∈ WU1, p.1 ∣ 13860 := by decide +kernel
theorem WU1_mean : fW WU1 13860 = 0 := by rw [WU1, fW_mkW]; decide +kernel
theorem RU1_ok : ∀ r ∈ RU1, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RU1_B : ∀ r ∈ RU1, r.2.1 ≤ 36 := by decide +kernel

theorem U1_c0 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 0 = true := by decide +kernel
theorem U1_c1 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 1980 = true := by decide +kernel
theorem U1_c2 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 3960 = true := by decide +kernel
theorem U1_c3 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 5940 = true := by decide +kernel
theorem U1_c4 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 7920 = true := by decide +kernel
theorem U1_c5 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 9900 = true := by decide +kernel
theorem U1_c6 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 11880 = true := by decide +kernel
theorem U1_per : ∀ k < 13860, 0 ≤ fW WU1 k := by
  intro k hk
  have key : Nat.ble (evN U1_n k) (evN U1_p k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 U1_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 U1_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 U1_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 U1_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 U1_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 U1_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 U1_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU1, fW_mkW]
  omega

theorem U1_small : ∀ k < 36, 1 ≤ k → hR ((1, 28, 2) :: RU1) k ≤ fW WU1 k := by decide +kernel
theorem U1_B' : ∀ r ∈ ((1, 28, 2) :: RU1 : Runs), r.2.1 ≤ 36 := by decide +kernel
theorem U1_pt : ∀ k, 1 ≤ k → hR ((1, 28, 2) :: RU1) k ≤ fW WU1 k :=
  upper_pt WU1 ((1, 28, 2) :: RU1) 13860 36 (by norm_num) WU1_dvd WU1_mean U1_B' U1_small U1_per

set_option maxRecDepth 20000 in
theorem U1_KW : KW WU1 ≤ ((60958668425633 : ℝ) / 28350000000000) := by
  simp only [WU1, U1_p, U1_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U1_abs : absW WU1 ≤ 173 := by
  rw [WU1, absW_mkW]; norm_num [sumN, U1_p, U1_n]

theorem UB_U1 : UB ((65269 : ℝ) / 62500) ((539 : ℝ) / 1) :=
  upper_round WU1 RU1 2 13860 28 (by norm_num) (by norm_num) (by norm_num) WU1_pos WU1_dvd WU1_mean RU1_ok U1_pt
    (G := (gainR ((950833 : ℝ) / 1000000) ((210507 : ℝ) / 200000) RU1)) (E := (errR ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) ((186 : ℝ) / 1) RU1)) U1_KW U1_abs (SR_ge RU1 RU1_ok (L := ((950833 : ℝ) / 1000000)) (U := ((210507 : ℝ) / 200000)) (eL := ((339 : ℝ) / 1)) (eU := ((186 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L1 UB_U0)
    (by norm_num [gainR, errR, RU1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num [gainR, errR, RU1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num) (by norm_num)


end E699H1N
end

/-! ### Compact 210-divisor Chebyshev upper bound `log (primorial i) ≤ 1.073967 i + 10 (log i + 1)^2` -/
section
namespace E699H1N
open Real

private def W210p : List (ℕ × ℕ) := [(1, 1), (10, 1), (14, 1), (30, 1)]
private def W210n : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1), (7, 1), (42, 1), (210, 1)]
private def W210 : Weights := mkW W210p W210n

private theorem W210_pos : ∀ p ∈ W210, 1 ≤ p.1 := by decide +kernel
private theorem W210_pos0 : ∀ p ∈ W210, 0 < p.1 := by decide +kernel
private theorem W210_dvd : ∀ p ∈ W210, p.1 ∣ 210 := by decide +kernel
private theorem W210_mean : fW W210 210 = 0 := by rw [W210, fW_mkW]; decide +kernel

private theorem W210_c0 : loopAll (fun k => Nat.ble (evN W210n k) (evN W210p k)) 210 0 = true := by
  decide +kernel

private theorem W210_per : ∀ k < 210, 0 ≤ fW W210 k := by
  intro k hk
  have key : Nat.ble (evN W210n k) (evN W210p k) = true :=
    loopAll_sound _ 210 0 W210_c0 k (Nat.zero_le k) (by omega)
  rw [Nat.ble_eq] at key
  rw [W210, fW_mkW]
  omega

private theorem W210_small : ∀ k < 6, 1 ≤ k → hR [(1, 6, 1)] k ≤ fW W210 k := by decide +kernel
private theorem W210_B : ∀ r ∈ ([(1, 6, 1)] : Runs), r.2.1 ≤ 6 := by decide +kernel
private theorem W210_R1 : ∀ r ∈ ([(1, 6, 1)] : Runs), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel

private theorem W210_pt : ∀ k, 1 ≤ k → hR [(1, 6, 1)] k ≤ fW W210 k :=
  upper_pt W210 [(1, 6, 1)] 210 6 (by norm_num) W210_dvd W210_mean W210_B W210_small W210_per

private theorem W210_KW : KW W210 ≤ 894972 / 1000000 := by
  simp only [W210, W210p, W210n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, KW]
  push_cast
  rw [Real.log_one, log_10, log_14, log_30, log_42, log_210]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

private theorem W210_abs : absW W210 = 10 := by
  rw [W210, absW_mkW]; norm_num [sumN, W210p, W210n]

private theorem psi_cheb210 (N : ℕ) :
    S N ≤ (1073967 / 1000000 : ℝ) * N + 10 * (Real.log N + 1) ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct W210 [(1, 6, 1)] W210_pos0 W210_R1 W210_pt N
  simp only [SR, Nat.div_one] at hs
  have hc := (CW_bounds W210 210 (by norm_num) W210_dvd W210_pos W210_mean N hN).2
  rw [W210_abs] at hc
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKN : KW W210 * N ≤ 894972 / 1000000 * N := mul_le_mul_of_nonneg_right W210_KW hN0
  rcases Nat.lt_or_ge N 6 with h6 | h6
  · have h0 : N / 6 = 0 := Nat.div_eq_of_lt h6
    rw [h0] at hs
    have hS0 : S 0 = 0 := by simp [S]
    rw [hS0] at hs
    push_cast at hs
    have hL : 1 ≤ Real.log N + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ Real.log N + 1 by linarith)]
  · have hih := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
    have hq : 0 < N / 6 := Nat.div_pos h6 (by norm_num)
    have f0 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := floor_le N 6
    have hq0 : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) := by exact_mod_cast hq
    have hlog6 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log hq0 f0
    have hl6 : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlog6v : (179 / 100 : ℝ) ≤ Real.log 6 := by rw [log_6]; linarith [log2_lo', log3_lo]
    set L := Real.log N + 1 with hLdef
    set lam6 := Real.log 6 with hlam
    have hsq : (Real.log ((N / 6 : ℕ) : ℝ) + 1) ^ 2 ≤ (L - lam6) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hLl : lam6 + 1 ≤ L := by linarith
    have key : 10 * L + 10 * (L - lam6) ^ 2 ≤ 10 * L ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hLl) (show (0 : ℝ) ≤ 2 * lam6 - 1 by linarith),
        sq_nonneg (lam6 - 179 / 100)]
    have hU : (1073967 / 1000000 : ℝ) * ((N / 6 : ℕ) : ℝ) ≤ (1073967 / 1000000) * ((N : ℝ) / 6) :=
      mul_le_mul_of_nonneg_left f0 (by norm_num)
    push_cast at hs
    nlinarith

/-- `log (primorial i) ≤ 1.073967 i + 10 (log i + 1)^2`. -/
theorem log_primorial_le_210 (i : ℕ) :
    Real.log (primorial i : ℝ) ≤ (1073967 / 1000000 : ℝ) * i + 10 * (Real.log i + 1) ^ 2 := by
  have h1 := Chebyshev.theta_le_psi (i : ℝ)
  rw [psi_nat, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h1
  exact le_trans h1 (psi_cheb210 i)

/-- Above `2^40`, the explicit Chebyshev bounds force a prime in `(N, 11 N / 10]`. -/
private theorem nagura11_large (hL : LB ((950833 : ℝ) / 1000000) 339)
    (hU : UB ((65269 : ℝ) / 62500) 539)
    (N : ℕ) (hN : 1099511627776 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 10 * p ≤ 11 * N := by
  by_contra hcon
  push_neg at hcon
  set M := 11 * N / 10 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hLM := hL M
  have hUN := hU N
  have hN0 : (1099511627776 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs4 : (1048576 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMge : (11 * N - 9 : ℝ) / 10 ≤ M := by
    have : 11 * N ≤ 10 * M + 9 := by omega
    have : (11 : ℝ) * N ≤ 10 * M + 9 := by exact_mod_cast this
    linarith
  have hMle : (M : ℝ) ≤ 11 / 10 * N := by
    have : 10 * M ≤ 11 * N := by omega
    have : (10 : ℝ) * M ≤ 11 * N := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ ((10489 : ℝ) / 10000) * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlogs0 : Real.log 1048576 = 20 * Real.log 2 := by
    rw [show (1048576 : ℝ) = 2 ^ 20 by norm_num, Real.log_pow]; push_cast; ring
  have hlogs : Real.log s ≤ Real.log 1048576 + (s / 1048576 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 1048576 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 27 + s / 524288 := by
    linarith [log2_hi']
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (((10489 : ℝ) / 10000) * s) * (27 + s / 524288) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hsqM0 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  have hSN : S N ≤ (65269 : ℝ) / 62500 * s ^ 2 + 539 * s := by rw [← hsN]; exact hUN
  have hSM : (950833 : ℝ) / 1000000 * M - 339 * ((10489 : ℝ) / 10000 * s) ≤ S M := by
    nlinarith
  have hkey : S M ≤ S N + 2 * ((((10489 : ℝ) / 10000) * s) * (27 + s / 524288)) := by
    have : Chebyshev.theta (M : ℝ) = Chebyshev.theta (N : ℝ) := hth
    linarith
  have hMs : (11 * s ^ 2 - 9 : ℝ) / 10 ≤ M := by rw [← hsN]; exact hMge
  have hss : 1048576 * s ≤ s * s := by nlinarith
  nlinarith

theorem nagura11_above (N : ℕ) (hN : 1099511627776 ≤ N) :
    ∃ p, p.Prime ∧ N < p ∧ 10 * p ≤ 11 * N :=
  nagura11_large (by simpa only [div_one] using LB_L1) (by simpa only [div_one] using UB_U1) N hN

end E699H1N
end

/-! ### Kernel-checked primality certificates, prime chains, tails, and finite range -/
section
namespace E699H1
open Real

/-- Binary modular exponentiation with fuel. -/
private def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then (pm f (b * b % m) (e / 2) m) * b % m
    else pm f (b * b % m) (e / 2) m

private theorem pm_eq : ∀ (f b e m : ℕ), e < 2 ^ f → pm f b e m = b ^ e % m
  | 0, b, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pm]
  | f + 1, b, e, m, h => by
    have ih := pm_eq f (b * b % m) (e / 2) m (by rw [pow_succ] at h; omega)
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    unfold pm
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih, key, h1, pow_one, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have h2 : e % 2 = 0 := by omega
      rw [ih, key, h2, pow_zero, mul_one, ← Nat.pow_mod]

/-- Lucas primality certificate with 11-smooth `p - 1`. -/
private def lucOK11 (p a e2 e3 e5 e7 e11 : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p - 1 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11) &&
  decide (p < 2 ^ 64) && (pm 64 a (p - 1) p == 1) &&
  (pm 64 a ((p - 1) / 2) p != 1) &&
  (decide (¬ 3 ∣ p - 1) || (pm 64 a ((p - 1) / 3) p != 1)) &&
  (decide (¬ 5 ∣ p - 1) || (pm 64 a ((p - 1) / 5) p != 1)) &&
  (decide (¬ 7 ∣ p - 1) || (pm 64 a ((p - 1) / 7) p != 1)) &&
  (decide (¬ 11 ∣ p - 1) || (pm 64 a ((p - 1) / 11) p != 1))

private theorem smooth11_prime {q e2 e3 e5 e7 e11 : ℕ} (hq : q.Prime)
    (h : q ∣ 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · rcases E699Luc.smooth_prime hq h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h)))))

private theorem lucOK11_sound {p a e2 e3 e5 e7 e11 : ℕ}
    (h : lucOK11 p a e2 e3 e5 e7 e11 = true) : p.Prime := by
  simp only [lucOK11, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h3, hfac⟩, h64⟩, h1⟩, h2⟩, h3'⟩, h5⟩, h7⟩, h11⟩ := h
  have hp2 : 2 ≤ p := by omega
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 64 := fun k hk => by omega
  rw [pm_eq 64 _ _ _ (hlt _ le_rfl)] at h1
  rw [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h2
  apply lucas_primality p (a : ZMod p) ((E699Luc.zmod_pow_eq_one hp2).2 h1)
  intro q hq hqd
  rw [Ne, E699Luc.zmod_pow_eq_one hp2]
  rw [hfac] at hqd
  rcases smooth11_prime hq hqd with rfl | rfl | rfl | rfl | rfl
  · exact h2
  · rw [← hfac] at hqd
    rcases h3' with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h5 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h7 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h11 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h

private def lucTupleOK (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  lucOK11 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2

private theorem lucTupleOK_sound {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (h : lucTupleOK t = true) :
    t.1.Prime :=
  lucOK11_sound h

/-- Trial division up to `√p`, checked by the kernel. -/
private def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (Nat.sqrt p - 1)).all (fun m => p % m != 0)

private theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hd => ?_⟩
  exact h m ⟨hm2, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)

/-- Generic prime chain with ratio `u / v`. -/
private def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

private theorem chainR_cover (u v : ℕ) (l : List ℕ) :
    ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
      ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

/-! #### 16/15 prime chain covering `[20,000, 9,000,000]` -/

private def lucC16a : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(21169, 13, 4, 3, 0, 2, 0), (22501, 2, 2, 2, 4, 0, 0), (24001, 14, 6, 1, 3, 0, 0), (25601, 3, 10, 0, 2, 0, 0), (26951, 7, 1, 0, 2, 2, 1), (28513, 5, 5, 4, 0, 0, 1), (30241, 11, 5, 3, 1, 1, 0), (32257, 15, 9, 2, 0, 1, 0), (34301, 3, 2, 0, 2, 3, 0), (36451, 7, 1, 6, 2, 0, 0), (38501, 2, 2, 0, 3, 1, 1), (40961, 3, 13, 0, 1, 0, 0), (43201, 23, 6, 3, 2, 0, 0), (45361, 11, 4, 4, 1, 1, 0), (47917, 5, 2, 2, 0, 0, 3), (51031, 3, 1, 6, 1, 1, 0), (54001, 11, 4, 3, 3, 0, 0), (57601, 7, 8, 2, 2, 0, 0), (61441, 17, 12, 1, 1, 0, 0), (65537, 3, 16, 0, 0, 0, 0), (69697, 5, 6, 2, 0, 0, 2), (72901, 2, 2, 6, 2, 0, 0), (77761, 11, 6, 5, 1, 0, 0), (81649, 11, 4, 6, 0, 1, 0), (86017, 5, 12, 1, 0, 1, 0), (90001, 13, 4, 2, 4, 0, 0), (96001, 7, 8, 1, 3, 0, 0), (102061, 2, 2, 6, 1, 1, 0), (106921, 14, 3, 5, 1, 0, 1), (112501, 10, 2, 2, 5, 0, 0), (118801, 17, 4, 3, 2, 0, 1), (126001, 22, 4, 2, 3, 1, 0), (134401, 19, 8, 1, 2, 1, 0), (142297, 10, 3, 1, 0, 2, 2), (151201, 17, 5, 3, 2, 1, 0), (161281, 23, 9, 2, 1, 1, 0), (170369, 3, 7, 0, 0, 0, 3), (181501, 2, 2, 1, 3, 0, 2), (193601, 6, 6, 0, 2, 0, 2), (206251, 2, 1, 1, 5, 0, 1), (216091, 10, 1, 2, 1, 4, 0), (228097, 5, 8, 4, 0, 0, 1), (242551, 6, 1, 2, 2, 2, 1), (258721, 23, 5, 1, 1, 2, 1), (275969, 3, 9, 0, 0, 2, 1), (294001, 17, 4, 1, 3, 2, 0), (311041, 7, 8, 5, 1, 0, 0), (331777, 5, 12, 4, 0, 0, 0), (352837, 14, 2, 6, 0, 0, 2), (371251, 2, 1, 3, 4, 0, 1), (396001, 13, 5, 2, 3, 0, 1), (420001, 11, 5, 1, 4, 1, 0), (447217, 15, 4, 1, 0, 1, 3)]

private def lucC16b : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(473089, 29, 11, 1, 0, 1, 1), (504001, 41, 6, 2, 3, 1, 0), (534601, 47, 3, 5, 2, 0, 1), (562501, 14, 2, 2, 6, 0, 0), (595351, 7, 1, 5, 2, 2, 0), (629857, 5, 5, 9, 0, 0, 0), (665501, 3, 2, 0, 3, 0, 3), (708751, 3, 1, 4, 4, 1, 0), (748441, 13, 3, 5, 1, 1, 1), (786433, 10, 18, 1, 0, 0, 0), (833491, 15, 1, 5, 1, 3, 0), (880001, 3, 7, 0, 4, 0, 1), (937501, 2, 2, 1, 7, 0, 0), (995329, 7, 12, 5, 0, 0, 0), (1053697, 5, 10, 1, 0, 3, 0), (1120001, 3, 8, 0, 4, 1, 0), (1190701, 11, 2, 5, 2, 2, 0), (1254529, 7, 7, 4, 0, 0, 2), (1323001, 34, 3, 3, 3, 2, 0), (1397551, 3, 1, 1, 2, 1, 3), (1470151, 6, 1, 5, 2, 0, 2), (1543501, 13, 2, 2, 3, 3, 0), (1639793, 3, 4, 0, 0, 1, 4), (1743127, 3, 1, 1, 0, 4, 2), (1843201, 11, 13, 2, 2, 0, 0), (1960201, 7, 3, 4, 2, 0, 2), (2073601, 7, 10, 4, 2, 0, 0), (2205001, 13, 3, 2, 4, 2, 0), (2323201, 7, 8, 1, 2, 0, 2), (2449441, 19, 5, 7, 1, 1, 0), (2598751, 3, 1, 3, 4, 1, 1), (2765953, 10, 7, 2, 0, 4, 0), (2904001, 17, 6, 1, 3, 0, 2), (3072001, 37, 13, 1, 3, 0, 0), (3267001, 14, 3, 3, 3, 0, 2), (3469313, 3, 12, 0, 0, 1, 2), (3696001, 34, 7, 1, 3, 1, 1), (3942401, 3, 11, 0, 2, 1, 1), (4201751, 11, 1, 0, 3, 5, 0), (4480001, 3, 10, 0, 4, 1, 0), (4762801, 23, 4, 5, 2, 2, 0), (5038849, 29, 8, 9, 0, 0, 0), (5366593, 10, 6, 2, 0, 1, 3), (5717251, 3, 1, 3, 3, 1, 2), (6098401, 43, 5, 2, 2, 1, 2), (6482701, 6, 2, 3, 2, 4, 0), (6899201, 3, 9, 0, 2, 2, 1), (7348321, 11, 5, 8, 1, 1, 0), (7826281, 13, 3, 1, 1, 2, 3), (8316001, 29, 5, 3, 3, 1, 1), (8870401, 13, 9, 2, 2, 1, 1), (9391537, 5, 4, 2, 0, 2, 3)]

set_option maxRecDepth 100000 in
private theorem lucC16a_ok : lucC16a.all lucTupleOK = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem lucC16b_ok : lucC16b.all lucTupleOK = true := by decide +kernel

private def chain16 : List ℕ := lucC16a.map (·.1) ++ lucC16b.map (·.1)

private theorem chain16_prime : ∀ p ∈ chain16, p.Prime := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact lucTupleOK_sound (List.all_eq_true.1 lucC16a_ok t ht)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact lucTupleOK_sound (List.all_eq_true.1 lucC16b_ok t ht)

set_option maxRecDepth 100000 in
private theorem chain16_chain : chainR 16 15 20000 chain16 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem chain16_last : 9391537 ∈ chain16 := by decide +kernel

theorem chain16_cover (N : ℕ) (h1 : 20000 ≤ N) (h2 : N < 9000000) :
    ∃ p, p.Prime ∧ N < p ∧ 15 * p ≤ 16 * N :=
  chainR_cover 16 15 chain16 20000 chain16_prime chain16_chain N h1 ⟨_, chain16_last, by omega⟩

/-! #### 11/10 prime chain covering `[3,000,000, 2^40]` and full `nagura11` -/

private def lucC11a : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(3294173, 3, 2, 0, 0, 7, 0), (3612673, 5, 13, 2, 0, 2, 0), (3969001, 29, 3, 4, 3, 2, 0), (4354561, 17, 9, 5, 1, 1, 0), (4762801, 23, 4, 5, 2, 2, 0), (5186161, 26, 4, 3, 1, 4, 0), (5644801, 11, 9, 2, 2, 2, 0), (6174001, 38, 4, 2, 3, 3, 0), (6750001, 7, 4, 3, 6, 0, 0), (7375873, 5, 10, 1, 0, 4, 0), (7779241, 11, 3, 4, 1, 4, 0), (8505001, 11, 3, 5, 4, 1, 0), (9335089, 23, 4, 5, 0, 4, 0), (10125001, 7, 3, 4, 6, 0, 0), (11059201, 7, 14, 3, 2, 0, 0), (12150001, 7, 4, 5, 5, 0, 0), (13335841, 11, 5, 5, 1, 3, 0), (14175001, 17, 3, 4, 5, 1, 0), (15552001, 14, 9, 5, 3, 0, 0), (17010001, 22, 4, 5, 4, 1, 0), (18670177, 5, 5, 5, 0, 4, 0), (20160001, 34, 9, 2, 4, 1, 0), (22127617, 5, 10, 2, 0, 4, 0), (24000001, 23, 9, 1, 6, 0, 0), (26214401, 3, 20, 0, 2, 0, 0), (28800001, 11, 10, 2, 5, 0, 0), (31505923, 2, 1, 8, 0, 4, 0), (34574401, 17, 6, 2, 2, 4, 0), (37340353, 10, 6, 5, 0, 4, 0), (40960001, 3, 16, 0, 4, 0, 0), (44800001, 3, 11, 0, 5, 1, 0), (49152001, 7, 17, 1, 3, 0, 0), (53593751, 7, 1, 0, 7, 3, 0), (58060801, 33, 12, 4, 2, 1, 0), (63700993, 5, 18, 5, 0, 0, 0), (70013161, 37, 3, 6, 1, 4, 0), (76800001, 7, 13, 1, 5, 0, 0), (83980801, 13, 9, 8, 2, 0, 0), (92198401, 19, 9, 1, 2, 4, 0), (101250001, 21, 4, 4, 7, 0, 0), (111132001, 13, 5, 4, 3, 3, 0), (120960001, 11, 10, 3, 4, 1, 0), (132710401, 7, 16, 4, 2, 0, 0), (145860751, 3, 1, 5, 3, 4, 0), (160030081, 22, 7, 6, 1, 3, 0), (175781251, 22, 1, 2, 10, 0, 0), (192893401, 11, 3, 9, 2, 2, 0), (210827009, 3, 8, 0, 0, 7, 0)]

private def lucC11b : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(231472081, 19, 4, 10, 1, 2, 0), (254121841, 11, 4, 3, 1, 6, 0), (277830001, 26, 4, 4, 4, 3, 0), (304946209, 17, 5, 4, 0, 6, 0), (331776001, 11, 15, 4, 3, 0, 0), (361417729, 11, 10, 1, 0, 6, 0), (395300641, 11, 5, 1, 1, 7, 0), (432000001, 14, 10, 3, 6, 0, 0), (474360769, 29, 6, 2, 0, 7, 0), (516678751, 6, 1, 10, 4, 1, 0), (567106597, 5, 2, 10, 0, 4, 0), (615093751, 15, 1, 9, 6, 0, 0), (675281251, 3, 1, 2, 6, 4, 0), (740710657, 10, 8, 10, 0, 2, 0), (800483797, 2, 2, 5, 0, 7, 0), (874800001, 17, 7, 7, 5, 0, 0), (956593801, 13, 3, 14, 2, 0, 0), (1049760001, 7, 8, 8, 4, 0, 0), (1146880001, 3, 18, 0, 4, 1, 0), (1260525001, 11, 3, 1, 5, 5, 0), (1372257937, 5, 4, 6, 0, 6, 0), (1504935937, 10, 15, 8, 0, 1, 0), (1652195329, 26, 15, 1, 0, 5, 0), (1811939329, 13, 26, 3, 0, 0, 0), (1975680001, 17, 10, 2, 4, 3, 0), (2143750001, 6, 4, 0, 8, 3, 0), (2304000001, 11, 14, 2, 6, 0, 0), (2529924097, 5, 10, 1, 0, 7, 0), (2755620001, 11, 5, 9, 4, 1, 0), (3010560001, 26, 15, 1, 4, 2, 0), (3308121811, 7, 1, 9, 1, 5, 0), (3630312001, 23, 6, 3, 3, 5, 0), (3936600001, 7, 6, 9, 5, 0, 0), (4315938817, 5, 22, 1, 0, 3, 0), (4725888301, 26, 2, 9, 2, 4, 0), (5184974593, 11, 8, 10, 0, 3, 0), (5692329217, 5, 8, 3, 0, 7, 0), (6249746161, 22, 4, 13, 1, 2, 0), (6858432001, 26, 9, 7, 3, 2, 0), (7524679681, 19, 15, 8, 1, 1, 0), (8266860001, 34, 5, 10, 4, 1, 0), (9035443201, 13, 10, 1, 2, 6, 0), (9924365431, 12, 1, 10, 1, 5, 0), (10886400001, 17, 11, 5, 5, 1, 0), (11943936001, 11, 17, 6, 3, 0, 0), (13074568669, 2, 2, 4, 0, 9, 0), (14224896001, 11, 12, 4, 3, 3, 0), (15496819561, 7, 3, 18, 1, 0, 0)]

private def lucC11c : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(17017087501, 2, 2, 4, 5, 5, 0), (18600435001, 26, 3, 12, 4, 1, 0), (20407334401, 7, 9, 13, 2, 0, 0), (22404211201, 26, 9, 6, 2, 4, 0), (24304568401, 34, 4, 11, 2, 3, 0), (26250000001, 37, 7, 1, 10, 1, 0), (28697814001, 11, 4, 15, 3, 0, 0), (31505922001, 26, 4, 8, 3, 4, 0), (34574400001, 13, 9, 2, 5, 4, 0), (37507050001, 26, 4, 7, 5, 3, 0), (41150592001, 11, 10, 8, 3, 2, 0), (45177216001, 13, 10, 1, 3, 6, 0), (49565859841, 17, 16, 2, 1, 5, 0), (54190080001, 23, 16, 3, 4, 2, 0), (59060101213, 6, 2, 16, 0, 3, 0), (64739082241, 13, 22, 2, 1, 3, 0), (70888324501, 6, 2, 10, 3, 4, 0), (77309411329, 7, 33, 2, 0, 0, 0), (85030560001, 11, 8, 12, 4, 0, 0), (93350880001, 17, 8, 5, 4, 4, 0), (102060000001, 17, 8, 6, 7, 1, 0), (110224800001, 11, 8, 9, 5, 1, 0), (120960000001, 17, 13, 3, 7, 1, 0), (132890625001, 19, 3, 5, 10, 1, 0), (144955146241, 7, 30, 3, 1, 0, 0), (159385218049, 13, 10, 3, 0, 8, 0), (175000000001, 3, 9, 0, 11, 1, 0), (191398476151, 3, 1, 13, 2, 4, 0), (209952000001, 11, 11, 8, 6, 0, 0), (230496000001, 19, 11, 1, 6, 4, 0), (252887040001, 17, 17, 2, 4, 3, 0), (277453209601, 11, 23, 3, 2, 2, 0), (304946208001, 22, 8, 4, 3, 6, 0), (334569553921, 13, 14, 5, 1, 5, 0), (367416000001, 11, 9, 8, 6, 1, 0), (403368000001, 13, 9, 1, 6, 5, 0), (442736716801, 13, 10, 1, 2, 8, 0), (482123275201, 19, 6, 16, 2, 1, 0), (528702504961, 31, 21, 1, 1, 5, 0), (581091940801, 13, 6, 2, 2, 9, 0), (638140781251, 7, 1, 5, 7, 5, 0), (697675781251, 3, 1, 6, 10, 2, 0), (765768937501, 6, 2, 6, 6, 5, 0), (836828256241, 7, 4, 21, 1, 0, 0), (918750000001, 13, 7, 1, 11, 2, 0), (1008840175001, 3, 3, 0, 5, 9, 0), (1104880336897, 5, 30, 1, 0, 3, 0)]

set_option maxRecDepth 100000 in
private theorem lucC11a_ok : lucC11a.all lucTupleOK = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem lucC11b_ok : lucC11b.all lucTupleOK = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem lucC11c_ok : lucC11c.all lucTupleOK = true := by decide +kernel

private def chain11 : List ℕ :=
  lucC11a.map (·.1) ++ lucC11b.map (·.1) ++ lucC11c.map (·.1)

private theorem chain11_prime : ∀ p ∈ chain11, p.Prime := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · rcases List.mem_append.1 h with h1 | h2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
      exact lucTupleOK_sound (List.all_eq_true.1 lucC11a_ok t ht)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h2
      exact lucTupleOK_sound (List.all_eq_true.1 lucC11b_ok t ht)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact lucTupleOK_sound (List.all_eq_true.1 lucC11c_ok t ht)

set_option maxRecDepth 100000 in
private theorem chain11_chain : chainR 11 10 3000000 chain11 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem chain11_last : 1104880336897 ∈ chain11 := by decide +kernel

theorem nagura11 (N : ℕ) (hN : 3000000 ≤ N) :
    ∃ p, p.Prime ∧ N < p ∧ 10 * p ≤ 11 * N := by
  by_cases h : N < 1099511627776
  · exact chainR_cover 11 10 chain11 3000000 chain11_prime chain11_chain N hN
      ⟨_, chain11_last, by omega⟩
  · exact E699H1N.nagura11_above N (by omega)

/-! #### Analytic tails `tail16` (`i ≥ 4000, n > 16 i`) and `tail11` (`i ≥ 600,000, n > 11 i`) -/

private theorem log16_ge : (27725 / 10000 : ℝ) ≤ Real.log 16 := by
  have h : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699H1N.log2_lo']

private theorem log_ratio16_ge : (14759 / 10000 : ℝ) ≤ Real.log (35 / 8) := by
  have h : Real.log (35 / 8) = Real.log 5 + Real.log 7 - 3 * Real.log 2 := by
    rw [show (35 / 8 : ℝ) = 5 * 7 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699H1N.log2_hi', E699H1N.log5_lo, E699H1N.log7_lo]

private theorem log16384_le : Real.log 16384 ≤ 97041 / 10000 := by
  have h : Real.log 16384 = 14 * Real.log 2 := by
    rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699H1N.log2_hi']

private theorem log2048_le : Real.log 2048 ≤ 76247 / 10000 := by
  have h : Real.log 2048 = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699H1N.log2_hi']

private theorem log11_ge' : (23978 / 10000 : ℝ) ≤ Real.log 11 := by
  linarith [E699H1N.log11_lo]

private theorem log_ratio11_ge (I : ℝ) (hI : 1 ≤ I) :
    I * (1098612 / 1000000 : ℝ) - 1 / 10 ≤ I * Real.log ((21 * I + 1) / (7 * I + 1)) := by
  have h1 : Real.log ((21 * I + 1) / (7 * I + 1)) =
      Real.log 3 - Real.log ((21 * I + 3) / (21 * I + 1)) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      show (21 * I + 3 : ℝ) = 3 * (7 * I + 1) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    ring
  have h2 : Real.log ((21 * I + 3) / (21 * I + 1)) ≤ 2 / (21 * I + 1) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (21 * I + 3) / (21 * I + 1) by positivity)
    have hne : (21 * I + 1 : ℝ) ≠ 0 := by linarith
    have heq : (21 * I + 3) / (21 * I + 1) - 1 = 2 / (21 * I + 1) := by field_simp; ring
    linarith
  have h3 : I * (2 / (21 * I + 1)) ≤ 1 / 10 := by
    rw [show I * (2 / (21 * I + 1)) = (2 * I) / (21 * I + 1) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h4 : I * Real.log ((21 * I + 3) / (21 * I + 1)) ≤ I * (2 / (21 * I + 1)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h3lo : (1098612 / 1000000 : ℝ) ≤ Real.log 3 := by linarith [E699H1N.log3_lo]
  have h5 : I * (1098612 / 1000000 : ℝ) ≤ I * Real.log 3 :=
    mul_le_mul_of_nonneg_left h3lo (by linarith)
  rw [h1, mul_sub]
  linarith

private theorem tail_incrC (C I t t0 : ℝ) (hC : 1 ≤ C) (hI : 1 ≤ I) (ht0 : 0 < t0)
    (htt : t0 ≤ t) (ht02 : t0 ^ 2 = C * I) :
    I * ((t - t0) / t) ≤ I * Real.log ((2 * t ^ 2 + 1 - I) / ((2 * C - 1) * I + 1)) := by
  have ht : 0 < t := lt_of_lt_of_le ht0 htt
  have ht2 : C * I ≤ t ^ 2 := by nlinarith
  have hden : 0 < 2 * t ^ 2 + 1 - I := by nlinarith
  have hnum : 0 < (2 * C - 1) * I + 1 := by nlinarith
  have hpos : 0 < (2 * t ^ 2 + 1 - I) / ((2 * C - 1) * I + 1) := div_pos hden hnum
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  rw [inv_div] at hlog
  have key : (t - t0) / t ≤ 1 - ((2 * C - 1) * I + 1) / (2 * t ^ 2 + 1 - I) := by
    have hne : (2 * t ^ 2 + 1 - I : ℝ) ≠ 0 := hden.ne'
    rw [show 1 - ((2 * C - 1) * I + 1) / (2 * t ^ 2 + 1 - I) =
      (2 * t ^ 2 - 2 * C * I) / (2 * t ^ 2 + 1 - I) by field_simp; ring]
    rw [div_le_div_iff₀ ht hden]
    have h1 : 0 ≤ t - t0 := by linarith
    have h2 : 2 * t ^ 2 - 2 * C * I = 2 * (t - t0) * (t + t0) := by nlinarith
    rw [h2]
    have h3 : 2 * t ^ 2 + 1 - I ≤ 2 * t * (t + t0) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 h1]
  have := le_trans key hlog
  exact mul_le_mul_of_nonneg_left this (by linarith)

private theorem tail_base16 (I : ℝ) (hI : 4000 ≤ I) :
    (4 / 7) * (Real.sqrt (16 * I) + 1) * Real.log (Real.sqrt (16 * I)) +
      5 * (Real.log I + 1) ^ 2 + (1105552 / 1000000) * I <
      I * Real.log ((31 * I + 1) / (7 * I + 1)) := by
  set r := Real.sqrt (16 * I) with hrdef
  have hr2 : r ^ 2 = 16 * I := Real.sq_sqrt (by linarith)
  have hr : 252 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrat : Real.log (35 / 8) ≤ Real.log ((31 * I + 1) / (7 * I + 1)) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hq := log_ratio16_ge
  have hlr := E699B3.log_le_lin r 256 (by linarith) (by norm_num)
  have h256 := E699B3.log256_le
  have hlogr : Real.log r ≤ 45452 / 10000 + r / 256 := by linarith
  have hlr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hI0 : 0 < I := by linarith
  have hlogI : Real.log I = 2 * Real.log r - Real.log 16 := by
    have : I = r ^ 2 / 16 := by rw [hr2]; ring
    rw [this, Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have h16 := log16_ge
  have hlI0 : 0 ≤ Real.log I + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ I by linarith); linarith
  have hsq : (Real.log I + 1) ^ 2 ≤ (73179 / 10000 + r / 128) ^ 2 := by
    apply pow_le_pow_left₀ hlI0
    rw [hlogI]; linarith
  have step1 : (4 / 7) * (r + 1) * Real.log r ≤ (4 / 7) * (r + 1) * (45452 / 10000 + r / 256) := by
    apply mul_le_mul_of_nonneg_left hlogr; positivity
  have step3 : I * (14759 / 10000) ≤ I * Real.log ((31 * I + 1) / (7 * I + 1)) := by
    apply mul_le_mul_of_nonneg_left (by linarith) hI0.le
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr),
    mul_nonneg (sub_nonneg.2 hr) (show (0 : ℝ) ≤ r by linarith)]

private theorem tail_slope16 (I t t0 : ℝ) (hI : 4000 ≤ I) (ht : 0 < t) (ht0 : 252 ≤ t0)
    (h10 : t ^ 10 ≤ (4 * I) ^ 7) : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤ I / t := by
  set w := I / t with hw
  have hw0 : 0 < w := by positivity
  have hIw : I = w * t := by rw [hw]; field_simp
  have ht3 : t ^ 3 ≤ 16384 * w ^ 7 := by
    have : t ^ 7 * t ^ 3 ≤ t ^ 7 * (16384 * w ^ 7) := by
      calc t ^ 7 * t ^ 3 = t ^ 10 := by ring
        _ ≤ (4 * I) ^ 7 := h10
        _ = t ^ 7 * (16384 * w ^ 7) := by rw [hIw]; ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hw92 : (9 / 2 : ℝ) ≤ w := by
    by_contra hlt
    push Not at hlt
    have hw10 : w ^ 10 < (9 / 2 : ℝ) ^ 10 := pow_lt_pow_left₀ hlt hw0.le (by norm_num)
    have : I ^ 3 ≤ 16384 * w ^ 10 := by
      have : t ^ 10 * I ^ 3 ≤ t ^ 10 * (16384 * w ^ 10) := by
        calc t ^ 10 * I ^ 3 ≤ (4 * I) ^ 7 * I ^ 3 := by
              apply mul_le_mul_of_nonneg_right h10; positivity
          _ = 16384 * I ^ 10 := by ring
          _ = t ^ 10 * (16384 * w ^ 10) := by rw [hIw]; ring
      exact le_of_mul_le_mul_left this (by positivity)
    have hI3 : (4000 : ℝ) ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (by norm_num) hI 3
    norm_num at hw10 hI3
    linarith
  have hlogt : 3 * Real.log t ≤ Real.log 16384 + 7 * Real.log w := by
    have h := Real.log_le_log (by positivity) ht3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hlw : Real.log w ≤ 6095 / 10000 + w / 5 := by
    have h := E699B3.log_le_lin w 5 hw0 (by norm_num)
    linarith [E699H1N.log5_hi]
  have h16384 := log16384_le
  have ht0' : 1 / t0 ≤ 1 / 252 := one_div_le_one_div_of_le (by norm_num) ht0
  have hlt : Real.log t ≤ (97041 / 10000 + 7 * (6095 / 10000 + w / 5)) / 3 := by linarith
  have hfin : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤
      (4 / 7) * ((97041 / 10000 + 7 * (6095 / 10000 + w / 5)) / 3 + 1 + 1 / 252) := by linarith
  have : (4 / 7) * ((97041 / 10000 + 7 * (6095 / 10000 + w / 5)) / 3 + 1 + 1 / 252) ≤ w := by
    norm_num; linarith
  linarith

private theorem key_real16 (I x S Lp : ℝ) (hI : 4000 ≤ I) (hx : 16 * I < x) (h5 : x ^ 5 ≤ (4 * I) ^ 7)
    (hS0 : 0 ≤ S) (hS : S ≤ 2 * (Real.sqrt x + 1) / 7)
    (hP : Lp ≤ (1105552 / 1000000) * I + 5 * (Real.log I + 1) ^ 2) :
    Lp + S * Real.log x + I * Real.log (7 * I + 1) < I * Real.log (2 * x + 1 - I) := by
  set t := Real.sqrt x with htdef
  set t0 := Real.sqrt (16 * I) with ht0def
  have hx0 : 0 ≤ x := by linarith
  have htx : t ^ 2 = x := Real.sq_sqrt hx0
  have ht02 : t0 ^ 2 = 16 * I := Real.sq_sqrt (by linarith)
  have ht0 : 252 ≤ t0 := Real.le_sqrt_of_sq_le (by nlinarith)
  have htt : t0 < t := Real.sqrt_lt_sqrt (by linarith) hx
  have ht : 0 < t := by linarith
  have h10 : t ^ 10 ≤ (4 * I) ^ 7 := by rw [show t ^ 10 = (t ^ 2) ^ 5 by ring, htx]; exact h5
  have hlogx : Real.log x = 2 * Real.log t := by rw [← htx, Real.log_pow]; push_cast; ring
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hSlog : S * Real.log x ≤ (4 / 7) * (t + 1) * Real.log t := by
    rw [hlogx]
    have := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * Real.log t by linarith)
    nlinarith
  have hbase := tail_base16 I hI
  rw [← ht0def] at hbase
  have hinc := tail_incrC 16 I t t0 (by norm_num) (by linarith) (by linarith) htt.le ht02
  have hslope := tail_slope16 I t t0 hI ht ht0 h10
  have hrhs := E699B3.tail_rhs t t0 (by linarith) htt.le
  have hA : Real.log (2 * x + 1 - I) = Real.log (7 * I + 1) +
      Real.log ((31 * I + 1) / (7 * I + 1)) + Real.log ((2 * t ^ 2 + 1 - I) / (31 * I + 1)) := by
    rw [htx, Real.log_div (by positivity) (by positivity), Real.log_div (by nlinarith) (by positivity)]
    ring
  rw [hA]
  have hmul : (t - t0) * ((4 / 7) * (Real.log t + 1 + 1 / t0)) ≤ (t - t0) * (I / t) :=
    mul_le_mul_of_nonneg_left hslope (by linarith)
  have hIt : I * ((t - t0) / t) = (t - t0) * (I / t) := by ring
  have hinc' : I * ((t - t0) / t) ≤ I * Real.log ((2 * t ^ 2 + 1 - I) / (31 * I + 1)) := by
    simpa only [show (2 * (16 : ℝ) - 1) = 31 by norm_num] using hinc
  nlinarith

theorem tail16 (n i j : ℕ) (hi : 4000 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hc : j ≤ 4 * i)
    (hn : 16 * i < n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  obtain ⟨c, _, hcpi, hpow⟩ := E699B3.counting (by omega) hij hjn hcon
  have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 (by omega))
  have hn0 : 0 < n := by omega
  have h57 := E699B3.seven_bound hn0 (by omega) h7c hpow
  have hj7 : j ^ 7 ≤ (4 * i) ^ 7 := Nat.pow_le_pow_left hc 7
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hgcap := E699B3.gcd_cap4 hij hjn' hcon
  set s := (Nat.primesBelow (Nat.sqrt n + 1)).card with hsdef
  set g := Nat.gcd (n.choose i) (n.choose j) with hg
  have hsq : 252 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs7 : 7 * s ≤ 2 * (Nat.sqrt n + 1) := by
    rw [hsdef, Nat.primesBelow_card_eq_primeCounting']
    exact E699B3.prime_bound27' (by omega)
  have hCj : 0 < j.choose i := Nat.choose_pos hij.le
  have hCn : 0 < n.choose i := Nat.choose_pos (by omega)
  have hA : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hCn) hCj) (E699B3.choose_dvd_gcd_mul hij.le)
  have hmid := E699B3.midpoint_choose (by omega : 0 < i) hij.le hjn'
  have h2j : 2 * j + 1 - i ≤ 7 * i + 1 := by omega
  have hkey : (2 * n + 1 - i) ^ i ≤ primorial i * n ^ s * (7 * i + 1) ^ i := by
    have h1 : j.choose i * (2 * n + 1 - i) ^ i ≤ j.choose i * (g * (2 * j + 1 - i) ^ i) := by
      calc j.choose i * (2 * n + 1 - i) ^ i ≤ n.choose i * (2 * j + 1 - i) ^ i := hmid
        _ ≤ (g * j.choose i) * (2 * j + 1 - i) ^ i := Nat.mul_le_mul_right _ hA
        _ = j.choose i * (g * (2 * j + 1 - i) ^ i) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hCj
    calc (2 * n + 1 - i) ^ i ≤ g * (2 * j + 1 - i) ^ i := h2
      _ ≤ (primorial i * n ^ s) * (7 * i + 1) ^ i :=
          Nat.mul_le_mul hgcap (Nat.pow_le_pow_left h2j i)
  have hR : ((2 * n + 1 - i : ℕ) : ℝ) ^ i ≤ (primorial i : ℝ) * (n : ℝ) ^ s * ((7 * i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast hkey
  have hcast : ((2 * n + 1 - i : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hR
  push_cast at hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 - i := by
    have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
    linarith
  have hprim : (0 : ℝ) < (primorial i : ℝ) := by exact_mod_cast primorial_pos i
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hiR : (4000 : ℝ) ≤ i := by exact_mod_cast hi
  have hxR : 16 * (i : ℝ) < n := by exact_mod_cast hn
  have h5R : (n : ℝ) ^ 5 ≤ (4 * (i : ℝ)) ^ 7 := by exact_mod_cast le_trans h57 hj7
  have hS : (s : ℝ) ≤ 2 * (Real.sqrt n + 1) / 7 := by
    have h1 : (7 : ℝ) * s ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast hs7
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    linarith
  have := key_real16 i n s _ hiR hxR h5R (Nat.cast_nonneg _) hS (E699N3.log_primorial_le i)
  linarith

private theorem tail_base11 (I : ℝ) (hI : 600000 ≤ I) :
    (4 / 7) * (Real.sqrt (11 * I) + 1) * Real.log (Real.sqrt (11 * I)) +
      10 * (Real.log I + 1) ^ 2 + (1073967 / 1000000) * I <
      I * Real.log ((21 * I + 1) / (7 * I + 1)) := by
  set r := Real.sqrt (11 * I) with hrdef
  have hr2 : r ^ 2 = 11 * I := Real.sq_sqrt (by linarith)
  have hr : 2569 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hlr := E699B3.log_le_lin r 2048 (by linarith) (by norm_num)
  have h2048 := log2048_le
  have hlogr : Real.log r ≤ 66247 / 10000 + r / 2048 := by linarith
  have hlr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hlogI : Real.log I = 2 * Real.log r - Real.log 11 := by
    have : I = r ^ 2 / 11 := by rw [hr2]; ring
    rw [this, Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have h11 := log11_ge'
  have hlI0 : 0 ≤ Real.log I + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ I by linarith); linarith
  have hsq : (Real.log I + 1) ^ 2 ≤ (118516 / 10000 + r / 1024) ^ 2 := by
    apply pow_le_pow_left₀ hlI0
    rw [hlogI]; linarith
  have step1 : (4 / 7) * (r + 1) * Real.log r ≤ (4 / 7) * (r + 1) * (66247 / 10000 + r / 2048) := by
    apply mul_le_mul_of_nonneg_left hlogr; positivity
  have step3 := log_ratio11_ge I (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr),
    mul_nonneg (sub_nonneg.2 hr) (show (0 : ℝ) ≤ r by linarith)]

private theorem tail_slope11 (I t t0 : ℝ) (hI : 600000 ≤ I) (ht : 0 < t) (ht0 : 2569 ≤ t0)
    (h10 : t ^ 10 ≤ (4 * I) ^ 7) : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤ I / t := by
  set w := I / t with hw
  have hw0 : 0 < w := by positivity
  have hIw : I = w * t := by rw [hw]; field_simp
  have ht3 : t ^ 3 ≤ 16384 * w ^ 7 := by
    have : t ^ 7 * t ^ 3 ≤ t ^ 7 * (16384 * w ^ 7) := by
      calc t ^ 7 * t ^ 3 = t ^ 10 := by ring
        _ ≤ (4 * I) ^ 7 := h10
        _ = t ^ 7 * (16384 * w ^ 7) := by rw [hIw]; ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hw20 : (20 : ℝ) ≤ w := by
    by_contra hlt
    push Not at hlt
    have hw10 : w ^ 10 < (20 : ℝ) ^ 10 := pow_lt_pow_left₀ hlt hw0.le (by norm_num)
    have : I ^ 3 ≤ 16384 * w ^ 10 := by
      have : t ^ 10 * I ^ 3 ≤ t ^ 10 * (16384 * w ^ 10) := by
        calc t ^ 10 * I ^ 3 ≤ (4 * I) ^ 7 * I ^ 3 := by
              apply mul_le_mul_of_nonneg_right h10; positivity
          _ = 16384 * I ^ 10 := by ring
          _ = t ^ 10 * (16384 * w ^ 10) := by rw [hIw]; ring
      exact le_of_mul_le_mul_left this (by positivity)
    have hI3 : (600000 : ℝ) ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (by norm_num) hI 3
    norm_num at hw10 hI3
    linarith
  have hlogt : 3 * Real.log t ≤ Real.log 16384 + 7 * Real.log w := by
    have h := Real.log_le_log (by positivity) ht3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hlw : Real.log w ≤ (500 / 1359) * w := by
    have h := E699B3.log_le_lin w (Real.exp 1) hw0 (Real.exp_pos 1)
    rw [Real.log_exp] at h
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have hdiv : w / Real.exp 1 ≤ w / (2718 / 1000) := div_le_div_of_nonneg_left hw0.le (by norm_num) he
    have heq : w / (2718 / 1000 : ℝ) = (500 / 1359) * w := by ring
    linarith
  have h16384 := log16384_le
  have ht0' : 1 / t0 ≤ 1 / 2569 := one_div_le_one_div_of_le (by norm_num) ht0
  have hlt : Real.log t ≤ (97041 / 10000 + 7 * ((500 / 1359) * w)) / 3 := by linarith
  have hfin : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤
      (4 / 7) * ((97041 / 10000 + 7 * ((500 / 1359) * w)) / 3 + 1 + 1 / 2569) := by linarith
  have : (4 / 7) * ((97041 / 10000 + 7 * ((500 / 1359) * w)) / 3 + 1 + 1 / 2569) ≤ w := by
    norm_num; linarith
  linarith

private theorem key_real11 (I x S Lp : ℝ) (hI : 600000 ≤ I) (hx : 11 * I < x) (h5 : x ^ 5 ≤ (4 * I) ^ 7)
    (hS0 : 0 ≤ S) (hS : S ≤ 2 * (Real.sqrt x + 1) / 7)
    (hP : Lp ≤ (1073967 / 1000000) * I + 10 * (Real.log I + 1) ^ 2) :
    Lp + S * Real.log x + I * Real.log (7 * I + 1) < I * Real.log (2 * x + 1 - I) := by
  set t := Real.sqrt x with htdef
  set t0 := Real.sqrt (11 * I) with ht0def
  have hx0 : 0 ≤ x := by linarith
  have htx : t ^ 2 = x := Real.sq_sqrt hx0
  have ht02 : t0 ^ 2 = 11 * I := Real.sq_sqrt (by linarith)
  have ht0 : 2569 ≤ t0 := Real.le_sqrt_of_sq_le (by nlinarith)
  have htt : t0 < t := Real.sqrt_lt_sqrt (by linarith) hx
  have ht : 0 < t := by linarith
  have h10 : t ^ 10 ≤ (4 * I) ^ 7 := by rw [show t ^ 10 = (t ^ 2) ^ 5 by ring, htx]; exact h5
  have hlogx : Real.log x = 2 * Real.log t := by rw [← htx, Real.log_pow]; push_cast; ring
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hSlog : S * Real.log x ≤ (4 / 7) * (t + 1) * Real.log t := by
    rw [hlogx]
    have := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * Real.log t by linarith)
    nlinarith
  have hbase := tail_base11 I hI
  rw [← ht0def] at hbase
  have hinc := tail_incrC 11 I t t0 (by norm_num) (by linarith) (by linarith) htt.le ht02
  have hslope := tail_slope11 I t t0 hI ht ht0 h10
  have hrhs := E699B3.tail_rhs t t0 (by linarith) htt.le
  have hA : Real.log (2 * x + 1 - I) = Real.log (7 * I + 1) +
      Real.log ((21 * I + 1) / (7 * I + 1)) + Real.log ((2 * t ^ 2 + 1 - I) / (21 * I + 1)) := by
    rw [htx, Real.log_div (by positivity) (by positivity), Real.log_div (by nlinarith) (by positivity)]
    ring
  rw [hA]
  have hmul : (t - t0) * ((4 / 7) * (Real.log t + 1 + 1 / t0)) ≤ (t - t0) * (I / t) :=
    mul_le_mul_of_nonneg_left hslope (by linarith)
  have hIt : I * ((t - t0) / t) = (t - t0) * (I / t) := by ring
  have hinc' : I * ((t - t0) / t) ≤ I * Real.log ((2 * t ^ 2 + 1 - I) / (21 * I + 1)) := by
    simpa only [show (2 * (11 : ℝ) - 1) = 21 by norm_num] using hinc
  nlinarith

theorem tail11 (n i j : ℕ) (hi : 600000 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hc : j ≤ 4 * i)
    (hn : 11 * i < n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  obtain ⟨c, _, hcpi, hpow⟩ := E699B3.counting (by omega) hij hjn hcon
  have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 (by omega))
  have hn0 : 0 < n := by omega
  have h57 := E699B3.seven_bound hn0 (by omega) h7c hpow
  have hj7 : j ^ 7 ≤ (4 * i) ^ 7 := Nat.pow_le_pow_left hc 7
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hgcap := E699B3.gcd_cap4 hij hjn' hcon
  set s := (Nat.primesBelow (Nat.sqrt n + 1)).card with hsdef
  set g := Nat.gcd (n.choose i) (n.choose j) with hg
  have hsq : 2569 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs7 : 7 * s ≤ 2 * (Nat.sqrt n + 1) := by
    rw [hsdef, Nat.primesBelow_card_eq_primeCounting']
    exact E699B3.prime_bound27' (by omega)
  have hCj : 0 < j.choose i := Nat.choose_pos hij.le
  have hCn : 0 < n.choose i := Nat.choose_pos (by omega)
  have hA : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hCn) hCj) (E699B3.choose_dvd_gcd_mul hij.le)
  have hmid := E699B3.midpoint_choose (by omega : 0 < i) hij.le hjn'
  have h2j : 2 * j + 1 - i ≤ 7 * i + 1 := by omega
  have hkey : (2 * n + 1 - i) ^ i ≤ primorial i * n ^ s * (7 * i + 1) ^ i := by
    have h1 : j.choose i * (2 * n + 1 - i) ^ i ≤ j.choose i * (g * (2 * j + 1 - i) ^ i) := by
      calc j.choose i * (2 * n + 1 - i) ^ i ≤ n.choose i * (2 * j + 1 - i) ^ i := hmid
        _ ≤ (g * j.choose i) * (2 * j + 1 - i) ^ i := Nat.mul_le_mul_right _ hA
        _ = j.choose i * (g * (2 * j + 1 - i) ^ i) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hCj
    calc (2 * n + 1 - i) ^ i ≤ g * (2 * j + 1 - i) ^ i := h2
      _ ≤ (primorial i * n ^ s) * (7 * i + 1) ^ i :=
          Nat.mul_le_mul hgcap (Nat.pow_le_pow_left h2j i)
  have hR : ((2 * n + 1 - i : ℕ) : ℝ) ^ i ≤ (primorial i : ℝ) * (n : ℝ) ^ s * ((7 * i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast hkey
  have hcast : ((2 * n + 1 - i : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hR
  push_cast at hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 - i := by
    have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
    linarith
  have hprim : (0 : ℝ) < (primorial i : ℝ) := by exact_mod_cast primorial_pos i
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hiR : (600000 : ℝ) ≤ i := by exact_mod_cast hi
  have hxR : 11 * (i : ℝ) < n := by exact_mod_cast hn
  have h5R : (n : ℝ) ^ 5 ≤ (4 * (i : ℝ)) ^ 7 := by exact_mod_cast le_trans h57 hj7
  have hS : (s : ℝ) ≤ 2 * (Real.sqrt n + 1) / 7 := by
    have h1 : (7 : ℝ) * s ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast hs7
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    linarith
  have := key_real11 i n s _ hiR hxR h5R (Nat.cast_nonneg _) hS (E699H1N.log_primorial_le_210 i)
  linarith

/-! #### Finite range `i < 4000` (`fin4`) -/

private def carryB (n k p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, pe => decide (n % pe < k % pe) || carryB n k p f (pe * p)

private theorem carryB_sound {n k p : ℕ} :
    ∀ (f e : ℕ), 0 < e → carryB n k p f (p ^ e) = true →
      ∃ e', 0 < e' ∧ n % p ^ e' < k % p ^ e'
  | 0, e, _, h => by simp [carryB] at h
  | f + 1, e, he, h => by
    simp only [carryB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨e, he, h⟩
    · rw [← pow_succ] at h
      exact carryB_sound f (e + 1) (by omega) h

private def witnessB (L : List ℕ) (n i j : ℕ) : Bool :=
  L.any fun p => decide (i ≤ p) && carryB n i p 8 (p ^ 1) && carryB n j p 8 (p ^ 1)

private theorem witnessB_sound {L : List ℕ} (hL : ∀ p ∈ L, p.Prime) {n i j : ℕ} (hin : i ≤ n)
    (hjn : j ≤ n) (h : witnessB L n i j = true) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  simp only [witnessB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, ⟨hip, hci⟩, hcj⟩ := h
  obtain ⟨a, ha, ha'⟩ := carryB_sound 8 1 one_pos hci
  obtain ⟨b, hb, hb'⟩ := carryB_sound 8 1 one_pos hcj
  exact ⟨p, hL p hp, hip, Nat.dvd_gcd (E699B3.dvd_choose_of_digit (hL p hp) hin ha ha')
    (E699B3.dvd_choose_of_digit (hL p hp) hjn hb hb')⟩

private def pairsAll (P : ℕ → ℕ → Bool) : List ℕ → Bool
  | a :: b :: rest => P a b && pairsAll P (b :: rest)
  | _ => true

private theorem cover (P : ℕ → ℕ → Bool) (n : ℕ) :
    ∀ (L : List ℕ) (a : ℕ), pairsAll P (a :: L) = true →
      a ≤ n → (∃ b ∈ L, n < b) → ∃ a' ∈ a :: L, ∃ b, a' ≤ n ∧ n < b ∧ P a' b = true
  | [], a, _, _, ⟨b, hb, _⟩ => by simp at hb
  | b :: rest, a, h, han, hex => by
    simp only [pairsAll, Bool.and_eq_true] at h
    by_cases hnb : n < b
    · exact ⟨a, by simp, b, han, hnb, h.1⟩
    · have hex' : ∃ c ∈ rest, n < c := by
        obtain ⟨c, hc, hnc⟩ := hex
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact ⟨c, hc, hnc⟩
      obtain ⟨a', ha', b', h1, h2, h3⟩ := cover P n rest b h.2 (by omega) hex'
      exact ⟨a', List.mem_cons_of_mem _ ha', b', h1, h2, h3⟩

/-- Chain condition for the band `3 i < j ≤ 4 i`, with `g = b - a - 1`. -/
private def gapOK4 (a b : ℕ) : Bool :=
  decide (b - a - 1 ≤ 33) ||
  (decide (a ≤ 41362) && decide (64 * (b - a - 1) ^ 3 < a ^ 2) && decide (16384 * (b - a - 1) ^ 7 < a ^ 5)) ||
  (decide (41362 < a) && decide (16384 * (b - a - 1) ^ 7 < a ^ 5))

/-- `π'(i)` for `i ≤ 33`. -/
private def pcT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11]

set_option maxRecDepth 100000 in
private theorem pcT_ok : ∀ i < 34, pcT.getD i 0 = Nat.primeCounting' i := by decide +kernel

set_option maxRecDepth 100000 in
private theorem bound33_ok :
    ∀ i < 34, 1 ≤ i → 0 < i - pcT.getD i 0 ∧ (4 * i) ^ i < 1626 ^ (i - pcT.getD i 0) := by
  decide +kernel

/-- Witness primes for `i ≤ 33`. -/
private def W61 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 59, 61]

private theorem W61_prime : ∀ p ∈ W61, p.Prime := by
  simp only [W61, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

/-- Table condition for `i ≤ 33`, `3 i < j ≤ 4 i`, `n ≤ 1625`, `n^(i - π'(i)) ≤ j^i`. -/
private def tableOK4 (a b : ℕ) : Bool :=
  decide (1625 < a) || (List.range (b - a)).all fun d => (List.range (min (d + 1) 34)).all fun i =>
    (List.range' (3 * i + 1) i).all fun j =>
      !(decide (1 ≤ i) && decide (j ≤ (a + d) / 2) &&
        decide (a + d ≤ j ^ 2) && decide ((a + d) ^ (i - pcT.getD i 0) ≤ j ^ i)) ||
        witnessB W61 (a + d) i j

private theorem tableOK4_sound {a b n i j : ℕ} (h : tableOK4 a b = true) (han : a ≤ n)
    (hnb : n < b) (hi : 1 ≤ i) (hi33 : i ≤ 33) (ha : a ≤ 1625) (hia : a + i ≤ n)
    (hj3 : 3 * i < j) (hj4 : j ≤ 4 * i) (hjn : j ≤ n / 2) (hsq : n ≤ j ^ 2)
    (hpc : n ^ (i - Nat.primeCounting' i) ≤ j ^ i) : witnessB W61 n i j = true := by
  simp only [tableOK4, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_range'_1] at h
  rcases h with h | h
  · omega
  have := h (n - a) (by omega) i (by omega) j (by omega)
  rw [show a + (n - a) = n by omega, pcT_ok i (by omega)] at this
  simpa [hi, hjn, hsq, hpc] using this

private def D0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

private theorem D0_ok : D0.all primeB = true := by decide +kernel

private theorem D0_prime : ∀ p ∈ D0, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D0_ok p hp)

private def D1 : List ℕ := [557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229]

private theorem D1_ok : D1.all primeB = true := by decide +kernel

private theorem D1_prime : ∀ p ∈ D1, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D1_ok p hp)

private def D2 : List ℕ := [1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1693, 1723, 1759, 1789, 1823, 1861, 1889, 1913, 1951, 1987, 2027, 2063, 2099, 2137, 2179, 2221, 2251, 2293, 2333, 2377, 2417, 2459, 2503, 2549, 2593, 2633, 2677, 2719, 2767, 2803, 2851, 2897, 2939, 2971, 3023, 3067, 3119, 3169, 3221, 3271, 3323, 3373]

private theorem D2_ok : D2.all primeB = true := by decide +kernel

private theorem D2_prime : ∀ p ∈ D2, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D2_ok p hp)

private def D3 : List ℕ := [3413, 3469, 3527, 3583, 3637, 3697, 3739, 3797, 3853, 3911, 3967, 4027, 4091, 4153, 4217, 4283, 4349, 4409, 4463, 4523, 4591, 4657, 4723, 4793, 4861, 4933, 5003, 5077, 5147, 5209, 5281, 5351, 5419, 5483, 5557, 5623, 5701, 5779, 5857, 5939, 6011, 6091, 6173, 6257, 6337, 6421, 6491, 6577, 6661, 6737, 6827, 6917, 7001, 7079, 7159, 7247, 7333, 7417, 7507, 7603, 7699, 7793, 7883, 7963, 8059, 8147, 8243, 8329, 8431, 8527, 8629, 8731, 8837, 8941, 9049, 9157, 9257, 9349, 9439, 9551, 9661, 9769, 9883, 9973, 10079, 10193, 10303, 10399, 10513, 10631, 10739, 10861, 10979, 11093, 11213, 11329, 11447, 11551, 11677, 11801]

private theorem D3_ok : D3.all primeB = true := by decide +kernel

private theorem D3_prime : ∀ p ∈ D3, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D3_ok p hp)

private def D4 : List ℕ := [11927, 12049, 12163, 12289, 12421, 12553, 12689, 12823, 12959, 13093, 13229, 13367, 13499, 13633, 13763, 13907, 14051, 14197, 14341, 14489, 14633, 14783, 14929, 15077, 15227, 15377, 15527, 15683, 15823, 15973, 16127, 16273, 16433, 16573, 16729, 16889, 17053, 17209, 17359, 17519, 17683, 17851, 18013, 18181, 18353, 18523, 18691, 18859, 19037, 19213, 19391, 19571, 19753, 19927, 20107, 20287, 20443, 20627, 20809, 20983, 21169, 21347, 21529, 21713, 21893, 22079, 22273, 22469, 22669, 22861, 23063, 23251, 23447, 23633, 23833, 24029, 24229, 24439, 24631, 24841, 25037, 25247, 25463, 25679, 25889, 26107, 26321, 26539, 26759, 26981, 27197, 27409, 27631, 27851, 28081, 28309, 28541, 28771, 28979, 29209]

private theorem D4_ok : D4.all primeB = true := by decide +kernel

private theorem D4_prime : ∀ p ∈ D4, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D4_ok p hp)

private def D5 : List ℕ := [29443, 29671, 29881, 30119, 30347, 30577, 30817, 31063, 31307, 31547, 31793, 32029, 32261, 32507, 32749, 32999, 33247, 33503, 33757, 34019, 34273, 34537, 34781, 35027, 35291, 35543, 35809, 36073, 36343, 36607, 36877, 37139, 37409, 37663, 37907, 38189, 38461, 38737, 39023, 39301, 39581, 39869, 40153, 40433, 40709, 40993, 41281, 41579, 42073, 42571, 43067, 43577, 44089, 44587, 45083, 45599, 46103, 46639, 47161, 47701, 48247, 48799, 49339, 49891, 50459, 51031, 51607, 52183, 52769, 53359, 53951, 54547, 55147, 55733, 56333, 56951, 57571, 58199, 58831, 59467, 60107, 60737, 61381, 62039, 62701, 63367, 64037, 64709, 65381, 66067, 66751, 67447, 68147, 68821, 69499, 70207, 70921, 71647, 72379, 73091]

private theorem D5_ok : D5.all primeB = true := by decide +kernel

private theorem D5_prime : ∀ p ∈ D5, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D5_ok p hp)

private def D6 : List ℕ := [73823, 74573, 75329, 76091, 76847, 77617, 78367, 79147, 79907, 80701, 81463, 82267, 83077, 83891, 84713, 85531, 86357, 87187, 88019, 88867, 89689, 90547, 91411, 92269, 93139, 94009, 94889, 95783, 96671, 97579, 98491, 99409, 100333, 101267, 102203, 103141, 104089, 105037, 105997, 106963, 107941, 108923, 109913, 110909, 111913, 112921, 113933, 114941, 115963, 116993, 118033, 119083, 120121, 121181, 122231, 123307, 124367, 125453, 126547, 127649, 128749, 129853, 130973, 132103, 133213, 134353, 135497, 136651, 137803, 138967, 140143, 141319, 142501, 143699, 144899, 146099, 147319, 148549, 149771, 151013, 152249, 153499, 154753, 156019, 157291, 158573, 159869, 161167, 162473, 163789, 165103, 166429, 167759, 169097, 170447, 171811, 173183, 174533, 175919, 177301]

private theorem D6_ok : D6.all primeB = true := by decide +kernel

private theorem D6_prime : ∀ p ∈ D6, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D6_ok p hp)

private def D7 : List ℕ := [178697, 180097, 181513, 182933, 184351, 185789, 187237, 188693, 190159, 191627, 193093, 194581, 196081, 197573, 199081, 200597, 202129, 203669, 205213, 206749, 208309, 209861, 211441, 213029, 214607, 216211, 217823, 219437, 221071, 222713, 224363, 226013, 227671, 229343, 231019, 232711, 234383, 236087, 237791, 239521, 241261, 242999, 244753, 246511, 248267, 250051, 251843, 253639, 255443, 257263, 259033, 260873, 262709, 264559, 266417, 268291, 270167, 272059, 273943, 275837, 277757, 279689, 281627, 283579, 285539, 287503, 289477, 291457, 293453, 295459, 297469, 299479, 301501, 303551, 305611, 307669, 309737, 311827, 313921, 316031, 318137, 320267, 322403, 324529, 326687, 328849, 331027, 333209, 335411, 337609, 339827, 342059, 344293, 346547, 348811, 351079, 353359, 355651, 357913, 360229]

private theorem D7_ok : D7.all primeB = true := by decide +kernel

private theorem D7_prime : ∀ p ∈ D7, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D7_ok p hp)

private def D8 : List ℕ := [362521, 364853, 367201, 369557, 371927, 374299, 376687, 379087, 381487, 383909, 386339, 388781, 391231, 393697, 396173, 398627, 401119, 403621, 406123, 408659, 411197, 413753, 416291, 418871, 421459, 424037, 426641, 429259, 431891, 434521, 437159, 439823, 442501, 445187, 447893, 450601, 453329, 456061, 458807, 461569, 464327, 467101, 469891, 472697, 475523, 478351, 481199, 484061, 486929, 489803, 492673, 495571, 498493, 501427, 504359, 507317, 510287, 513269, 516253, 519257, 522259, 525257, 528299, 531359, 534431, 537497, 540587, 543689, 546781, 549911, 553057, 556219, 559369, 562537, 565727, 568921, 572137, 575371, 578621, 581873, 585149, 588437, 591739, 595057, 598387, 601717, 605071, 608431, 611803, 615187, 618593, 622009, 625409, 628861, 632327, 635801, 639269, 642769, 646273, 649801]

private theorem D8_ok : D8.all primeB = true := by decide +kernel

private theorem D8_prime : ∀ p ∈ D8, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D8_ok p hp)

private def D9 : List ℕ := [653339, 656891, 660449, 664019, 667577, 671189, 674813, 678451, 682079, 685747, 689431, 693127, 696833, 700561, 704303, 708061, 711829, 715613, 719413, 723227, 727049, 730889, 734743, 738589, 742457, 746353, 750229, 754157, 758101, 762061, 766021, 769999]

private theorem D9_ok : D9.all primeB = true := by decide +kernel

private theorem D9_prime : ∀ p ∈ D9, p.Prime :=
  fun p hp => primeB_sound (List.all_eq_true.1 D9_ok p hp)

private def rest4 : List ℕ := D0 ++ D1 ++ D2 ++ D3 ++ D4 ++ D5 ++ D6 ++ D7 ++ D8 ++ D9

private def chain4 : List ℕ := 2 :: rest4

private theorem rest4_prime : ∀ p ∈ rest4, p.Prime := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨D0_prime, D1_prime⟩, D2_prime⟩, D3_prime⟩, D4_prime⟩, D5_prime⟩, D6_prime⟩, D7_prime⟩, D8_prime⟩, D9_prime⟩

private theorem chain4_prime : ∀ p ∈ chain4, p.Prime := List.forall_mem_cons.2 ⟨Nat.prime_two, rest4_prime⟩

private theorem rest4_last : 769999 ∈ rest4 := List.mem_append_right _ (by simp [D9])

set_option maxRecDepth 100000 in
private theorem chain4_ok : pairsAll gapOK4 chain4 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem table4_ok : pairsAll tableOK4 chain4 = true := by decide +kernel

/-- **Erdős 699 for `3 i < j ≤ 4 i` and `i < 4000`, all `n`.** -/
theorem fin4 (n i j : ℕ) (hi : 1 ≤ i) (hi4 : i < 4000) (hj3 : 3 * i < j) (hc : j ≤ 4 * i)
    (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hij : i < j := by omega
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  have hfalse : ∀ {q : ℕ}, q.Prime → q ≤ n → n < q + i → False := by
    intro q hq hqn hw
    obtain ⟨p, hp, hip, hd⟩ := E699B3.window hi hij hjn hq hqn hw
    exact hcon p hp hip hd
  obtain ⟨c, hc2, hcpi, hpow⟩ := E699B3.counting hi hij hjn hcon
  have hn0 : 0 < n := by omega
  have hsq := E699B3.sq_bound hn0 hi hc2 hpow
  have hnX : n < 769999 := by
    by_cases h300 : 300 ≤ i
    · have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 h300)
      have h57 := E699B3.seven_bound hn0 hi h7c hpow
      have : n ^ 5 < 769999 ^ 5 :=
        calc n ^ 5 ≤ j ^ 7 := h57
          _ ≤ 15996 ^ 7 := Nat.pow_le_pow_left (by omega) 7
          _ < 769999 ^ 5 := by norm_num
      exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 this
    · by_cases h33 : 33 ≤ i
      · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (E699B3.prime_bound h33)
        have hcube := E699B3.cube_bound hn0 hi h3c hpow
        have : n ^ 2 < 769999 ^ 2 :=
          calc n ^ 2 ≤ j ^ 3 := hcube
            _ ≤ 1196 ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ < 769999 ^ 2 := by norm_num
        exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 this
      · have : j ^ 2 ≤ 128 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
  by_cases h33 : i ≤ 33
  · have hpc : n ^ (i - Nat.primeCounting' i) ≤ j ^ i := by
      have hci : c ≤ i := by omega
      have h1 : n ^ c * n ^ (i - c) ≤ n ^ c * j ^ i := by
        rw [← pow_add, Nat.add_sub_cancel' hci]; exact hpow
      have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hn0)
      exact le_trans (Nat.pow_le_pow_right hn0 (by omega)) h2
    have hbd := bound33_ok i (by omega) hi
    rw [pcT_ok i (by omega)] at hbd
    have hn1626 : n < 1626 := by
      have hlt : n ^ (i - Nat.primeCounting' i) < 1626 ^ (i - Nat.primeCounting' i) :=
        calc n ^ (i - Nat.primeCounting' i) ≤ j ^ i := hpc
          _ ≤ (4 * i) ^ i := Nat.pow_le_pow_left hc i
          _ < 1626 ^ (i - Nat.primeCounting' i) := hbd.2
      exact (Nat.pow_lt_pow_iff_left hbd.1.ne').1 hlt
    obtain ⟨a, ha, b, han, hnb, hab⟩ := cover tableOK4 n rest4 2 table4_ok (by omega)
      ⟨769999, rest4_last, hnX⟩
    have hap := chain4_prime a ha
    by_cases hw : n < a + i
    · exact hfalse hap han hw
    · have hwit := tableOK4_sound hab han hnb hi h33 (by omega) (by omega) hj3 hc hjn hsq hpc
      obtain ⟨p, hp, hip, hd⟩ := witnessB_sound W61_prime (by omega) (by omega) hwit
      exact hcon p hp hip hd
  · obtain ⟨a, ha, b, han, hnb, hab⟩ := cover gapOK4 n rest4 2 chain4_ok (by omega)
      ⟨769999, rest4_last, hnX⟩
    have hap := chain4_prime a ha
    by_cases hw : n < a + i
    · exact hfalse hap han hw
    · have hig : i ≤ b - a - 1 := by omega
      simp only [gapOK4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
      by_cases h300 : 300 ≤ i
      · have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 h300)
        have h57 := E699B3.seven_bound hn0 hi h7c hpow
        have hchain : a ^ 5 ≤ 16384 * (b - a - 1) ^ 7 :=
          calc a ^ 5 ≤ n ^ 5 := Nat.pow_le_pow_left han 5
            _ ≤ j ^ 7 := h57
            _ ≤ (4 * (b - a - 1)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
            _ = 16384 * (b - a - 1) ^ 7 := by ring
        rcases hab with (hg | ⟨⟨_, _⟩, hg⟩) | ⟨_, hg⟩ <;> omega
      · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (E699B3.prime_bound (by omega))
        have hcube := E699B3.cube_bound hn0 hi h3c hpow
        have hc1 : n ^ 2 ≤ 64 * (b - a - 1) ^ 3 :=
          calc n ^ 2 ≤ j ^ 3 := hcube
            _ ≤ (4 * (b - a - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ = 64 * (b - a - 1) ^ 3 := by ring
        have hc2' : n ^ 2 ≤ 1196 ^ 3 :=
          le_trans hcube (Nat.pow_le_pow_left (by omega) 3)
        have ha2 : a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left han 2
        rcases hab with (hg | ⟨⟨_, hg⟩, _⟩) | ⟨ha41, _⟩
        · omega
        · omega
        · have : 41362 ^ 2 < n ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
          omega

end E699H1
end

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3.H1 := by
  intro n i j hi hj3 hj4 hjn
  have hij : i < j := by omega
  by_cases hi4 : i < 4000
  · exact E699H1.fin4 n i j hi hi4 hj3 hj4 hjn
  · push_neg at hi4
    by_cases hi600 : i < 600000
    · by_cases hn16 : 16 * i < n
      · exact E699H1.tail16 n i j hi4 hij hjn hj4 hn16
      · push_neg at hn16
        obtain ⟨q, hq, hxq, hq16⟩ := E699H1.chain16_cover (n - i) (by omega) (by omega)
        exact E699B3.window hi hij hjn hq (by omega) (by omega)
    · push_neg at hi600
      by_cases hn11 : 11 * i < n
      · exact E699H1.tail11 n i j hi600 hij hjn hj4 hn11
      · push_neg at hn11
        obtain ⟨q, hq, hxq, hq11⟩ := E699H1.nagura11 (n - i) (by omega)
        exact E699B3.window hi hij hjn hq (by omega) (by omega)
