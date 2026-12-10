import OMAReductions.R_arxiv_2504_17184_R1
import Mathlib

/-!
# Prime witnesses for spherical stiff configurations

This proves H3 of the OMA reduction by @pmaster of the conjecture of Bannai, Kurihara
and Nozaki, formalized by @max-otc. The Chebyshev bounds and primality verifier
below are from @lastguru-net's accepted OMA proof of oeis-a396456.R1.H2
(https://github.com/lefttosolve2/open-math-agents/pull/236798), which credits
the earlier A357741 and A376118 proofs. The new interval exclusion, prime ladder
and derivative certificates discharge both alternatives of the original H3.
-/

section

/-! Uses the Chebyshev factorial weight inequalities developed in the checked A357741 rank proof. The new zero-mean weights and their pointwise bounds are verified in the kernel. -/

open Real Finset ArithmeticFunction

namespace A357741Chebyshev

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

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
def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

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

end A357741Chebyshev

namespace A357741Chebyshev

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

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
noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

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

end A357741Chebyshev

namespace A357741Chebyshev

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

end A357741Chebyshev

namespace A357741Chebyshev

end A357741Chebyshev

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace A357741Chebyshev

/-- A weight system: a list of pairs `(d, c)`, meaning `∑ c ⌊t/d⌋`. -/
abbrev Weights := List (ℕ × ℤ)

def fW : Weights → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW W k

noncomputable def CW : Weights → ℕ → ℝ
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
abbrev Runs := List (ℕ × ℕ × ℕ)

def hR : Runs → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR R k

noncomputable def SR : Runs → ℕ → ℝ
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

end A357741Chebyshev

namespace A357741Chebyshev

noncomputable def gW : Weights → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g (N / p.1) + gW W N

noncomputable def meanW : Weights → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW W

noncomputable def KW : Weights → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW W

noncomputable def absW : Weights → ℝ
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

end A357741Chebyshev

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace A357741Chebyshev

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

end A357741Chebyshev

namespace A357741Chebyshev

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end A357741Chebyshev

namespace A357741Chebyshev

/-- Generic prime chain with ratio `u / v`. -/
def chainR (u v : ℕ) : ℕ → List ℕ → Bool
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

end A357741Chebyshev

/-! ## Interval `(x, 8x/7]` (tag 7): one bootstrap round, weights on divisors of 420 -/

namespace A357741Chebyshev

theorem log_20 : Real.log 20 = Real.log 2 + Real.log 2 + Real.log 5 := by
  rw [show (20 : ℝ) = 2 * 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_420 : Real.log 420 = Real.log 2 + Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (420 : ℝ) = 2 * 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

def WU7 : Weights := [(1, 1), (2, -1), (3, -1), (5, -1), (7, -1), (10, 1), (14, 1), (20, -1), (21, 1), (30, 1), (42, -1), (420, -1)]
def WL7 : Weights := [(1, 3), (2, -3), (3, -3), (5, -3), (6, 2), (7, -3), (10, 1), (14, 1), (21, 1), (35, 1), (42, -1), (70, -2), (105, -1), (210, 2)]
def RU7a : Runs := [(1, 6, 1)]
def RU7 : Runs := [(1, 6, 1), (13, 15, 1), (29, 35, 1), (31, 36, 1)]
def RL7 : Runs := [(1, 13, 2), (6, 11, 1), (14, 17, 2), (15, 17, 1), (15, 19, 2), (20, 23, 1), (20, 40, 1), (24, 29, 1)]

theorem WU7_pos : ∀ p ∈ WU7, 1 ≤ p.1 := by decide
theorem WU7_pos0 : ∀ p ∈ WU7, 0 < p.1 := by decide
theorem WU7_dvd : ∀ p ∈ WU7, p.1 ∣ 420 := by decide
set_option maxRecDepth 100000 in
theorem WU7_mean : fW WU7 420 = 0 := by decide

theorem WL7_pos : ∀ p ∈ WL7, 1 ≤ p.1 := by decide
theorem WL7_pos0 : ∀ p ∈ WL7, 0 < p.1 := by decide
theorem WL7_dvd : ∀ p ∈ WL7, p.1 ∣ 420 := by decide
set_option maxRecDepth 100000 in
theorem WL7_mean : fW WL7 420 = 0 := by decide

theorem RU7a_ok : ∀ r ∈ RU7a, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

theorem RU7_ok : ∀ r ∈ RU7, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

theorem RL7_ok : ∀ r ∈ RL7, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

set_option maxRecDepth 100000 in
theorem ptU7a : ∀ k, 1 ≤ k → hR RU7a k ≤ fW WU7 k :=
  upper_pt WU7 RU7a 420 6 (by norm_num) WU7_dvd WU7_mean (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem ptU7 : ∀ k, 1 ≤ k → hR RU7 k ≤ fW WU7 k :=
  upper_pt WU7 RU7 420 36 (by norm_num) WU7_dvd WU7_mean (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem ptL7 : ∀ k, 1 ≤ k → fW WL7 k + hR RL7 k ≤ 5 :=
  lower_pt WL7 RL7 5 420 40 (by norm_num) WL7_dvd WL7_mean (by decide) (by decide) (by decide)

theorem absW_WU7 : absW WU7 = 12 := by simp [absW, WU7]; norm_num
theorem absW_WL7 : absW WL7 = 27 := by simp [absW, WL7]; norm_num

theorem KW_WU7_le : KW WU7 ≤ ((8887 : ℝ) / 10000) := by
  simp only [KW, WU7]
  push_cast
  simp only [Real.log_one, log_6, log_10, log_14, log_20, log_21, log_30, log_35, log_42, log_70, log_105, log_210, log_420]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

theorem KW_WL7_ge : ((1439579 : ℝ) / 500000) ≤ KW WL7 := by
  simp only [KW, WL7]
  push_cast
  simp only [Real.log_one, log_6, log_10, log_14, log_20, log_21, log_30, log_35, log_42, log_70, log_105, log_210, log_420]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

set_option maxHeartbeats 4000000 in
theorem S_le_U0_7 (N : ℕ) : S N ≤ ((21329 : ℝ) / 20000) * N + 37 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct WU7 RU7a WU7_pos0 RU7a_ok ptU7a N
  simp only [SR, RU7a, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hs
  have hc := (CW_bounds WU7 420 (by norm_num) WU7_dvd WU7_pos WU7_mean N hN).2
  rw [absW_WU7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WU7_le hN0
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hc hK ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem S_ge_L1_7 (N : ℕ) : ((11699 : ℝ) / 12500) * N - 66 * Real.sqrt N ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := lower_struct WL7 RL7 5 WL7_pos0 RL7_ok ptL7 N
  simp only [SR, RL7, Nat.div_one, add_zero] at hs
  have hc := (CW_bounds WL7 420 (by norm_num) WL7_dvd WL7_pos WL7_mean N hN).1
  rw [absW_WL7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WL7_ge hN0
  have i6 := S_ge (N / 6)
  have a6 : ((92129 : ℝ) / 100000) * ((N / 6 : ℕ) : ℝ) ≤ A * ((N / 6 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i14 := S_ge (N / 14)
  have a14 : ((92129 : ℝ) / 100000) * ((N / 14 : ℕ) : ℝ) ≤ A * ((N / 14 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i15 := S_ge (N / 15)
  have a15 : ((92129 : ℝ) / 100000) * ((N / 15 : ℕ) : ℝ) ≤ A * ((N / 15 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i20 := S_ge (N / 20)
  have a20 : ((92129 : ℝ) / 100000) * ((N / 20 : ℕ) : ℝ) ≤ A * ((N / 20 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i24 := S_ge (N / 24)
  have a24 : ((92129 : ℝ) / 100000) * ((N / 24 : ℕ) : ℝ) ≤ A * ((N / 24 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have u11 := S_le_U0_7 (N / 11)
  have u13 := S_le_U0_7 (N / 13)
  have u17 := S_le_U0_7 (N / 17)
  have u19 := S_le_U0_7 (N / 19)
  have u23 := S_le_U0_7 (N / 23)
  have u29 := S_le_U0_7 (N / 29)
  have u40 := S_le_U0_7 (N / 40)
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m11 : ((N / 11 : ℕ) : ℝ) ≤ (N : ℝ) / 11 := by
    have := floor_le N 11; push_cast at this; exact this
  have q11 : Real.sqrt ((N / 11 : ℕ) : ℝ) ≤ ((3017 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m13 : ((N / 13 : ℕ) : ℝ) ≤ (N : ℝ) / 13 := by
    have := floor_le N 13; push_cast at this; exact this
  have q13 : Real.sqrt ((N / 13 : ℕ) : ℝ) ≤ ((111 : ℝ) / 400) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m14 : ((N / 14 : ℕ) : ℝ) ≤ (N : ℝ) / 14 := by
    have := floor_le N 14; push_cast at this; exact this
  have q14 : Real.sqrt ((N / 14 : ℕ) : ℝ) ≤ ((1337 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m15 : ((N / 15 : ℕ) : ℝ) ≤ (N : ℝ) / 15 := by
    have := floor_le N 15; push_cast at this; exact this
  have q15 : Real.sqrt ((N / 15 : ℕ) : ℝ) ≤ ((2583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m17 : ((N / 17 : ℕ) : ℝ) ≤ (N : ℝ) / 17 := by
    have := floor_le N 17; push_cast at this; exact this
  have q17 : Real.sqrt ((N / 17 : ℕ) : ℝ) ≤ ((2427 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m19 : ((N / 19 : ℕ) : ℝ) ≤ (N : ℝ) / 19 := by
    have := floor_le N 19; push_cast at this; exact this
  have q19 : Real.sqrt ((N / 19 : ℕ) : ℝ) ≤ ((287 : ℝ) / 1250) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m20 : ((N / 20 : ℕ) : ℝ) ≤ (N : ℝ) / 20 := by
    have := floor_le N 20; push_cast at this; exact this
  have q20 : Real.sqrt ((N / 20 : ℕ) : ℝ) ≤ ((1119 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m23 : ((N / 23 : ℕ) : ℝ) ≤ (N : ℝ) / 23 := by
    have := floor_le N 23; push_cast at this; exact this
  have q23 : Real.sqrt ((N / 23 : ℕ) : ℝ) ≤ ((2087 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m24 : ((N / 24 : ℕ) : ℝ) ≤ (N : ℝ) / 24 := by
    have := floor_le N 24; push_cast at this; exact this
  have q24 : Real.sqrt ((N / 24 : ℕ) : ℝ) ≤ ((2043 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m29 : ((N / 29 : ℕ) : ℝ) ≤ (N : ℝ) / 29 := by
    have := floor_le N 29; push_cast at this; exact this
  have q29 : Real.sqrt ((N / 29 : ℕ) : ℝ) ≤ ((929 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m40 : ((N / 40 : ℕ) : ℝ) ≤ (N : ℝ) / 40 := by
    have := floor_le N 40; push_cast at this; exact this
  have q40 : Real.sqrt ((N / 40 : ℕ) : ℝ) ≤ ((1583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have g6 : (N : ℝ) / 6 - 1 < ((N / 6 : ℕ) : ℝ) := by
    have := cast_div_gt N 6; push_cast at this; exact this
  have l6 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 6)
  have g14 : (N : ℝ) / 14 - 1 < ((N / 14 : ℕ) : ℝ) := by
    have := cast_div_gt N 14; push_cast at this; exact this
  have l14 : Real.log ((N / 14 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 14)
  have g15 : (N : ℝ) / 15 - 1 < ((N / 15 : ℕ) : ℝ) := by
    have := cast_div_gt N 15; push_cast at this; exact this
  have l15 : Real.log ((N / 15 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 15)
  have g20 : (N : ℝ) / 20 - 1 < ((N / 20 : ℕ) : ℝ) := by
    have := cast_div_gt N 20; push_cast at this; exact this
  have l20 : Real.log ((N / 20 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 20)
  have g24 : (N : ℝ) / 24 - 1 < ((N / 24 : ℕ) : ℝ) := by
    have := cast_div_gt N 24; push_cast at this; exact this
  have l24 : Real.log ((N / 24 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 24)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hs hc hK ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem S_le_U1_7 (N : ℕ) : S N ≤ ((106253 : ℝ) / 100000) * N + 150 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct WU7 RU7 WU7_pos0 RU7_ok ptU7 N
  simp only [SR, RU7, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hs
  have hc := (CW_bounds WU7 420 (by norm_num) WU7_dvd WU7_pos WU7_mean N hN).2
  rw [absW_WU7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WU7_le hN0
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have i13 := S_ge_L1_7 (N / 13)
  have u15 := S_le_U0_7 (N / 15)
  have i29 := S_ge_L1_7 (N / 29)
  have u35 := S_le_U0_7 (N / 35)
  have i31 := S_ge_L1_7 (N / 31)
  have u36 := S_le_U0_7 (N / 36)
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m13 : ((N / 13 : ℕ) : ℝ) ≤ (N : ℝ) / 13 := by
    have := floor_le N 13; push_cast at this; exact this
  have q13 : Real.sqrt ((N / 13 : ℕ) : ℝ) ≤ ((111 : ℝ) / 400) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m15 : ((N / 15 : ℕ) : ℝ) ≤ (N : ℝ) / 15 := by
    have := floor_le N 15; push_cast at this; exact this
  have q15 : Real.sqrt ((N / 15 : ℕ) : ℝ) ≤ ((2583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m29 : ((N / 29 : ℕ) : ℝ) ≤ (N : ℝ) / 29 := by
    have := floor_le N 29; push_cast at this; exact this
  have q29 : Real.sqrt ((N / 29 : ℕ) : ℝ) ≤ ((929 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m31 : ((N / 31 : ℕ) : ℝ) ≤ (N : ℝ) / 31 := by
    have := floor_le N 31; push_cast at this; exact this
  have q31 : Real.sqrt ((N / 31 : ℕ) : ℝ) ≤ ((899 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m35 : ((N / 35 : ℕ) : ℝ) ≤ (N : ℝ) / 35 := by
    have := floor_le N 35; push_cast at this; exact this
  have q35 : Real.sqrt ((N / 35 : ℕ) : ℝ) ≤ ((423 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m36 : ((N / 36 : ℕ) : ℝ) ≤ (N : ℝ) / 36 := by
    have := floor_le N 36; push_cast at this; exact this
  have q36 : Real.sqrt ((N / 36 : ℕ) : ℝ) ≤ ((417 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have g13 : (N : ℝ) / 13 - 1 < ((N / 13 : ℕ) : ℝ) := by
    have := cast_div_gt N 13; push_cast at this; exact this
  have l13 : Real.log ((N / 13 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 13)
  have g29 : (N : ℝ) / 29 - 1 < ((N / 29 : ℕ) : ℝ) := by
    have := cast_div_gt N 29; push_cast at this; exact this
  have l29 : Real.log ((N / 29 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 29)
  have g31 : (N : ℝ) / 31 - 1 < ((N / 31 : ℕ) : ℝ) := by
    have := cast_div_gt N 31; push_cast at this; exact this
  have l31 : Real.log ((N / 31 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 31)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hs hc hK ⊢
  linarith

end A357741Chebyshev

/-! A packed certificate for all values of a periodic combination of floors. -/
namespace PackedFloor
open scoped BigOperators

def geom (b n : ℕ) : ℕ := (b^n-1)/(b-1)

theorem geom_mul (b n : ℕ) (hb : 1 < b) :
    (∑ k ∈ Finset.range n, b^k)*(b-1)+1 = b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.add_mul]
    calc
      _ = b^n+b^n*(b-1) := by omega
      _ = b^n*((b-1)+1) := by rw [Nat.mul_add,mul_one,Nat.add_comm]
      _ = b^(n+1) := by rw [Nat.sub_add_cancel (by omega : 1≤b),pow_succ]

theorem geom_spec (b n : ℕ) (hb : 1 < b) :
    geom b n = ∑ k ∈ Finset.range n, b^k := by
  unfold geom
  apply Nat.div_eq_of_eq_mul_left (by omega)
  have t := geom_mul b n hb
  omega

theorem slot_ofDigits {w : ℕ} (hw : 0<w) {xs : List ℕ}
    (hb : ∀ x∈xs,x<2^w) {i : ℕ} (hi : i<xs.length) {j : ℕ} (hj : j<w) :
    (Nat.ofDigits (2^w) xs).testBit (w*i+j) = xs[i].testBit j := by
  have hbase : 1 < 2^w := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hw.ne'
  have hm : (Nat.ofDigits (2^w) xs) / (2^w)^i = Nat.ofDigits (2^w) (xs.drop i) :=
    Nat.ofDigits_div_pow_eq_ofDigits_drop i (by positivity) xs hb
  have hp : (Nat.ofDigits (2^w) xs) >>> (w*i) = Nat.ofDigits (2^w) (xs.drop i) := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul]
    exact hm
  rw [← Nat.testBit_shiftRight, hp]
  have hd : 0 < (xs.drop i).length := by simp; omega
  obtain ⟨x, tl, eq⟩ : ∃ x tl, xs.drop i = x::tl := by
    cases e : xs.drop i with
    | nil => simp [e] at hd
    | cons x tl => exact ⟨x,tl,rfl⟩
  rw [eq]
  have mask := Nat.testBit_mod_two_pow (Nat.ofDigits (2^w) (x::tl)) w j
  simp only [hj,decide_true,Bool.true_and] at mask
  rw [← mask,Nat.ofDigits_mod_eq_head!]
  change (x%2^w).testBit j = _
  have he : x = xs[i] := by
    calc
      x = (xs.drop i)[0] := by simp [eq]
      _ = xs[i] := by simp
  rw [he,Nat.testBit_mod_two_pow]
  simp [hj]

private theorem pack_range (b P : ℕ) (f : ℕ→ℕ) :
    Nat.ofDigits b ((List.range P).map f) = ∑ k ∈ Finset.range P, f k*b^k := by
  induction P with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,Nat.ofDigits_append,Finset.sum_range_succ,ih]
    simp [Nat.mul_comm]

abbrev Weights := List (ℕ×ℤ)

def floorValue : Weights → ℕ → ℤ
  | [],_ => 0
  | (d,c)::W,k => c*((k/d:ℕ):ℤ)+floorValue W k

private theorem range_word (P w : ℕ) (f : ℕ→ℤ)
    (hf : ∀ i<P, 0≤(2^w:ℕ)+(f i) ∧ (2^w:ℕ)+(f i)<(2^(w+1):ℕ)) :
    ∀ x ∈ (List.range P).map (fun i => ((2^w:ℕ)+f i).toNat), x<2^(w+1) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have b := hf i (List.mem_range.mp hi)
  exact_mod_cast (Int.toNat_of_nonneg b.1).trans_lt b.2

/-- The mask sets exactly the test bit of each digit of the packed value. -/
def markers (P w : ℕ) : ℕ := geom (2^(w+1)) P * 2^w

def totalAbs : Weights → ℕ
  | [] => 0
  | (_,c)::W => c.natAbs+totalAbs W

theorem abs_floorValue (W : Weights) (k : ℕ) :
    |floorValue W k| ≤ (totalAbs W : ℤ)*(k:ℤ) := by
  induction W with
  | nil => simp [floorValue,totalAbs]
  | cons p W ih =>
    rcases p with ⟨d,c⟩
    have small : ((k/d:ℕ):ℤ) ≤ k := by exact_mod_cast Nat.div_le_self k d
    simp only [floorValue,totalAbs,Int.natCast_add,Int.natCast_natAbs,add_mul]
    apply le_trans (abs_add_le ..)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((k/d:ℕ):ℤ))]
    exact add_le_add (mul_le_mul_of_nonneg_left small (abs_nonneg c)) ih

/-- Force arithmetic to a literal before reusing a packed vector. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k+1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def withInt {α : Type} (m : ℤ) (f : ℤ → α) : α :=
  match m with
  | .ofNat n => withVal n (fun v => f (.ofNat v))
  | .negSucc n => withVal n (fun v => f (.negSucc v))

theorem withInt_eq {α : Type} (m : ℤ) (f : ℤ → α) : withInt m f = f m := by cases m <;> rfl

/-- Geometric series of a power of two, using only linear-size shifts. -/
def binaryGeom (s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1,n =>
    if n = 0 then 0 else
      let q := n/2
      withVal (binaryGeom s fuel q) fun h =>
      withVal (h+(h <<< (s*q))) fun v =>
      if n%2=0 then v else v+(1 <<< (s*(2*q)))

/-- Packed changes of `⌊k/d⌋` at the points `a+1` through `a+len`. -/
def sliceDelta (s a len d : ℕ) : ℕ :=
  let count := (a+len)/d-a/d
  if count=0 then 0 else
    let first := d-a%d
    binaryGeom (s*d) 20 count <<< (s*first)

def sliceDeltas (s a len : ℕ) : Weights → ℤ → ℤ
  | [],v => v
  | (d,c)::W,v => withVal (sliceDelta s a len d) fun t =>
      withInt (v+c*(t:ℤ)) (sliceDeltas s a len W)

def sliceSigned (s a len : ℕ) (c : ℤ) (W : Weights) : ℤ :=
  withInt (c+floorValue W (a+len)) fun endV =>
  withInt (c+floorValue W a) fun startV =>
  withInt (sliceDeltas s a len W 0) fun D =>
  ((endV <<< (s*len)) - startV - D)/((1 <<< s)-1)

def sliceOK (a len w : ℕ) (c : ℤ) (W : Weights) : Bool :=
  withVal (binaryGeom (w+1) 20 len <<< w) fun M =>
  withVal (((M:ℤ)+sliceSigned (w+1) a len c W).toNat) fun X =>
  X &&& M == M

private theorem binaryGeom_spec (s fuel n : ℕ) (hn : n<2^fuel) :
    binaryGeom s fuel n = ∑ k ∈ Finset.range n, (2^s)^k := by
  induction fuel generalizing n with
  | zero =>
    have e : n=0 := by simpa using hn
    simp [e,binaryGeom]
  | succ fuel ih =>
    by_cases h0 : n=0
    · simp [binaryGeom,h0]
    rw [binaryGeom,if_neg h0,withVal_eq,withVal_eq]
    let q := n/2
    have hq : q < 2^fuel := by
      rw [pow_succ] at hn
      dsimp [q]
      omega
    change (ite (n%2=0) (binaryGeom s fuel q+(binaryGeom s fuel q <<< (s*q)))
      (binaryGeom s fuel q+(binaryGeom s fuel q <<< (s*q))+(1 <<< (s*(2*q))))) = _
    rw [ih q hq]
    simp only [Nat.shiftLeft_eq,pow_mul,one_mul]
    have twice : (∑ k ∈ Finset.range (q+q), (2^s)^k) =
        (∑ k ∈ Finset.range q, (2^s)^k) + (∑ k ∈ Finset.range q, (2^s)^k)*(2^s)^q := by
      rw [Finset.sum_range_add,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add,mul_comm]
    rw [← twice]
    by_cases h : n%2=0
    · rw [if_pos h]
      have eq : q+q=n := by dsimp [q]; omega
      rw [eq]
    · rw [if_neg h]
      have eq : q+q+1=n := by dsimp [q]; omega
      rw [← eq, Finset.sum_range_succ]
      have e : 2*q=q+q := by omega
      rw [←pow_mul,e]

private theorem sliceDelta_spec (s a len d : ℕ) (hLen : len<2^20) (hd : 0<d) :
    sliceDelta s a len d = ∑ i ∈ Finset.range len,
      if d∣a+i+1 then (2^s)^(i+1) else 0 := by
  let count := (a+len)/d-a/d
  let first := d-a%d
  have hfirst : 0<first := Nat.sub_pos_of_lt (Nat.mod_lt _ hd)
  have hcount : count≤len := by
    dsimp [count]
    rw [Nat.add_div hd]
    have half : len/d ≤ len := Nat.div_le_self _ _
    split <;> rename_i h
    · have hpos : 0<len%d := by have := Nat.mod_lt a hd; omega
      have hm := Nat.div_add_mod len d
      have hmul := Nat.le_mul_of_pos_right (len/d) hd
      rw [Nat.mul_comm (len/d) d] at hmul
      omega
    · omega
  have lower : a/d≤(a+len)/d := Nat.div_le_div_right (Nat.le_add_right _ _)
  have atFirst : a+first=(a/d+1)*d := by
    have a1 := Nat.div_add_mod a d
    have a2 := Nat.mod_lt a hd
    dsimp [first]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d) d]
    omega
  have atTerm (j : ℕ) : a+(first+j*d)=(a/d+1+j)*d := by
    rw [← Nat.add_assoc,atFirst,Nat.add_mul (a/d+1) j d]
  have bounds (j : ℕ) : first+j*d≤len ↔ j<count := by
    have h := Nat.le_div_iff_mul_le (x:=a/d+1+j) (y:=a+len) hd
    rw [← atTerm] at h
    dsimp [count]
    omega
  have bij : (∑ j ∈ Finset.range count, (2^s)^(first+j*d)) =
      ∑ i ∈ (Finset.range len).filter (fun i => d∣a+i+1), (2^s)^(i+1) := by
    refine Finset.sum_bij (fun j _ => first+j*d-1) ?_ ?_ ?_ ?_
    · intro j hj
      have hle := (bounds j).2 (Finset.mem_range.mp hj)
      have ek : first+j*d-1+1=first+j*d := by omega
      rw [Finset.mem_filter,Finset.mem_range]
      refine ⟨by omega,?_⟩
      rw [Nat.add_assoc,ek,atTerm]
      exact dvd_mul_left _ _
    · intro j hj i hi eq
      have mulEq : j*d=i*d := by omega
      exact Nat.eq_of_mul_eq_mul_right hd mulEq
    · intro i hi
      rw [Finset.mem_filter,Finset.mem_range] at hi
      obtain ⟨J,hJ⟩ := hi.2
      rw [Nat.mul_comm d J] at hJ
      have hJ' : a/d<J := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
      let j := J-(a/d+1)
      have hJ'' : a/d+1+j=J := by dsimp [j]; omega
      have val := atTerm j
      rw [hJ'',←hJ] at val
      exact ⟨j,Finset.mem_range.mpr ((bounds j).1 (by omega)),by omega⟩
    · intro j hj
      congr 1
      omega
  rw [← Finset.sum_filter,← bij]
  change (ite (count=0) 0 (binaryGeom (s*d) 20 count <<< (s*first))) = _
  by_cases h0 : count=0
  · simp [h0]
  · rw [if_neg h0,binaryGeom_spec _ _ _ (hcount.trans_lt hLen),Nat.shiftLeft_eq,pow_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add,pow_mul (2:ℕ) s first]
    simp only [←pow_mul]
    rw [show s*d*j=s*(j*d) by ring,mul_comm]

private def stepValue (W : Weights) (k : ℕ) : ℤ :=
  match W with
  | [] => 0
  | (d,c)::W => (if d∣k+1 then c else 0) + stepValue W k

private theorem stepValue_eq (W : Weights) (k : ℕ) :
    floorValue W (k+1) - floorValue W k = stepValue W k := by
  induction W with
  | nil => simp [floorValue,stepValue]
  | cons p W ih =>
    rcases p with ⟨d,c⟩
    simp only [floorValue,stepValue,Nat.succ_div]
    split <;> push_cast <;> linear_combination ih

private theorem sliceDeltas_spec (s a len : ℕ) (hLen : len<2^20) (W : Weights)
    (hW : ∀ p∈W, 0<p.1) (v : ℤ) :
    sliceDeltas s a len W v = v + ∑ i ∈ Finset.range len, stepValue W (a+i)*(2^s)^(i+1) := by
  induction W generalizing v with
  | nil => simp [sliceDeltas,stepValue]
  | cons p W ih =>
    rcases p with ⟨d,c⟩
    rw [sliceDeltas,withVal_eq,withInt_eq,ih (fun q hq => hW q (by simp [hq])),
      sliceDelta_spec s a len d hLen (hW (d,c) (by simp))]
    push_cast
    rw [add_assoc,add_right_inj,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [stepValue]
    split <;> push_cast <;> ring

private theorem difference_sum (b : ℤ) (f : ℕ→ℤ) (n : ℕ) :
    (b-1)*(∑ i ∈ Finset.range n, f i*b^i) =
      f n*b^n-f 0-(∑ i ∈ Finset.range n, (f (i+1)-f i)*b^(i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,pow_succ b n]
    linear_combination ih

private theorem sliceSigned_spec (s a len : ℕ) (hs : 0<s) (hl : len<2^20)
    (W : Weights) (hW : ∀ p∈W, 0<p.1) (c : ℤ) :
    sliceSigned s a len c W = ∑ i ∈ Finset.range len, (c+floorValue W (a+i))*(2^s)^i := by
  simp only [sliceSigned,withInt_eq]
  rw [sliceDeltas_spec s a len hl W hW]
  simp only [zero_add,Int.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,pow_mul]
  have e := difference_sum (2^s) (fun k => c+floorValue W (a+k)) len
  simp only [Nat.add_zero,←Nat.add_assoc,add_sub_add_left_eq_sub,stepValue_eq] at e
  rw [← e]
  have hb : (0:ℤ)<2^s-1 := by
    have ht : (1:ℤ)<2^s := one_lt_pow₀ (by decide : (1:ℤ)<2) hs.ne'
    omega
  push_cast [Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ)≤2) (n:=s))]
  exact Int.mul_ediv_cancel_left _ hb.ne'

/-- The selected high bits certify nonnegativity in all lanes of this slice. -/
theorem slice_nonnegative {P a len w : ℕ} {c : ℤ} {W : Weights}
    (hl : len<2^20) (hend : a+len≤P) (hW : ∀ p∈W, 0<p.1)
    (lim : c.natAbs+totalAbs W*P<2^w) (ok : sliceOK a len w c W = true)
    {k : ℕ} (lo : a≤k) (hi : k<a+len) : 0 ≤ c+floorValue W k := by
  let b := 2^(w+1)
  let f := fun j => c+floorValue W (a+j)
  let word := (List.range len).map (fun j => ((2^w:ℕ)+f j).toNat)
  have hw : 0<w+1 := by omega
  have hb : 1<b := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : w+1≠0)
  have hlim : ∀ j<len, 0≤(2^w:ℕ)+f j ∧ (2^w:ℕ)+f j < (2^(w+1):ℕ) := by
    intro j hj
    have bound := abs_floorValue W (a+j)
    have hle : (a+j:ℕ)≤P := by omega
    have he : |f j| ≤ ((c.natAbs+totalAbs W*P:ℕ):ℤ) := by
      dsimp only [f]
      push_cast
      exact (abs_add_le _ _).trans (add_le_add le_rfl (bound.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity))))
    have ht : ((c.natAbs+totalAbs W*P:ℕ):ℤ)<(2:ℤ)^w := by exact_mod_cast lim
    have bound' := abs_lt.mp (he.trans_lt ht)
    push_cast
    rw [pow_succ]
    change -((2:ℤ)^w) < f j ∧ f j < (2:ℤ)^w at bound'
    omega
  have hword : ((markers len w:ℤ)+ (∑ j ∈ Finset.range len, f j*(b:ℤ)^j)).toNat = Nat.ofDigits b word := by
    have e : (markers len w:ℤ)+(∑ j ∈ Finset.range len, f j*(b:ℤ)^j) = ((Nat.ofDigits b word:ℕ):ℤ) := by
      unfold markers
      change ((geom b len * 2^w:ℕ):ℤ)+_ = _
      unfold word
      rw [geom_spec b len hb, pack_range]
      push_cast
      rw [Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have z : 0 ≤ (2:ℤ)^w+f j := by
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using (hlim j (Finset.mem_range.mp hj)).1
      rw [Int.toNat_of_nonneg z]
      ring
    rw [e,Int.toNat_natCast]
  have markerWord : markers len w = Nat.ofDigits b ((List.range len).map (fun _ => 2^w)) := by
    rw [markers,pack_range]
    change geom b len*2^w = _
    rw [geom_spec b len hb,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros; ring
  have hmask : ∀ x ∈ (List.range len).map (fun _ => 2^w), x<2^(w+1) := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    rw [pow_succ]
    have hp : (0:ℕ)<2^w := by positivity
    omega
  let i := k-a
  have ix0 : i<len := by dsimp [i]; omega
  have htest : (markers len w).testBit ((w+1)*i+w) = true := by
    rw [markerWord,slot_ofDigits hw hmask (by simpa using ix0) (Nat.lt_succ_self w)]
    simp [Nat.testBit_two_pow]
  have hmarker : binaryGeom (w+1) 20 len <<< w = markers len w := by
    rw [Nat.shiftLeft_eq,binaryGeom_spec _ _ _ hl, markers,geom_spec _ _ hb]
  simp only [sliceOK,withVal_eq,hmarker,sliceSigned_spec _ _ _ hw hl W hW c] at ok
  change ((markers len w:ℤ)+(∑ j ∈ Finset.range len, f j*(b:ℤ)^j)).toNat &&& markers len w == markers len w at ok
  rw [hword, beq_iff_eq] at ok
  have htest' := congrArg (fun x : ℕ => x.testBit ((w+1)*i+w)) ok
  simp only [Nat.testBit_and,htest,Bool.and_true] at htest'
  have ix : i<word.length := by simpa [word] using ix0
  have zz : ∀ x∈word, x<2^(w+1) := range_word len w f hlim
  rw [slot_ofDigits hw zz ix (by omega)] at htest'
  have good := Nat.ge_two_pow_of_testBit htest'
  have eq : word[i] = ((2^w:ℕ)+ f i).toNat := by simp [word]
  rw [eq] at good
  have good' : (2^w:ℕ) ≤ (((2^w:ℕ)+f i).toNat : ℤ) := by exact_mod_cast good
  rw [Int.toNat_of_nonneg (hlim i ix0).1] at good'
  have ei : a+i=k := by dsimp [i]; omega
  have hf : 0 ≤ f i := by omega
  simpa only [f,ei] using hf

end PackedFloor

namespace A396456Interval
open Real Finset A357741Chebyshev

structure LogEntry where
  d : ℕ
  c : ℤ
  e2 : ℕ
  e3 : ℕ
  e5 : ℕ
  e7 : ℕ
  e11 : ℕ
  e13 : ℕ

def asWeight (e : LogEntry) : ℕ×ℤ := (e.d,e.c)

def valid (e : LogEntry) : Bool :=
  decide (e.d=2^e.e2*3^e.e3*5^e.e5*7^e.e7*11^e.e11*13^e.e13)

theorem logEntry (e : LogEntry) (h : valid e = true) :
    Real.log (e.d:ℝ) = e.e2*Real.log 2+e.e3*Real.log 3+e.e5*Real.log 5+
      e.e7*Real.log 7+e.e11*Real.log 11+e.e13*Real.log 13 := by
  have t := of_decide_eq_true h
  rw [t]
  push_cast
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]

def logCoeff (ex : LogEntry → ℕ) : List LogEntry → ℚ
  | [] => 0
  | e::es => - (e.c:ℚ)*ex e/e.d+logCoeff ex es

theorem KW_expand (E : List LogEntry) (ok : E.all valid = true) :
    KW (E.map asWeight) = (logCoeff LogEntry.e2 E:ℝ)*Real.log 2+
      (logCoeff LogEntry.e3 E:ℝ)*Real.log 3+(logCoeff LogEntry.e5 E:ℝ)*Real.log 5+
      (logCoeff LogEntry.e7 E:ℝ)*Real.log 7+(logCoeff LogEntry.e11 E:ℝ)*Real.log 11+
      (logCoeff LogEntry.e13 E:ℝ)*Real.log 13 := by
  induction E with
  | nil => simp [KW,logCoeff]
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [List.map_cons,KW,asWeight,ih ok.2,logCoeff]
    rw [logEntry e ok.1]
    push_cast
    ring

theorem absW_eq (W : Weights) : absW W = (PackedFloor.totalAbs W : ℝ) := by
  induction W with
  | nil => simp [absW,PackedFloor.totalAbs]
  | cons p W ih =>
    rcases p with ⟨d,c⟩
    simp only [absW,PackedFloor.totalAbs,ih,Nat.cast_add]
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

theorem floor_eq (W : Weights) (k : ℕ) : PackedFloor.floorValue W k = fW W k := by
  induction W with
  | nil => rfl
  | cons p W ih => rcases p with ⟨d,c⟩; simp [PackedFloor.floorValue,fW,ih]

def negWeights (W : Weights) : Weights := W.map (fun p => (p.1,-p.2))

theorem floor_neg (W : Weights) (k : ℕ) : fW (negWeights W) k = -fW W k := by
  induction W with
  | nil => simp [negWeights,fW]
  | cons p W ih =>
    simp only [negWeights,List.map_cons, fW,neg_mul] at ih ⊢
    rw [ih]
    ring


end A396456Interval

namespace A396456Interval
open A357741Chebyshev

def P : ℕ := 720720

theorem log2_small : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_large : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log3_small : (549306123/500000000 : ℝ) ≤ Real.log 3 := by
  have h := (log_pow_ratio 3 53 84 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log3_large : Real.log 3 ≤ (274653083/250000000 : ℝ) := by
  have h := (log_pow_ratio 3 53 84 (by decide)).2
  norm_num at h
  linarith [log2_large]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log5_small : (1609437751/1000000000 : ℝ) ≤ Real.log 5 := by
  have h := (log_pow_ratio 5 59 137 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log5_large : Real.log 5 ≤ (1609438073/1000000000 : ℝ) := by
  have h := (log_pow_ratio 5 59 137 (by decide)).2
  norm_num at h
  linarith [log2_large]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log7_small : (972954717/500000000 : ℝ) ≤ Real.log 7 := by
  have h := (log_pow_ratio 7 26 73 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log7_large : Real.log 7 ≤ (1945910861/1000000000 : ℝ) := by
  have h := (log_pow_ratio 7 26 73 (by decide)).2
  norm_num at h
  linarith [log2_large]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log11_small : (74934227/31250000 : ℝ) ≤ Real.log 11 := by
  have h := (log_pow_ratio 11 37 128 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log11_large : Real.log 11 ≤ (1198947641/500000000 : ℝ) := by
  have h := (log_pow_ratio 11 37 128 (by decide)).2
  norm_num at h
  linarith [log2_large]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log13_small : (2564948891/1000000000 : ℝ) ≤ Real.log 13 := by
  have h := (log_pow_ratio 13 10 37 (by decide)).1
  norm_num at h
  linarith [log2_small]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem log13_large : Real.log 13 ≤ (102597993/40000000 : ℝ) := by
  have h := (log_pow_ratio 13 10 37 (by decide)).2
  norm_num at h
  linarith [log2_large]
def entriesL : List LogEntry := [
  ⟨1,16777216,0,0,0,0,0,0⟩,
  ⟨2,-16777216,1,0,0,0,0,0⟩,
  ⟨3,-16777216,0,1,0,0,0,0⟩,
  ⟨5,-16777216,0,0,1,0,0,0⟩,
  ⟨6,16777216,1,1,0,0,0,0⟩,
  ⟨7,-16777216,0,0,0,1,0,0⟩,
  ⟨10,16777216,1,0,1,0,0,0⟩,
  ⟨11,-16777216,0,0,0,0,1,0⟩,
  ⟨13,-16777216,0,0,0,0,0,1⟩,
  ⟨14,16777216,1,0,0,1,0,0⟩,
  ⟨15,16777216,0,1,1,0,0,0⟩,
  ⟨16,-16777216,4,0,0,0,0,0⟩,
  ⟨18,-16777216,1,2,0,0,0,0⟩,
  ⟨21,16777216,0,1,0,1,0,0⟩,
  ⟨26,16777216,1,0,0,0,0,1⟩,
  ⟨28,-16777216,2,0,0,1,0,0⟩,
  ⟨30,-33554432,1,1,1,0,0,0⟩,
  ⟨33,33554432,0,1,0,0,1,0⟩,
  ⟨35,16777216,0,0,1,1,0,0⟩,
  ⟨39,16777216,0,1,0,0,0,1⟩,
  ⟨40,-16777216,3,0,1,0,0,0⟩,
  ⟨42,-33554432,1,1,0,1,0,0⟩,
  ⟨44,16777216,2,0,0,0,1,0⟩,
  ⟨45,-16777216,0,2,1,0,0,0⟩,
  ⟨48,16777216,4,1,0,0,0,0⟩,
  ⟨52,-16777216,2,0,0,0,0,1⟩,
  ⟨55,33554432,0,0,1,0,1,0⟩,
  ⟨65,33554432,0,0,1,0,0,1⟩,
  ⟨66,-33554432,1,1,0,0,1,0⟩,
  ⟨70,-33554432,1,0,1,1,0,0⟩,
  ⟨77,16777216,0,0,0,1,1,0⟩,
  ⟨78,-33554432,1,1,0,0,0,1⟩,
  ⟨80,16777216,4,0,1,0,0,0⟩,
  ⟨84,33554432,2,1,0,1,0,0⟩,
  ⟨88,-16777216,3,0,0,0,1,0⟩,
  ⟨90,33554432,1,2,1,0,0,0⟩,
  ⟨91,16777216,0,0,0,1,0,1⟩,
  ⟨99,-50331648,0,2,0,0,1,0⟩,
  ⟨104,16777216,3,0,0,0,0,1⟩,
  ⟨105,-33554432,0,1,1,1,0,0⟩,
  ⟨110,-16777216,1,0,1,0,1,0⟩,
  ⟨112,16777216,4,0,0,1,0,0⟩,
  ⟨120,33554432,3,1,1,0,0,0⟩,
  ⟨126,16777216,1,2,0,1,0,0⟩,
  ⟨130,-33554432,1,0,1,0,0,1⟩,
  ⟨132,-16777216,2,1,0,0,1,0⟩,
  ⟨140,33554432,2,0,1,1,0,0⟩,
  ⟨143,16777216,0,0,0,0,1,1⟩,
  ⟨156,16777216,2,1,0,0,0,1⟩,
  ⟨165,-50331648,0,1,1,0,1,0⟩,
  ⟨168,-16777216,3,1,0,1,0,0⟩,
  ⟨176,16777216,4,0,0,0,1,0⟩,
  ⟨180,-237369,2,2,1,0,0,0⟩,
  ⟨182,-50094279,1,0,0,1,0,1⟩,
  ⟨195,-33554432,0,1,1,0,0,1⟩,
  ⟨198,67108864,1,2,0,0,1,0⟩,
  ⟨208,23931650,4,0,0,0,0,1⟩,
  ⟨210,76731646,1,1,1,1,0,0⟩,
  ⟨220,-16777216,2,0,1,0,1,0⟩,
  ⟨231,-50331648,0,1,0,1,1,0⟩,
  ⟨234,16777216,1,2,0,0,0,1⟩,
  ⟨240,-33554432,4,1,1,0,0,0⟩,
  ⟨264,16777216,3,1,0,0,1,0⟩,
  ⟨273,-33554432,0,1,0,1,0,1⟩,
  ⟨280,-16777216,3,0,1,1,0,0⟩,
  ⟨286,-16777216,1,0,0,0,1,1⟩,
  ⟨308,24721765,2,0,0,1,1,0⟩,
  ⟨312,9622782,3,1,0,0,0,1⟩,
  ⟨315,32764317,0,2,1,1,0,0⟩,
  ⟨330,43177214,1,1,1,0,1,0⟩,
  ⟨336,-26399998,4,1,0,1,0,0⟩,
  ⟨360,-33317063,3,2,1,0,0,0⟩,
  ⟨364,50094279,2,0,0,1,0,1⟩,
  ⟨385,-50331648,0,0,1,1,1,0⟩,
  ⟨390,50331648,1,1,1,0,0,1⟩,
  ⟨396,16777216,2,2,0,0,1,0⟩,
  ⟨420,-50331648,2,1,1,1,0,0⟩,
  ⟨429,-83886080,0,1,0,0,1,1⟩,
  ⟨440,16777216,3,0,1,0,1,0⟩,
  ⟨455,-50331648,0,0,1,1,0,1⟩,
  ⟨462,50331648,1,1,0,1,1,0⟩,
  ⟨468,16777216,2,2,0,0,0,1⟩,
  ⟨495,50331648,0,2,1,0,1,0⟩,
  ⟨504,16777216,3,2,0,1,0,0⟩,
  ⟨520,33554432,3,0,1,0,0,1⟩,
  ⟨528,-16777216,4,1,0,0,1,0⟩,
  ⟨546,83886080,1,1,0,1,0,1⟩,
  ⟨560,-16777216,4,0,1,1,0,0⟩,
  ⟨572,-8023525,2,0,0,0,1,1⟩,
  ⟨585,-42308123,0,2,1,0,0,1⟩,
  ⟨616,-29894112,3,0,0,1,1,0⟩,
  ⟨624,-61936517,4,1,0,0,0,1⟩,
  ⟨630,-59164315,1,2,1,1,0,0⟩,
  ⟨660,23931650,2,1,1,0,1,0⟩,
  ⟨693,93508862,0,2,0,1,1,0⟩,
  ⟨715,-50331648,0,0,1,0,1,1⟩,
  ⟨720,33554432,4,2,1,0,0,0⟩,
  ⟨728,-16777216,3,0,0,1,0,1⟩,
  ⟨770,33554432,1,0,1,1,1,0⟩,
  ⟨780,7391802,2,1,1,0,0,1⟩,
  ⟨792,-7391802,3,2,0,0,1,0⟩,
  ⟨819,-40708866,0,2,0,1,0,1⟩,
  ⟨840,-9622782,3,1,1,1,0,0⟩,
  ⟨858,83886080,1,1,0,0,1,1⟩,
  ⟨880,16777216,4,0,1,0,1,0⟩,
  ⟨910,100663296,1,0,1,1,0,1⟩,
  ⟨924,-24721765,2,1,0,1,1,0⟩,
  ⟨936,-59954430,3,2,0,0,0,1⟩,
  ⟨990,-59954430,1,2,1,0,1,0⟩,
  ⟨1001,-39918751,0,0,0,1,1,1⟩,
  ⟨1008,-16777216,4,2,0,1,0,0⟩,
  ⟨1040,-50331648,4,0,1,0,0,1⟩,
  ⟨1092,-83886080,2,1,0,1,0,1⟩,
  ⟨1144,49191350,3,0,0,0,1,1⟩,
  ⟨1155,109827118,0,1,1,1,1,0⟩,
  ⟨1170,42308123,1,2,1,0,0,1⟩,
  ⟨1232,-28382085,4,0,0,1,1,0⟩,
  ⟨1260,-4934979,2,2,1,1,0,0⟩,
  ⟨1287,117203143,0,2,0,0,1,1⟩,
  ⟨1320,-16311191,3,1,1,0,1,0⟩,
  ⟨1365,93042837,0,1,1,1,0,1⟩,
  ⟨1386,-110286078,1,2,0,1,1,0⟩,
  ⟨1456,-33554432,4,0,0,1,0,1⟩,
  ⟨1540,-58276197,2,0,1,1,1,0⟩,
  ⟨1560,-100110549,3,1,1,0,0,1⟩,
  ⟨1584,-42702477,4,2,0,0,1,0⟩,
  ⟨1638,40471497,1,2,0,1,0,1⟩,
  ⟨1680,42939846,4,1,1,1,0,0⟩,
  ⟨1716,33791801,2,1,0,0,1,1⟩,
  ⟨1820,-40368527,2,0,1,1,0,1⟩,
  ⟨1848,29316405,3,1,0,1,1,0⟩,
  ⟨1872,62173885,4,2,0,0,0,1⟩,
  ⟨1980,30661837,2,2,1,0,1,0⟩,
  ⟨2002,-5051954,1,0,0,1,1,1⟩,
  ⟨2145,99873181,0,1,1,0,1,1⟩,
  ⟨2184,24721765,3,1,0,1,0,1⟩,
  ⟨2288,-115431123,4,0,0,0,1,1⟩,
  ⟨2310,-62614568,1,1,1,1,1,0⟩,
  ⟨2340,-56835332,2,2,1,0,0,1⟩,
  ⟨2520,68043693,3,2,1,1,0,0⟩,
  ⟨2574,-52661693,1,2,0,0,1,1⟩,
  ⟨2640,3634908,4,1,1,0,1,0⟩,
  ⟨2730,-193390755,1,1,1,1,0,1⟩,
  ⟨2772,-43729961,2,2,0,1,1,0⟩,
  ⟨2860,109476936,2,0,1,0,1,1⟩,
  ⟨3003,199667386,0,1,0,1,1,1⟩,
  ⟨3080,110786934,3,0,1,1,1,0⟩,
  ⟨3120,152186915,4,1,1,0,0,1⟩,
  ⟨3276,-16554441,2,2,0,1,0,1⟩,
  ⟨3432,-246034180,3,1,0,0,1,1⟩,
  ⟨3465,-124980174,0,2,1,1,1,0⟩,
  ⟨3640,-2808687,3,0,1,1,0,1⟩,
  ⟨3696,69917551,4,1,0,1,1,0⟩,
  ⟨3960,-71836728,3,2,1,0,1,0⟩,
  ⟨4004,-22059184,2,0,0,1,1,1⟩,
  ⟨4095,74650347,0,2,1,1,0,1⟩,
  ⟨4290,-10814753,1,1,1,0,1,1⟩,
  ⟨4368,30060318,4,1,0,1,0,1⟩,
  ⟨4620,1440865,2,1,1,1,1,0⟩,
  ⟨4680,167121411,3,2,1,0,0,1⟩,
  ⟨5005,110135188,0,0,1,1,1,1⟩,
  ⟨5040,-77180211,4,2,1,1,0,0⟩,
  ⟨5148,-89519611,2,2,0,0,1,1⟩,
  ⟨5460,128907365,2,1,1,1,0,1⟩,
  ⟨5544,34922255,3,2,0,1,1,0⟩,
  ⟨5720,-87338777,3,0,1,0,1,1⟩,
  ⟨6006,-212420132,1,1,0,1,1,1⟩,
  ⟨6160,-106423729,4,0,1,1,1,0⟩,
  ⟨6435,-31402428,0,2,1,0,1,1⟩,
  ⟨6552,-81631794,3,2,0,1,0,1⟩,
  ⟨6864,294844608,4,1,0,0,1,1⟩,
  ⟨6930,110603584,1,2,1,1,1,0⟩,
  ⟨7280,55742111,4,0,1,1,0,1⟩,
  ⟨7920,75162768,4,2,1,0,1,0⟩,
  ⟨8008,37583769,3,0,0,1,1,1⟩,
  ⟨8190,-8742756,1,2,1,1,0,1⟩,
  ⟨8580,-106642042,2,1,1,0,1,1⟩,
  ⟨9009,-141239482,0,2,0,1,1,1⟩,
  ⟨9240,-101052470,3,1,1,1,1,0⟩,
  ⟨9360,-167847357,4,2,1,0,0,1⟩,
  ⟨10010,84118049,1,0,1,1,1,1⟩,
  ⟨10296,126712871,3,2,0,0,1,1⟩,
  ⟨10920,170379491,3,1,1,1,0,1⟩,
  ⟨11088,-27812945,4,2,0,1,1,0⟩,
  ⟨11440,33272345,4,0,1,0,1,1⟩,
  ⟨12012,12188718,2,1,0,1,1,1⟩,
  ⟨12870,-128561768,1,2,1,0,1,1⟩,
  ⟨13104,72486851,4,2,0,1,0,1⟩,
  ⟨13860,7825898,2,2,1,1,1,0⟩,
  ⟨15015,-520644915,0,1,1,1,1,1⟩,
  ⟨16016,173072313,4,0,0,1,1,1⟩,
  ⟨16380,-3057625,2,2,1,1,0,1⟩,
  ⟨17160,347319993,3,1,1,0,1,1⟩,
  ⟨18018,157997219,1,2,0,1,1,1⟩,
  ⟨18480,155883924,4,1,1,1,1,0⟩,
  ⟨20020,-227794394,2,0,1,1,1,1⟩,
  ⟨20592,-62436185,4,2,0,0,1,1⟩,
  ⟨21840,-408822111,4,1,1,1,0,1⟩,
  ⟨24024,135742406,3,1,0,1,1,1⟩,
  ⟨25740,296143487,2,2,1,0,1,1⟩,
  ⟨27720,-66117128,3,2,1,1,1,0⟩,
  ⟨30030,354272728,1,1,1,1,1,1⟩,
  ⟨32760,-298989181,3,2,1,1,0,1⟩,
  ⟨34320,-406975139,4,1,1,0,1,1⟩,
  ⟨36036,-2384858,2,2,0,1,1,1⟩,
  ⟨40040,181385342,3,0,1,1,1,1⟩,
  ⟨45045,552524785,0,2,1,1,1,1⟩,
  ⟨48048,-261481577,4,1,0,1,1,1⟩,
  ⟨51480,-279751307,3,2,1,0,1,1⟩,
  ⟨55440,-205210049,4,2,1,1,1,0⟩,
  ⟨60060,419428800,2,1,1,1,1,1⟩,
  ⟨65520,352975679,4,2,1,1,0,1⟩,
  ⟨72072,102988063,3,2,0,1,1,1⟩,
  ⟨80080,-120913960,4,0,1,1,1,1⟩,
  ⟨90090,-439419110,1,2,1,1,1,1⟩,
  ⟨102960,539514330,4,2,1,0,1,1⟩,
  ⟨120120,-329239292,3,1,1,1,1,1⟩,
  ⟨144144,37585055,4,2,0,1,1,1⟩,
  ⟨180180,156481726,2,2,1,1,1,1⟩,
  ⟨240240,266537057,4,1,1,1,1,1⟩,
  ⟨360360,92158430,3,2,1,1,1,1⟩,
  ⟨720720,659612785,4,2,1,1,1,1⟩]

def WL : Weights := entriesL.map asWeight

def QL : ℕ := 16777217

def RL : Runs := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def entriesLOK : entriesL.all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def pairsLOK : ∀ p∈WL, 0<p.1 ∧ p.1∣P := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def meanLOK : fW WL P = 0 := by decide +kernel

theorem posL : ∀ p∈WL, 1≤p.1 := fun p hp => (pairsLOK p hp).1

theorem pos0L : ∀ p∈WL, 0<p.1 := posL

theorem divL : ∀ p∈WL, p.1∣P := fun p hp => (pairsLOK p hp).2

theorem runsLOK : ∀ r∈RL, 1≤r.1 ∧ r.1≤r.2.1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def absLExact : PackedFloor.totalAbs WL = 18066240568 := by decide +kernel

theorem absL : absW WL = 18066240568 := by rw [absW_eq,absLExact]; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def insideL : ∀ p∈negWeights WL, 0<p.1 ∧ p.1∣P := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def sizeL : QL+PackedFloor.totalAbs (negWeights WL)*P<2^54 := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL00 : PackedFloor.sliceOK 0 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL01 : PackedFloor.sliceOK 45045 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL02 : PackedFloor.sliceOK 90090 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL03 : PackedFloor.sliceOK 135135 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL04 : PackedFloor.sliceOK 180180 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL05 : PackedFloor.sliceOK 225225 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL06 : PackedFloor.sliceOK 270270 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL07 : PackedFloor.sliceOK 315315 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL08 : PackedFloor.sliceOK 360360 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL09 : PackedFloor.sliceOK 405405 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL10 : PackedFloor.sliceOK 450450 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL11 : PackedFloor.sliceOK 495495 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL12 : PackedFloor.sliceOK 540540 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL13 : PackedFloor.sliceOK 585585 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL14 : PackedFloor.sliceOK 630630 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskL15 : PackedFloor.sliceOK 675675 45045 54 (QL:ℤ) (negWeights WL) = true := by decide +kernel

theorem allL :
    ∀ k<P, 0 ≤ (QL:ℤ)+PackedFloor.floorValue (negWeights WL) k := by
  intro k hk
  change k<720720 at hk
  by_cases hb0 : k<45045
  · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
      (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL00 (by omega) hb0
  · by_cases hb1 : k<90090
    · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
        (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL01 (by omega) hb1
    · by_cases hb2 : k<135135
      · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
          (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL02 (by omega) hb2
      · by_cases hb3 : k<180180
        · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
            (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL03 (by omega) hb3
        · by_cases hb4 : k<225225
          · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
              (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL04 (by omega) hb4
          · by_cases hb5 : k<270270
            · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL05 (by omega) hb5
            · by_cases hb6 : k<315315
              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                  (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL06 (by omega) hb6
              · by_cases hb7 : k<360360
                · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                    (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL07 (by omega) hb7
                · by_cases hb8 : k<405405
                  · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                      (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL08 (by omega) hb8
                  · by_cases hb9 : k<450450
                    · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                        (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL09 (by omega) hb9
                    · by_cases hb10 : k<495495
                      · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                          (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL10 (by omega) hb10
                      · by_cases hb11 : k<540540
                        · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                            (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL11 (by omega) hb11
                        · by_cases hb12 : k<585585
                          · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                              (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL12 (by omega) hb12
                          · by_cases hb13 : k<630630
                            · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL13 (by omega) hb13
                            · by_cases hb14 : k<675675
                              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                  (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL14 (by omega) hb14
                              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                    (fun q hq => (insideL q hq).1) (by simpa only [Int.natAbs_natCast] using sizeL) maskL15 (by omega) hk

theorem pointL : ∀ k, 1≤k → fW WL k + hR RL k ≤ QL := by
  have h (k : ℕ) (hk : k<P) : fW WL k≤QL := by
    have g := allL k hk
    simp only [floor_eq,floor_neg] at g
    omega
  exact lower_pt WL RL QL P 1 (by decide) divL meanLOK (by decide) (by decide) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL2 : logCoeff LogEntry.e2 entriesL = (980866684433/120120 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL3 : logCoeff LogEntry.e3 entriesL = (293138204407/80080 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL5 : logCoeff LogEntry.e5 entriesL = (87310735367/72072 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL7 : logCoeff LogEntry.e7 entriesL = (22777629749/20592 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL11 : logCoeff LogEntry.e11 entriesL = (12136128929/21840 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffL13 : logCoeff LogEntry.e13 entriesL = (24842919719/55440 : ℚ) := by decide +kernel

theorem KWLbound : (203319921928987/12500000) ≤ KW WL := by
  rw [WL, KW_expand entriesL entriesLOK, coeffL2, coeffL3, coeffL5, coeffL7, coeffL11, coeffL13]
  push_cast
  linarith [log2_small,log2_large, log3_small,log3_large, log5_small,log5_large, log7_small,log7_large, log11_small,log11_large, log13_small,log13_large]
def entriesU : List LogEntry := [
  ⟨1,16777216,0,0,0,0,0,0⟩,
  ⟨2,-16777215,1,0,0,0,0,0⟩,
  ⟨3,-16777216,0,1,0,0,0,0⟩,
  ⟨4,1,2,0,0,0,0,0⟩,
  ⟨5,-16777216,0,0,1,0,0,0⟩,
  ⟨6,16777216,1,1,0,0,0,0⟩,
  ⟨7,-16777216,0,0,0,1,0,0⟩,
  ⟨8,1,3,0,0,0,0,0⟩,
  ⟨10,16777216,1,0,1,0,0,0⟩,
  ⟨11,-16777216,0,0,0,0,1,0⟩,
  ⟨13,-16777216,0,0,0,0,0,1⟩,
  ⟨14,16777216,1,0,0,1,0,0⟩,
  ⟨15,16777216,0,1,1,0,0,0⟩,
  ⟨16,1,4,0,0,0,0,0⟩,
  ⟨18,-16523048,1,2,0,0,0,0⟩,
  ⟨20,-16777216,2,0,1,0,0,0⟩,
  ⟨21,16777216,0,1,0,1,0,0⟩,
  ⟨22,16777216,1,0,0,0,1,0⟩,
  ⟨24,-16777216,3,1,0,0,0,0⟩,
  ⟨26,16777216,1,0,0,0,0,1⟩,
  ⟨30,-33554432,1,1,1,0,0,0⟩,
  ⟨35,16777216,0,0,1,1,0,0⟩,
  ⟨36,16523048,2,2,0,0,0,0⟩,
  ⟨40,16777216,3,0,1,0,0,0⟩,
  ⟨42,-33554432,1,1,0,1,0,0⟩,
  ⟨44,-16777216,2,0,0,0,1,0⟩,
  ⟨48,2,4,1,0,0,0,0⟩,
  ⟨55,16523048,0,0,1,0,1,0⟩,
  ⟨60,16777216,2,1,1,0,0,0⟩,
  ⟨63,-16777216,0,2,0,1,0,0⟩,
  ⟨65,16777216,0,0,1,0,0,1⟩,
  ⟨70,-33554432,1,0,1,1,0,0⟩,
  ⟨80,-16777216,4,0,1,0,0,0⟩,
  ⟨88,16777216,3,0,0,0,1,0⟩,
  ⟨90,16523048,1,2,1,0,0,0⟩,
  ⟨91,16777216,0,0,0,1,0,1⟩,
  ⟨99,16777216,0,2,0,0,1,0⟩,
  ⟨104,-33300264,3,0,0,0,0,1⟩,
  ⟨105,-17031384,0,1,1,1,0,0⟩,
  ⟨110,-34571102,1,0,1,0,1,0⟩,
  ⟨112,-15506378,4,0,0,1,0,0⟩,
  ⟨117,16777216,0,2,0,0,0,1⟩,
  ⟨126,49823313,1,2,0,1,0,0⟩,
  ⟨130,-33554432,1,0,1,0,0,1⟩,
  ⟨143,23301546,0,0,0,0,1,1⟩,
  ⟨144,10252888,4,2,0,0,0,0⟩,
  ⟨154,-16014713,1,0,0,1,1,0⟩,
  ⟨156,15760546,2,1,0,0,0,1⟩,
  ⟨165,-16523048,0,1,1,0,1,0⟩,
  ⟨168,16777216,3,1,0,1,0,0⟩,
  ⟨176,-16777216,4,0,0,0,1,0⟩,
  ⟨180,-16523048,2,2,1,0,0,0⟩,
  ⟨182,-16777216,1,0,0,1,0,1⟩,
  ⟨195,-16777216,0,1,1,0,0,1⟩,
  ⟨198,-17031384,1,2,0,0,1,0⟩,
  ⟨208,23047378,4,0,0,0,0,1⟩,
  ⟨210,60838702,1,1,1,1,0,0⟩,
  ⟨220,51602486,2,0,1,0,1,0⟩,
  ⟨231,-18048054,0,1,0,1,1,0⟩,
  ⟨234,-17031384,1,2,0,0,0,1⟩,
  ⟨240,16777216,4,1,1,0,0,0⟩,
  ⟨252,-49823313,2,2,0,1,0,0⟩,
  ⟨260,16777216,2,0,1,0,0,1⟩,
  ⟨273,-16523048,0,1,0,1,0,1⟩,
  ⟨286,-33808600,1,0,0,0,1,1⟩,
  ⟨308,16014713,2,0,0,1,1,0⟩,
  ⟨312,17793886,3,1,0,0,0,1⟩,
  ⟨330,45840589,1,1,1,0,1,0⟩,
  ⟨336,20759940,4,1,0,1,0,0⟩,
  ⟨360,-1016670,3,2,1,0,0,0⟩,
  ⟨364,-15760546,2,0,0,1,0,1⟩,
  ⟨385,-33046097,0,0,1,1,1,0⟩,
  ⟨390,33554432,1,1,1,0,0,1⟩,
  ⟨396,10252886,2,2,0,0,1,0⟩,
  ⟨420,-10252886,2,1,1,1,0,0⟩,
  ⟨429,-6524330,0,1,0,0,1,1⟩,
  ⟨440,-77361750,3,0,1,0,1,0⟩,
  ⟨455,-1270838,0,0,1,1,0,1⟩,
  ⟨462,34062767,1,1,0,1,1,0⟩,
  ⟨468,-15760546,2,2,0,0,0,1⟩,
  ⟨495,-33554432,0,2,1,0,1,0⟩,
  ⟨504,33554432,3,2,0,1,0,0⟩,
  ⟨520,33300264,3,0,1,0,0,1⟩,
  ⟨528,16777216,4,1,0,0,1,0⟩,
  ⟨546,37254520,1,1,0,1,0,1⟩,
  ⟨560,46123225,4,0,1,1,0,0⟩,
  ⟨572,17031384,2,0,0,0,1,1⟩,
  ⟨616,-50077480,3,0,0,1,1,0⟩,
  ⟨624,-23301546,4,1,0,0,0,1⟩,
  ⟨630,-43298983,1,2,1,1,0,0⟩,
  ⟨660,-63126140,2,1,1,0,1,0⟩,
  ⟨693,12794492,0,2,0,1,1,0⟩,
  ⟨715,-39824594,0,0,1,0,1,1⟩,
  ⟨720,-9236216,4,2,1,0,0,0⟩,
  ⟨728,82615242,3,0,0,1,0,1⟩,
  ⟨770,67108864,1,0,1,1,1,0⟩,
  ⟨780,-17285551,2,1,1,0,0,1⟩,
  ⟨792,-9998719,3,2,0,0,1,0⟩,
  ⟨819,16523048,0,2,0,1,0,1⟩,
  ⟨840,-23555713,3,1,1,1,0,0⟩,
  ⟨858,-26775935,1,1,0,0,1,1⟩,
  ⟨880,60584534,4,0,1,0,1,0⟩,
  ⟨910,9507502,1,0,1,1,0,1⟩,
  ⟨924,-8490832,2,1,0,1,1,0⟩,
  ⟨936,32537762,3,2,0,0,0,1⟩,
  ⟨990,22539113,1,2,1,0,1,0⟩,
  ⟨1001,-40078762,0,0,0,1,1,1⟩,
  ⟨1008,-49060880,4,2,0,1,0,0⟩,
  ⟨1040,-50077480,4,0,1,0,0,1⟩,
  ⟨1092,-54285903,2,1,0,1,0,1⟩,
  ⟨1144,-20618128,3,0,0,0,1,1⟩,
  ⟨1155,24318216,0,1,1,1,1,0⟩,
  ⟨1170,8049335,1,2,1,0,0,1⟩,
  ⟨1232,65583859,4,0,0,1,1,0⟩,
  ⟨1260,26521767,2,2,1,1,0,0⟩,
  ⟨1287,-33554432,0,2,0,0,1,1⟩,
  ⟨1320,111678615,3,1,1,0,1,0⟩,
  ⟨1365,1270838,0,1,1,1,0,1⟩,
  ⟨1386,4745227,1,2,0,1,1,0⟩,
  ⟨1430,51602486,1,0,1,0,1,1⟩,
  ⟨1456,-18048054,4,0,0,1,0,1⟩,
  ⟨1540,-106047250,2,0,1,1,1,0⟩,
  ⟨1560,-62233245,3,1,1,0,0,1⟩,
  ⟨1584,17031384,4,2,0,0,1,0⟩,
  ⟨1638,-63687431,1,2,0,1,0,1⟩,
  ⟨1680,-44852457,4,1,1,1,0,0⟩,
  ⟨1716,42447695,2,1,0,0,1,1⟩,
  ⟨1820,57601362,2,0,1,1,0,1⟩,
  ⟨1848,25776383,3,1,0,1,1,0⟩,
  ⟨1872,-1270838,4,2,0,0,0,1⟩,
  ⟨1980,18047984,2,2,1,0,1,0⟩,
  ⟨2002,83377745,1,0,0,1,1,1⟩,
  ⟨2145,-10506984,0,1,1,0,1,1⟩,
  ⟨2184,27030102,3,1,0,1,0,1⟩,
  ⟨2288,603642,4,0,0,0,1,1⟩,
  ⟨2310,-96013376,1,1,1,1,1,0⟩,
  ⟨2340,-24064048,2,2,1,0,0,1⟩,
  ⟨2520,60584534,3,2,1,1,0,0⟩,
  ⟨2574,92443681,1,2,0,0,1,1⟩,
  ⟨2640,-144724712,4,1,1,0,1,0⟩,
  ⟨2730,-102093064,1,1,1,1,0,1⟩,
  ⟨2772,-34045648,2,2,0,1,1,0⟩,
  ⟨2860,-65696284,2,0,1,0,1,1⟩,
  ⟨3003,77515712,0,1,0,1,1,1⟩,
  ⟨3080,151496828,3,0,1,1,1,0⟩,
  ⟨3120,51454975,4,1,1,0,0,1⟩,
  ⟨3276,123763630,2,2,0,1,0,1⟩,
  ⟨3432,17318587,3,1,0,0,1,1⟩,
  ⟨3465,592554,0,2,1,1,1,0⟩,
  ⟨3640,-222848965,3,0,1,1,0,1⟩,
  ⟨3696,-58014460,4,1,0,1,1,0⟩,
  ⟨3960,-14827763,3,2,1,0,1,0⟩,
  ⟨4004,-110674028,2,0,0,1,1,1⟩,
  ⟨4095,-2219937,0,2,1,1,0,1⟩,
  ⟨4290,78040226,1,1,1,0,1,1⟩,
  ⟨4368,-36803122,4,1,0,1,0,1⟩,
  ⟨4620,130584742,2,1,1,1,1,0⟩,
  ⟨4680,99490668,3,2,1,0,0,1⟩,
  ⟨5005,24064048,0,0,1,1,1,1⟩,
  ⟨5040,-45078086,4,2,1,1,0,0⟩,
  ⟨5148,-62020684,2,2,0,0,1,1⟩,
  ⟨5460,69046967,2,1,1,1,0,1⟩,
  ⟨5544,-26142977,3,2,0,1,1,0⟩,
  ⟨5720,79535915,3,0,1,0,1,1⟩,
  ⟨6006,-109957504,1,1,0,1,1,1⟩,
  ⟨6160,-174509715,4,0,1,1,1,0⟩,
  ⟨6435,123291125,0,2,1,0,1,1⟩,
  ⟨6552,-237156242,3,2,0,1,0,1⟩,
  ⟨6864,5796257,4,1,0,0,1,1⟩,
  ⟨6930,59561763,1,2,1,1,1,0⟩,
  ⟨7280,145052543,4,0,1,1,0,1⟩,
  ⟨7920,10602291,4,2,1,0,1,0⟩,
  ⟨8008,141799210,3,0,0,1,1,1⟩,
  ⟨8190,175722993,1,2,1,1,0,1⟩,
  ⟨8580,-77810616,2,1,1,0,1,1⟩,
  ⟨9009,-124638489,0,2,0,1,1,1⟩,
  ⟨9240,-147863842,3,1,1,1,1,0⟩,
  ⟨9360,-15333371,4,2,1,0,0,1⟩,
  ⟨10010,-132908131,1,0,1,1,1,1⟩,
  ⟨10296,64756804,3,2,0,0,1,1⟩,
  ⟨10920,210272597,3,1,1,1,0,1⟩,
  ⟨11088,-27622255,4,2,0,1,1,0⟩,
  ⟨11440,47005452,4,0,1,0,1,1⟩,
  ⟨12012,126698676,2,1,0,1,1,1⟩,
  ⟨12870,-229162395,1,2,1,0,1,1⟩,
  ⟨13104,174650863,4,2,0,1,0,1⟩,
  ⟨13860,-78008238,2,2,1,1,1,0⟩,
  ⟨15015,-103295685,0,1,1,1,1,1⟩,
  ⟨16016,-107478639,4,0,0,1,1,1⟩,
  ⟨16380,-127481187,2,2,1,1,0,1⟩,
  ⟨17160,-65731143,3,1,1,0,1,1⟩,
  ⟨18018,134867584,1,2,0,1,1,1⟩,
  ⟨18480,289097516,4,1,1,1,1,0⟩,
  ⟨20020,190892997,2,0,1,1,1,1⟩,
  ⟨20592,-104473617,4,2,0,0,1,1⟩,
  ⟨21840,-163023865,4,1,1,1,0,1⟩,
  ⟨24024,-205673858,3,1,0,1,1,1⟩,
  ⟨25740,74452652,2,2,1,0,1,1⟩,
  ⟨27720,-35544926,3,2,1,1,1,0⟩,
  ⟨30030,232474665,1,1,1,1,1,1⟩,
  ⟨32760,-156998696,3,2,1,1,0,1⟩,
  ⟨34320,-4029686,4,1,1,0,1,1⟩,
  ⟨36036,-124488864,2,2,0,1,1,1⟩,
  ⟨40040,-202116439,3,0,1,1,1,1⟩,
  ⟨45045,196217528,0,2,1,1,1,1⟩,
  ⟨48048,211262659,4,1,0,1,1,1⟩,
  ⟨51480,-18760224,3,2,1,0,1,1⟩,
  ⟨55440,-60402275,4,2,1,1,1,0⟩,
  ⟨60060,-27910936,2,1,1,1,1,1⟩,
  ⟨65520,-39465597,4,2,1,1,0,1⟩,
  ⟨72072,183171581,3,2,0,1,1,1⟩,
  ⟨80080,49191621,4,0,1,1,1,1⟩,
  ⟨90090,-344006953,1,2,1,1,1,1⟩,
  ⟨102960,-98298553,4,2,1,0,1,1⟩,
  ⟨120120,5028539,3,1,1,1,1,1⟩,
  ⟨144144,-88267087,4,2,0,1,1,1⟩,
  ⟨180180,-37159533,2,2,1,1,1,1⟩,
  ⟨240240,-124663160,4,1,1,1,1,1⟩,
  ⟨360360,-43160204,3,2,1,1,1,1⟩,
  ⟨720720,-320116495,4,2,1,1,1,1⟩]

def WU : Weights := entriesU.map asWeight

def QU : ℕ := 16777216

def RU : Runs := [(1,96,16777216),(17,126,254167)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def entriesUOK : entriesU.all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def pairsUOK : ∀ p∈WU, 0<p.1 ∧ p.1∣P := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def meanUOK : fW WU P = 0 := by decide +kernel

theorem posU : ∀ p∈WU, 1≤p.1 := fun p hp => (pairsUOK p hp).1

theorem pos0U : ∀ p∈WU, 0<p.1 := posU

theorem divU : ∀ p∈WU, p.1∣P := fun p hp => (pairsUOK p hp).2

theorem runsUOK : ∀ r∈RU, 1≤r.1 ∧ r.1≤r.2.1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def absUExact : PackedFloor.totalAbs WU = 12496966287 := by decide +kernel

theorem absU : absW WU = 12496966287 := by rw [absW_eq,absUExact]; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def sizeU : PackedFloor.totalAbs WU*P<2^53 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private def smallU : ∀ k<126, 1≤k → hR RU k ≤ fW WU k := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU00 : PackedFloor.sliceOK 0 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU01 : PackedFloor.sliceOK 45045 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU02 : PackedFloor.sliceOK 90090 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU03 : PackedFloor.sliceOK 135135 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU04 : PackedFloor.sliceOK 180180 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU05 : PackedFloor.sliceOK 225225 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU06 : PackedFloor.sliceOK 270270 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU07 : PackedFloor.sliceOK 315315 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU08 : PackedFloor.sliceOK 360360 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU09 : PackedFloor.sliceOK 405405 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU10 : PackedFloor.sliceOK 450450 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU11 : PackedFloor.sliceOK 495495 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU12 : PackedFloor.sliceOK 540540 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU13 : PackedFloor.sliceOK 585585 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU14 : PackedFloor.sliceOK 630630 45045 53 0 WU = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 500000000 in
private def maskU15 : PackedFloor.sliceOK 675675 45045 53 0 WU = true := by decide +kernel

theorem allU :
    ∀ k<P, 0 ≤ 0+PackedFloor.floorValue WU k := by
  intro k hk
  change k<720720 at hk
  by_cases hb0 : k<45045
  · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
      (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU00 (by omega) hb0
  · by_cases hb1 : k<90090
    · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
        (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU01 (by omega) hb1
    · by_cases hb2 : k<135135
      · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
          (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU02 (by omega) hb2
      · by_cases hb3 : k<180180
        · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
            (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU03 (by omega) hb3
        · by_cases hb4 : k<225225
          · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
              (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU04 (by omega) hb4
          · by_cases hb5 : k<270270
            · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU05 (by omega) hb5
            · by_cases hb6 : k<315315
              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                  (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU06 (by omega) hb6
              · by_cases hb7 : k<360360
                · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                    (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU07 (by omega) hb7
                · by_cases hb8 : k<405405
                  · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                      (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU08 (by omega) hb8
                  · by_cases hb9 : k<450450
                    · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                        (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU09 (by omega) hb9
                    · by_cases hb10 : k<495495
                      · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                          (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU10 (by omega) hb10
                      · by_cases hb11 : k<540540
                        · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                            (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU11 (by omega) hb11
                        · by_cases hb12 : k<585585
                          · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                              (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU12 (by omega) hb12
                          · by_cases hb13 : k<630630
                            · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU13 (by omega) hb13
                            · by_cases hb14 : k<675675
                              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                  (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU14 (by omega) hb14
                              · exact PackedFloor.slice_nonnegative (P:=P) (by decide) (by decide)
                                    (fun q hq => (pairsUOK q hq).1) (by simpa using sizeU) maskU15 (by omega) hk

theorem pointU : ∀ k, 1≤k → hR RU k ≤ fW WU k := by
  apply upper_pt WU RU P 126 (by decide) divU meanUOK (by decide) smallU
  intro k hk
  simpa only [zero_add,floor_eq] using allU k hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU2 : logCoeff LogEntry.e2 entriesU = (298788301951/45045 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU3 : logCoeff LogEntry.e3 entriesU = (814596280657/240240 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU5 : logCoeff LogEntry.e5 entriesU = (252761404195/144144 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU7 : logCoeff LogEntry.e7 entriesU = (120475000003/102960 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU11 : logCoeff LogEntry.e11 entriesU = (64644032483/65520 : ℚ) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private def coeffU13 : logCoeff LogEntry.e13 entriesU = (349355579/693 : ℚ) := by decide +kernel

theorem KWUbound : KW WU ≤ (6672222650368/390625) := by
  rw [WU, KW_expand entriesU entriesUOK, coeffU2, coeffU3, coeffU5, coeffU7, coeffU11, coeffU13]
  push_cast
  linarith [log2_small,log2_large, log3_small,log3_large, log5_small,log5_large, log7_small,log7_large, log11_small,log11_large, log13_small,log13_large]

end A396456Interval

namespace A396456Interval
open Real Finset A357741Chebyshev

theorem lowerS (n : ℕ) : (9694/10000 : ℝ)*n - 2200*Real.sqrt n ≤ S n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  have hx : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hC := (CW_bounds WL P (by decide) divL posL meanLOK n hn).1
  have hS := lower_struct WL RL QL pos0L runsLOK pointL n
  have hK := mul_le_mul_of_nonneg_right KWLbound hx
  have hlog := log_le_sqrt' n hn
  have hsqrt := one_le_sqrt_nat n hn
  rw [absL] at hC
  norm_num [RL,SR,QL] at hS
  linarith only [hC,hS,hK,hlog,hsqrt,hx]

private theorem floor96 (n : ℕ) : ((n/96:ℕ):ℝ) ≤ (n:ℝ)/96 := floor_le n 96
private theorem floor126 (n : ℕ) : ((n/126:ℕ):ℝ) ≤ (n:ℝ)/126 := floor_le n 126
private theorem floor17 (n : ℕ) : (n:ℝ)/17-1 ≤ ((n/17:ℕ):ℝ) := (cast_div_gt n 17).le

private theorem sqrt96 (n : ℕ) : Real.sqrt ((n/96:ℕ):ℝ) ≤ (103/1000:ℝ)*Real.sqrt n :=
  by
  apply sqrt_le_mul _ _ _ (by norm_num)
  have h := floor_le n 96
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith
private theorem sqrt126 (n : ℕ) : Real.sqrt ((n/126:ℕ):ℝ) ≤ (90/1000:ℝ)*Real.sqrt n :=
  by
  apply sqrt_le_mul _ _ _ (by norm_num)
  have h := floor_le n 126
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith
private theorem sqrt17 (n : ℕ) : Real.sqrt ((n/17:ℕ):ℝ) ≤ (243/1000:ℝ)*Real.sqrt n :=
  by
  apply sqrt_le_mul _ _ _ (by norm_num)
  have h := floor_le n 17
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

theorem upperS (n : ℕ) : S n ≤ (10286/10000 : ℝ)*n+1600*Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  have hx : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hC := (CW_bounds WU P (by decide) divU posU meanUOK n hn).2
  have hS := upper_struct WU RU pos0U runsUOK pointU n
  have hK := mul_le_mul_of_nonneg_right KWUbound hx
  have hlog := log_le_sqrt' n hn
  have hsqrt := one_le_sqrt_nat n hn
  have h96 := S_le_U1_7 (n/96)
  have h126 := S_le_U1_7 (n/126)
  have h17 := S_ge_L1_7 (n/17)
  rw [absU] at hC
  norm_num [RU,SR] at hS
  linarith only [hC,hS,hK,hlog,hsqrt,hx,h96,h126,h17,floor96 n,floor126 n,floor17 n,sqrt96 n,sqrt126 n,sqrt17 n]

private theorem sqrtLarge {n : ℕ} (h : 10^16 ≤ n) : (10^8:ℝ) ≤ Real.sqrt n := by
  have hR : (10^16:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  have a := Real.sqrt_le_sqrt hR
  rw [show (10^16:ℝ)=(10^8)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤10^8)] at a
  exact a

private theorem fourthLarge {n : ℕ} (h : 10^16 ≤ n) : (10^4:ℝ) ≤ Real.sqrt (Real.sqrt n) := by
  have a := Real.sqrt_le_sqrt (sqrtLarge h)
  rw [show (10^8:ℝ)=(10^4)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤10^4)] at a
  exact a

private theorem log_thinned {n : ℕ} (h : 10^16 ≤ n) :
    2*Real.log n*Real.sqrt n ≤ (8/10000:ℝ)*n := by
  let r := Real.sqrt (Real.sqrt n)
  have hR : (10^4:ℝ) ≤ r := fourthLarge h
  have hr0 : 0<r := by linarith
  have hr2 : r^2=Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r^4=(n:ℝ) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hr2,Real.sq_sqrt (by positivity)]
  have hlog := Real.log_le_sub_one_of_pos hr0
  have hlogn : Real.log n = 4*Real.log r := by rw [← hr4,Real.log_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_right (show 2*Real.log n≤8*r by linarith) (Real.sqrt_nonneg (n:ℝ))
  have hcube := mul_le_mul_of_nonneg_right hR (show 0≤r^3 by positivity)
  calc
    _ ≤ 8*r*Real.sqrt n := hmul
    _ = 8*r^3 := by rw [← hr2]; ring
    _ ≤ (8/10000:ℝ)*n := by rw [← hr4]; nlinarith only [hcube]

theorem theta_lower (n : ℕ) (h : 10^16 ≤ n) : (9684/10000:ℝ)*n ≤ Chebyshev.theta (n:ℝ) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have h0 := lowerS n
  have hmul := mul_le_mul_of_nonneg_right (sqrtLarge h) (Real.sqrt_nonneg (n:ℝ))
  have hs := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have lg := log_thinned h
  have err := Chebyshev.psi_sub_theta_le hn
  rw [psi_nat] at err
  nlinarith only [h0,err,hmul,hs,lg]

theorem theta_upper (n : ℕ) (h : 10^16 ≤ n) : Chebyshev.theta (n:ℝ) ≤ (10296/10000:ℝ)*n := by
  have h0 := upperS n
  have hmul := mul_le_mul_of_nonneg_right (sqrtLarge h) (Real.sqrt_nonneg (n:ℝ))
  have hs := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have hu := Chebyshev.theta_le_psi (n:ℝ)
  rw [psi_nat] at hu
  nlinarith only [h0,hu,hmul,hs]

end A396456Interval
end

section
/-! The finite ladder uses the Pocklington and Lucas verifier from our checked A376118 proof. -/
namespace CryptPrime

/-- Radix-16 modular powering. The kernel computes each bounded power on literals. -/
def windowMod (n a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % n
  | t+1, e => if e = 0 then 1 % n else
    let r := windowMod n a t (e / 16)
    (r^16 * a^(e%16)) % n

theorem windowMod_cast (n a t e : Nat) (he : e < 16^t) :
    ((windowMod n a t e : Nat) : ZMod n) = (a : ZMod n)^e := by
  induction t generalizing e with
  | zero =>
    have hz : e = 0 := by simpa using he
    simp [windowMod, hz, ZMod.natCast_mod]
  | succ t ih =>
    by_cases hz : e = 0
    · simp [windowMod, hz, ZMod.natCast_mod]
    rw [windowMod, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have ht : e / 16 < 16^t := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).2 (by simpa [pow_succ] using he)
    rw [ih _ ht, ← pow_mul, ← pow_add]
    congr 1
    omega

def residue (n a e : Nat) := windowMod n a 20 e

theorem residue_spec {n a e : Nat} (he : e < 2^80) :
    residue n a e = ((a : ZMod n)^e).val := by
  have hw : e < 16^20 := he
  rw [← windowMod_cast n a 20 e hw, ZMod.val_natCast]
  unfold residue
  cases e with
  | zero => simp [windowMod]
  | succ e => simp [windowMod, Nat.mod_mod]

end CryptPrime

namespace CryptPrime

/-- Check the orders for all omitted prime factors, reusing the powers shared by successive checks. -/
def orderChain (n : Nat) : List Nat → Nat → Bool
  | [],b => b%n == 1
  | q::qs,b => residue n b qs.prod != 1 && orderChain n qs (residue n b q)

theorem residue_cast {n a e : Nat} (h : e<2^80) :
    ((residue n a e : Nat) : ZMod n) = (a : ZMod n)^e := by
  exact windowMod_cast n a 20 e h

theorem orderChain_sound {n : Nat} (pos : 1<n) (qs : List Nat) (b : Nat)
    (factors : ∀ q ∈ qs, 0<q ∧ q<2^80) (size : qs.prod < 2^80) (ok : orderChain n qs b = true) :
    (b : ZMod n)^qs.prod = 1 ∧ ∀ q ∈ qs, (b : ZMod n)^(qs.prod / q) ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  induction qs generalizing b with
  | nil =>
    have h : b%n=1 := by simpa [orderChain] using ok
    constructor
    · simp only [List.prod_nil,pow_one]
      apply ZMod.val_injective
      rw [ZMod.val_natCast,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos]
    · simp
  | cons q qs ih =>
    have qok := factors q (by simp)
    have small : qs.prod<2^80 := by
      rw [List.prod_cons] at size
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ qok.1) size
    simp only [orderChain,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨full,except⟩ := ih (residue n b q) (fun r hr => factors r (by simp [hr])) small ok.2
    rw [residue_cast qok.2,← pow_mul] at full
    constructor
    · simpa [List.prod_cons] using full
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | htail
      · simp only [List.prod_cons,Nat.mul_div_cancel_left _ qok.1]
        intro bad
        have ev := congrArg ZMod.val bad
        rw [← residue_spec small,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos] at ev
        exact ok.1 ev
      · have no := except k htail
        rw [residue_cast qok.2,← pow_mul] at no
        simpa only [List.prod_cons,Nat.mul_div_assoc q (List.dvd_prod htail)] using no

def fusedTest (n a : Nat) (fs : List Nat) :=
  let ds := fs.eraseDups.reverse
  let exp := (n-1)/ds.prod
  decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
  decide (0<ds.prod ∧ ds.prod<2^80 ∧ exp<2^80) && exp*ds.prod == n-1 &&
  ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a exp)

theorem fusedPrime (n a : Nat) (fs : List Nat) (pr : ∀ q ∈ fs, Nat.Prime q)
    (ok : fusedTest n a fs = true) : n.Prime := by
  let ds := fs.eraseDups.reverse
  let e := (n-1)/ds.prod
  change (decide (1<n ∧ n<2^80) && fs.prod == n-1 &&
    decide (0<ds.prod ∧ ds.prod<2^80 ∧ e<2^80) && e*ds.prod == n-1 &&
    ds.all (fun q => decide (0<q ∧ q<2^80)) && orderChain n ds (residue n a e)) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pos,_⟩,prod⟩,⟨_,sb,eb⟩⟩,product⟩,dsb⟩,chain⟩ := ok
  obtain ⟨all,proper⟩ := orderChain_sound pos ds (residue n a e)
    (fun q h => of_decide_eq_true (List.all_eq_true.mp dsb q h)) sb chain
  rw [residue_cast eb,← pow_mul,product] at all
  apply lucas_primality n (a : ZMod n) all
  intro q hq dv
  have mem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun v hv => Nat.prime_iff.mp (pr v hv)) (prod.symm ▸ dv)
  have md : q ∈ ds := by simpa [ds] using mem
  have bad := proper q md
  rw [residue_cast eb,← pow_mul] at bad
  rw [← product,Nat.mul_div_assoc e (List.dvd_prod md)]
  exact bad

end CryptPrime

namespace CryptPrime.Stream

/-- Return multiplicity and remaining cofactor. A fixed fuel also handles malformed input. -/
def strip (p : Nat) : Nat → Nat → Nat × Nat
  | 0,n => (0,n)
  | fuel+1,n => if n > 0 && p > 1 && n%p == 0 then
      let (e,r) := strip p fuel (n/p)
      (e+1,r)
    else (0,n)

def peelSmallAux : List Nat → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | p::ps,n,acc => if n=1 then (acc.reverse,1) else
    let (e,q) := strip p 80 n
    peelSmallAux ps q (List.replicate e p ++ acc)



def peelBig : Nat → Nat → Nat → List Nat × Nat
  | 0,n,b => (if n=1 then [] else [n],b)
  | fuel+1,n,b =>
    if n ≤ 1 then ([],b) else
    if b%2=0 then ([n],b/2) else
      let radix := 2^((n.log2+2)/2)
      let p := (b/2) % radix
      let (e,r) := strip p 80 n
      let (fs,bits) := peelBig fuel r (b/(2*radix))
      (List.replicate e p ++ fs,bits)

def noDivisors (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | count+1,d => n%d != 0 && noDivisors n count (d+1)

theorem noDivisors_sound {n d k count : Nat} (ok : noDivisors n count d = true)
    (lo : d ≤ k) (hi : k < d+count) : ¬ k ∣ n := by
  induction count generalizing d with
  | zero => omega
  | succ count ih =>
    simp only [noDivisors,Bool.and_eq_true,bne_iff_ne] at ok
    by_cases eq : k=d
    · subst k
      exact fun h => ok.1 (Nat.mod_eq_zero_of_dvd h)
    · exact ih ok.2 (by omega) (by omega)

def smallPrime (n : Nat) := decide (2 ≤ n) && noDivisors n (n.sqrt-1) 2

theorem smallPrime_sound {n : Nat} (ok : smallPrime n = true) : n.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨ok.1,fun k lower upper => noDivisors_sound ok.2 lower (by omega)⟩


abbrev Trial := List (Nat × List Nat)

def groupedPeel : Trial → Nat → List Nat → List Nat × Nat
  | [],n,acc => (acc.reverse,n)
  | (product,ps)::more,n,acc =>
    if n=1 then (acc.reverse,1) else
    if n.gcd product = 1 then groupedPeel more n acc else
    let pair := peelSmallAux ps n []
    groupedPeel more pair.2 (pair.1.reverse ++ acc)

def firstPrimesProduct : Nat := 0x168e8fa52c7b0274ddc9a7b6bb14fb2437b91638cb25161bd004ef43565b5231faf88e13ab885ae0e7c20fc96ba3be15436f03d1602

set_option maxRecDepth 10000 in
private theorem firstDivisors : ∀ i : Fin 317, Nat.Prime i.val → i.val ∣ firstPrimesProduct := by
  decide +kernel

def quickSmall (n : Nat) := if n≤316 then smallPrime n else decide (2≤n ∧ n≤100000 ∧ n.gcd firstPrimesProduct=1)

theorem quickSmall_sound {n : Nat} (ok : quickSmall n = true) : n.Prime := by
  unfold quickSmall at ok
  split at ok
  next => exact smallPrime_sound ok
  next =>
    obtain ⟨low,high,unit⟩ := of_decide_eq_true ok
    by_contra bad
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have sqbound := Nat.minFac_sq_le_self (by omega : 0<n) bad
    have small : n.minFac < 317 := by
      by_contra! big
      have both := Nat.mul_le_mul big big
      rw [sq] at sqbound
      omega
    have divides := firstDivisors ⟨n.minFac,small⟩ hp
    have d := Nat.dvd_gcd (Nat.minFac_dvd n) divides
    rw [unit] at d
    have e := Nat.dvd_one.mp d
    have h := hp.one_lt
    omega
/-! Fast Pocklington certificates when a single prime factor suffices. -/
theorem residue_nat (n a e : Nat) (he : e < 2^80) : residue n a e = a^e % n := by
  rw [residue_spec he, ← Nat.cast_pow, ZMod.val_natCast]

def pockTest (n q b : Nat) := decide (1 < n ∧ n < q*q ∧ q < 2^80 ∧ 1 ≤ b) &&
  residue n b q == 1 && (b-1).gcd n == 1

theorem pock_sound {n q b : Nat} (hq : q.Prime) (ok : pockTest n q b = true) : n.Prime := by
  simp only [pockTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hn,big,qlim,hb⟩,one⟩,cop⟩ := ok
  have hn0 : 0 < n := by omega
  by_contra bad
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hm : b^q ≡ 1 [MOD n] := by
    change b^q % n = 1 % n
    rw [← residue_nat n b q qlim, one, Nat.mod_eq_of_lt hn]
  have hz : (b : ZMod p)^q = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hpn)
  have hnz : (b : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hq.ne_zero] at hz
    exact zero_ne_one hz
  have hn1 : (b : ZMod p) ≠ 1 := by
    intro e
    have hmod : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa only [Nat.cast_one] using e)
    have hd : p ∣ b-1 := (Nat.modEq_iff_dvd' hb).mp hmod.symm
    have both := Nat.dvd_gcd hd hpn
    rw [cop] at both
    exact hp.not_dvd_one both
  have horder : orderOf (b : ZMod p) = q := by
    obtain h | h := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hz)
    · exact (hn1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have qdvd : q ∣ p-1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have qle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) qdvd
  have pq : q ≤ p := by omega
  have sq : p*p ≤ n := by simpa [p,pow_two] using (Nat.minFac_sq_le_self hn0 bad)
  exact (not_le_of_gt big) ((Nat.mul_le_mul pq pq).trans sq)


end CryptPrime.Stream

namespace CryptPrime.Stream

def compactTrial : Trial := [(32589158477190044730, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]), (16137160443118396219519316344231, [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]), (697874479951793629033168838113351811, [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]), (531686064517938582361758945535187680969, [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]), (313, [313])]

def smoothProduct : Nat := 0x484fb71e1b2f11cd9888b5b7b80fcc447cd20a80eba678d193852bb4bfd8256815c3c794ab8a374595d65d48e4eef00931d26a0af18121b82a1252ef01d367bf012535fa7df2fd35051aa77ac80ce9e957c9e3f88a08eca526f5c070701df89099da3c6cb9ba9105e70b131f9f38fe84a183398246913c02e8a53c03cca3b9bedea63c740035b5e9c32d1df4e098a0e0f220c2b4e01d89432ec82889f8956766db88a9a8640b9332c09429747d153e8eb376287db2dce857b73090a359f656f4df6d19f9ec4862d5386ddb165703cf8f627b4ea77ef45fb47e38c3dad1b90e05fcf8ec98b238c6b7dc9e11be021ef32aed416fd253462544592f17840fbb2612fa1fae592d39ec53702407c72afa08636f453563904e407b7e11c094bc73deeffcbd0cc3026c7e4c99b902435fa1467b50da84217c604c80603a681752425b92ab02790e0dd31b15bd28e4e12b7807b96c4b6a5fc3a0c494c8cd8976c16d21ef519d6cbcf92fb78a890524c0a6f565ad2acf8de0ba5492f02ab7623f9a1b5af0a3341534c0d13b02394e31fe7c1ba2c77948157117b51fb1d2a8e7e654999817c62fd9ba7a6f9aa016fc41cf1bc560b389999a73285a002db83df3239d4c7dafa4a6403ce0885f244a737d6ba43afd7444063df07ff7a7b37658591dc08ee5432691fe625991143455759c87e0bdbb1a7038fea6b67a8b20cb6af2ca8446dcce703d9b9adc815a0438da4fb3389648644fedd452e4da565b550000000000000000

/-- Decode a positive Elias gamma code by locating the trailing zero run. -/
def gammaFast (b : Nat) : Nat × Nat :=
  if b = 0 then (1,0) else
    let z := (b ^^^ (b-1)).log2
    let low := (b >>> (z+1)) &&& ((1 <<< z)-1)
    ((1 <<< z)+low, b >>> (2*z+1))

def fastCollect (check : Nat → Nat → Option Nat) : List Nat → Nat → Option Nat
  | [],b => some b
  | q::qs,b => do
    let r ← check q b
    fastCollect check qs r

def verifyFast : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,n,bits =>
    if n ≤ 100000 then if quickSmall n then some bits else none
    else
      let dec := gammaFast (bits >>> 1)
      if bits % 2 = 1 then do
        let resize := gammaFast dec.2
        let m := resize.1 * (n-1).gcd smoothProduct
        let q := (n-1)/m
        let t ← verifyFast fuel q resize.2
        if pockTest n q (residue n (dec.1+1) m) then some t else none
      else do
        let small := groupedPeel compactTrial (n-1) []
        let large := peelBig 32 small.2 dec.2
        let fs := small.1++large.1
        let t ← fastCollect (verifyFast fuel) fs.eraseDups large.2
        if fusedTest n (dec.1+1) fs then some t else none

theorem fastCollect_sound {check : Nat → Nat → Option Nat}
    (sound : ∀ q b r, check q b = some r → q.Prime)
    {fs : List Nat} {b r : Nat} (ok : fastCollect check fs b = some r) :
    ∀ q ∈ fs, q.Prime := by
  induction fs generalizing b with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    cases hx : check p b with
    | none => simp [fastCollect,hx] at ok
    | some next =>
      have later : fastCollect check ps next = some r := by simpa [fastCollect,hx] using ok
      rcases List.mem_cons.mp hq with eq | tl
      · subst q
        exact sound _ _ _ hx
      · exact ih later q tl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem verifyFast_sound {fuel n b r : Nat} (ok : verifyFast fuel n b = some r) : n.Prime := by
  induction fuel generalizing n b r with
  | zero => simp [verifyFast] at ok
  | succ fuel ih =>
    by_cases small : n ≤ 100000
    · by_cases s : quickSmall n = true
      · exact quickSmall_sound s
      · simp [verifyFast,small,s] at ok
    · let a := (gammaFast (b >>> 1)).1
      let args := (gammaFast (b >>> 1)).2
      by_cases mode : b%2=1
      · let m := (gammaFast args).1 * (n-1).gcd smoothProduct
        let q := (n-1)/m
        let t := (gammaFast args).2
        change (if n ≤ 100000 then _ else if b%2=1 then _ else _) = _ at ok
        rw [if_neg small, if_pos mode] at ok
        change (do
          let rest ← verifyFast fuel q t
          if pockTest n q (residue n (a+1) m) then some rest else none) = some r at ok
        cases hq : verifyFast fuel q t with
        | none => simp [hq] at ok
        | some rest =>
          by_cases valid : pockTest n q (residue n (a+1) m) = true
          · exact pock_sound (ih hq) valid
          · simp [hq,valid] at ok
      · let sm := groupedPeel compactTrial (n-1) []
        let lg := peelBig 32 sm.2 args
        let fs := sm.1++lg.1
        change (if n ≤ 100000 then _ else if b%2=1 then _ else _) = _ at ok
        rw [if_neg small, if_neg mode] at ok
        change (do
          let rest ← fastCollect (verifyFast fuel) fs.eraseDups lg.2
          if fusedTest n (a+1) fs then some rest else none) = some r at ok
        cases hf : fastCollect (verifyFast fuel) fs.eraseDups lg.2 with
        | none => simp [hf] at ok
        | some rest =>
          by_cases valid : fusedTest n (a+1) fs = true
          · have pr := fastCollect_sound (fun _ _ _ h => ih h) hf
            exact fusedPrime n (a+1) fs (fun q hq => pr q (by simpa using hq)) valid
          · simp [hf,valid] at ok

end CryptPrime.Stream
end

section
namespace StiffPrimeWitness
open Finset
def excluded (m : ℕ) : Finset ℕ :=
  (Icc 3 9 ×ˢ Icc 3 9).image (fun z : ℕ × ℕ =>
    (2*m*z.1*z.2)/(z.1*z.2 + 2*z.1 + 2*z.2)+1)
theorem excluded_card (m : ℕ) : (excluded m).card  ≤  49 := by
  apply card_image_le.trans
  decide
private theorem triple_le {j M : ℕ} (hdiv : j ∣ M) (hsize : 2*j < M) : 3*j  ≤  M := by
  obtain ⟨t,rfl⟩:=hdiv
  by_cases ht : 3 ≤ t
  · simpa [Nat.mul_comm] using Nat.mul_le_mul_left j ht
  · have hu : t ≤ 2 := by omega
    have hh:=Nat.mul_le_mul_left j hu
    omega
theorem divisor_alternative (m p : ℕ) (hm : 11 ≤ m) (hp : p.Prime)
    (lower : m+3 < p) (upper : 15*p ≤ 16*m) (allowed : p∉excluded m) :
    let n:=m/2
    let N:=(p-1)/2-m%2
    let k:=N-n
    ∀ i : ℕ, i ≤ N → ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬j∣p-1 := by
  dsimp only
  let n:=m/2
  let N:=(p-1)/2-m%2
  let k:=N-n
  intro i bound
  change i ≤ N at bound
  change ∃ j, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬j∣p-1
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨z,hz⟩:=odd
  have eqN : N=n+k := by dsimp [N,n,k]; omega
  have eqM : 2*(n-k)+(p-1)=2*m := by dsimp [k,N,n]; omega
  have nk : k < n := by dsimp [k,N,n]; omega
  have two : 2*n < p-1 := by dsimp [n]; omega
  let u:=n-i
  let v:=i-k
  have uni : u ≤ n := Nat.sub_le _ _
  have vni : v ≤ n := by dsimp [v]; omega
  by_contra h
  have dj (j : ℕ) (pos:0 < j) (le:j ≤ n) (e:i+j=n ∨ i=k+j) : j∣p-1 := by
    by_cases one:j=1
    · simp [one]
    · by_contra no; exact h ⟨j,by omega,le,e,no⟩
  have du (pos:0 < u) : u∣p-1 := dj _ pos uni (Or.inl (by dsimp [u] at *; omega))
  have dv (pos:0 < v) : v∣p-1 := dj _ pos vni (Or.inr (by dsimp [v] at *; omega))
  have cu : 3*u ≤ p-1 := by by_cases pos:0 < u; exact triple_le (du pos) (by omega); omega
  have cv : 3*v ≤ p-1 := by by_cases pos:0 < v; exact triple_le (dv pos) (by omega); omega
  have mn : n-k ≤ u+v := by dsimp [u,v]; omega
  have lu : 5*(p-1) ≤ 48*u := by omega
  have lv : 5*(p-1) ≤ 48*v := by omega
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  have total : 2*(u+v)+(p-1)=2*m := by dsimp [u,v] at *; omega
  obtain ⟨a,ha⟩:=du up
  obtain ⟨b,hb⟩:=dv vp
  have co {j w : ℕ} (pos:0 < j) (lo:3*j ≤ p-1) (hi:5*(p-1) ≤ 48*j) (eq:p-1=j*w) : w∈Icc 3 9 := by
    apply mem_Icc.mpr
    constructor
    · by_contra! low
      have hlow : w ≤ 2 := by omega
      have := Nat.mul_le_mul_left j hlow
      omega
    · by_contra! high
      have := Nat.mul_le_mul_left j high
      omega
  have cross : 2*m*a*b=(p-1)*(a*b+2*a+2*b) := calc
    2*m*a*b = (2*(u+v)+(p-1))*a*b := by rw [total]
    _ = (p-1)*a*b + 2*(u*a)*b + 2*(v*b)*a := by ring
    _ = _ := by rw [←ha,←hb]; ring
  apply allowed
  apply mem_image.mpr
  have ca:=co up cu lu ha
  have cb:=co vp cv lv hb
  refine ⟨(a,b),mem_product.mpr ⟨ca,cb⟩,?_⟩
  simp only [cross]
  have positive : 0 < a*b+2*a+2*b := by have := (mem_Icc.mp ca).1; omega
  simp [Nat.mul_div_cancel _ positive,show p-1+1=p by omega]
end StiffPrimeWitness
end

section
open Polynomial Finset
namespace StiffPrimeWitness
def Good (m p : ℕ) : Prop :=
  let n := m/2
  p.Prime ∧ 3 < p ∧ 2*n+2*(m%2)-1 < p ∧
    let N := (p-1)/2-m%2
    let k := N-n
    let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
    (1 ≤ k ∧ 2*n < p-1 ∧ 2*k+3 < n ∧ p < 3*n ∧
      (10*(p-1) < 21*(n-k) ∨ ∀ i : ℕ, i ≤ N → ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1)) ∨
    (∀ i : ℕ, i < p → ¬ (f i).Splits ∨ ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1)
def arithmeticOK (m p : ℕ) : Prop :=
  let n:=m/2
  let N:=(p-1)/2-m%2
  let k:=N-n
  3<p ∧ 2*n+2*(m%2)-1<p ∧ 1 ≤ k ∧ 2*n<p-1 ∧ 2*k+3<n ∧ p<3*n ∧
  (10*(p-1)<21*(n-k) ∨ ∀ i : ℕ, i ≤ N → ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬j∣p-1)
theorem good_arith {m p : ℕ} (hp : p.Prime) (ar : arithmeticOK m p) : Good m p := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=ar
  exact ⟨hp,h1,h2,Or.inl ⟨h3,h4,h5,h6,h7⟩⟩
theorem good_narrow {m p : ℕ} (hm : 1328 ≤ m) (hp : p.Prime)
    (low : m+3<p) (up : 41*(p-1)<42*m) : Good m p := by
  apply good_arith hp
  dsimp [arithmeticOK]
  obtain ⟨z,hz⟩:=hp.odd_of_ne_two (by omega)
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,Or.inl (by omega)⟩
theorem good_wide {m p : ℕ} (hm : 1328 ≤ m) (hp : p.Prime)
    (low : m+3<p) (up : 15*p ≤ 16*m) (away : p∉excluded m) : Good m p := by
  apply good_arith hp
  dsimp [arithmeticOK]
  obtain ⟨z,hz⟩:=hp.odd_of_ne_two (by omega)
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,Or.inr ?_⟩
  exact divisor_alternative m p (by omega) hp low up away
def bad (p n k i j : ℕ) : Bool :=
  decide (2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ (p-1)%j≠0)
def rejects (p n k i : ℕ) : Bool := bad p n k i (n-i) || bad p n k i (i-k)
theorem rejects_spec {p n k i : ℕ} (r : rejects p n k i = true) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬j∣p-1 := by
  have aux {j} (h : bad p n k i j = true) : 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬j∣p-1 := by
    obtain ⟨a,b,c,d⟩:=of_decide_eq_true h
    exact ⟨a,b,c,fun hv => d (Nat.mod_eq_zero_of_dvd hv)⟩
  simp only [rejects,Bool.or_eq_true] at r
  rcases r with l|r
  · exact ⟨_,aux l⟩
  · exact ⟨_,aux r⟩
def firstCheck (m p : ℕ) : Bool :=
  let n:=m/2
  let N:=(p-1)/2-m%2
  let k:=N-n
  decide (3<p ∧ 2*n+2*(m%2)-1<p ∧ 1 ≤ k ∧ 2*n<p-1 ∧ 2*k+3<n ∧ p<3*n) &&
  (decide (10*(p-1)<21*(n-k)) || (List.range (N+1)).all (rejects p n k))
theorem firstCheck_good {m p} (hp:p.Prime) (ok:firstCheck m p=true) : Good m p := by
  apply good_arith hp
  simp only [firstCheck,Bool.and_eq_true,Bool.or_eq_true] at ok
  rcases ok with ⟨u,v⟩
  obtain ⟨a,b,c,d,e,f⟩:=of_decide_eq_true u
  refine ⟨a,b,c,d,e,f,?_⟩
  rcases v with v|v
  · exact Or.inl (of_decide_eq_true v)
  · right;intro i hi;apply rejects_spec
    exact List.all_eq_true.mp v i (List.mem_range.mpr (by omega))
end StiffPrimeWitness
end

section
open Finset Nat Real
namespace StiffPrimeWitness
theorem many_primes (m : ℕ) (hm : 10^16  ≤  m) (F : Finset ℕ) (size:F.card  ≤  49)
    (lower : ∀ n : ℕ, 10^16  ≤  n → (9684/10000:ℝ)*n  ≤  Chebyshev.theta n)
    (upper : ∀ n : ℕ, 10^16  ≤  n → Chebyshev.theta n  ≤  (10296/10000:ℝ)*n) :
    ∃ p : ℕ, p.Prime ∧ m+3<p ∧ 15*p ≤ 16*m ∧ p∉F := by
  let x:=m+3
  let y:=16*m/15
  have hxy : x ≤ y := by dsimp [x,y];omega
  have hx : 10^16 ≤ x := by dsimp [x];omega
  have hy := hx.trans hxy
  let E:=primesLE y \ primesLE x
  by_contra hn
  have EF : E⊆F := by
    intro p he
    have ⟨py,px⟩:=mem_sdiff.mp he
    have ⟨le,pr⟩:=mem_primesLE.mp py
    have lt : x<p := by by_contra! h; exact px (mem_primesLE.mpr ⟨h,pr⟩)
    by_contra h; exact hn ⟨p,pr,lt,by dsimp [y] at le;omega,h⟩
  have ec : E.card ≤ 49 := (card_le_card EF).trans size
  have plus : (∑ p ∈ E,log (p:ℝ)) + Chebyshev.theta x = Chebyshev.theta y := by
    simp only [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_sdiff (primesLE_mono hxy)
  let z:=Real.sqrt (y:ℝ)
  have zpos : 0 ≤ z := Real.sqrt_nonneg _
  have zsq : z^2=(y:ℝ) := Real.sq_sqrt (by positivity)
  have high : (10^8:ℝ) ≤ z := by
    have yn : (10^16:ℝ) ≤ y := by exact_mod_cast hy
    apply Real.le_sqrt_of_sq_le
    convert yn using 1 <;> norm_num
  have total : ∑ p ∈ E, log (p:ℝ)  ≤  49*(2*z) := calc
    _  ≤  ∑ _p ∈ E, (2*z) := by
      apply sum_le_sum; intro p hp
      have py := (mem_primesLE.mp (mem_sdiff.mp hp).1).1
      have cmp := Real.sqrt_le_sqrt (show (p:ℝ) ≤ y by exact_mod_cast py)
      have hlog := Real.log_natCast_le_rpow_div p (show (0:ℝ)<1/2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at hlog
      dsimp [z]; linarith
    _  ≤  _ := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast ec
  have big := lower y hy
  have small := upper x hx
  have yclose : (16:ℝ)*m < 15*y+15 := by
    exact_mod_cast (show 16*m < 15*y+15 by dsimp [y];omega)
  have yhi : (15:ℝ)*y  ≤  16*m := by
    exact_mod_cast (show 15*y ≤ 16*m by dsimp [y];omega)
  have xeq : (x:ℝ)=m+3 := by simp [x]
  rw [xeq] at small plus
  have rad := mul_nonneg zpos (sub_nonneg.mpr high)
  nlinarith only [rad,zsq,total,plus,big,small,yclose,yhi,high]
end StiffPrimeWitness
end

section
namespace StiffPrimeWitness
theorem large_order (m : ℕ) (hm : 10^16 ≤ m) : ∃ p, Good m p := by
  obtain ⟨p,hp,lo,up,away⟩:=many_primes m hm (excluded m) (excluded_card m)
    A396456Interval.theta_lower A396456Interval.theta_upper
  exact ⟨p,good_wide (by omega) hp lo up away⟩
end StiffPrimeWitness
end

section
open Polynomial Finset
namespace StiffFiniteField
def ch (a r : ℕ) := a.descFactorial r / r.factorial
theorem ch_eq (a r : ℕ) : ch a r = a.choose r := (Nat.choose_eq_descFactorial_div_factorial a r).symm
def cnum (n N i p r : ℕ) :=
  ((p-1)^r * ch n r * ch i r * (ch N r % p)^(p-2)) % p
def jet (n N i p q x : ℕ) :=
  (∑ r ∈ range (n+1), cnum n N i p r * (n-r).descFactorial q * x^(n-r-q)) % p
noncomputable def poly (n N i p : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ range (n+1), C ((-1 : ZMod p)^r*(n.choose r : ZMod p)*(i.choose r : ZMod p)*
    (N.choose r : ZMod p)^(p-2))*X^(n-r)
theorem jet_cast (n N i p q x : ℕ) [Fact p.Prime] :
    (jet n N i p q x : ZMod p) = (derivative^[q] (poly n N i p)).eval (x : ZMod p) := by
  have hp: 1 ≤ p := (Fact.out : p.Prime).one_le
  have em : ((p-1:ℕ):ZMod p)= -1 := by rw [Nat.cast_sub hp];simp
  unfold jet poly
  rw [iterate_derivative_sum, eval_finsetSum]
  simp only [iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,eval_mul,
    eval_C,eval_pow,eval_X]
  simp [cnum,ch_eq,em,mul_assoc]
theorem deg_lb (n N i p : ℕ) [Fact p.Prime] : n ≤ (poly n N i p).natDegree := by
  apply le_natDegree_of_ne_zero
  have c : (poly n N i p).coeff n=1 := by
    unfold poly
    rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro r hr nz
      have small : n-r≠n := by have := mem_range.mp hr;omega
      rw [coeff_C_mul_X_pow]; simp [Ne.symm small]
    · simp
  simp [c]
theorem nonsplit (n N i p : ℕ) [Fact p.Prime] (w : ℕ → ℕ)
    (evals : ∀ x∈range p, jet n N i p (w x) x ≠ 0)
    (short : ∑ x∈range p, w x < n) : ¬ (poly n N i p).Splits := by
  intro splits
  let f:=poly n N i p
  have lim (x:ZMod p) : f.rootMultiplicity x ≤ w x.val := by
    by_contra! excess
    have zero := isRoot_iterate_derivative_of_lt_rootMultiplicity excess
    have val:=jet_cast n N i p (w x.val) x.val
    rw [ZMod.natCast_zmod_val] at val
    change (derivative^[w x.val] (poly n N i p)).eval x=0 at zero
    rw [zero] at val
    have small : jet n N i p (w x.val) x.val < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
    have hz := congrArg ZMod.val val
    rw [ZMod.val_natCast_of_lt small] at hz
    exact evals _ (mem_range.mpr x.val_lt) (by simpa using hz)
  have bridge : (∑ x : ZMod p, w x.val) = ∑ x∈range p, w x := by
    apply sum_bij (fun x _ => x.val)
    · intro x _;exact mem_range.mpr x.val_lt
    · intro a _ b _ e; exact ZMod.val_injective p e
    · intro y hy;exact ⟨(y:ZMod p),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hy)⟩
    · intro _ _;rfl
  have count : f.roots.card=∑ x : ZMod p, f.rootMultiplicity x := by
    simp_rw [← Polynomial.count_roots]; exact (Multiset.sum_count_eq_card (fun _ _ => mem_univ _)).symm
  have lower:=deg_lb n N i p
  change n≤f.natDegree at lower
  have ss : f.Splits:=splits
  rw [ss.natDegree_eq_card_roots,count] at lower
  exact (not_lt_of_ge (lower.trans (sum_le_sum (fun x _ => lim x)))) (bridge ▸ short)
end StiffFiniteField
end

section
open Finset
namespace StiffPrimeWitness
def rowCheck (m p i : ℕ) (rs : List ℕ) : Bool :=
  let n:=m/2
  let N:=(p-1)/2-m%2
  rejects p n (N-n) i ||
    (decide ((∑ x∈range p, rs.count x) < n) &&
    (List.range p).all (fun x => decide (StiffFiniteField.jet n N i p (rs.count x) x ≠ 0)))
def wholeCheck (m p : ℕ) (rows : List (List ℕ)) : Bool :=
  (List.range p).all fun i => rowCheck m p i (rows[i]?.getD [])
theorem directGood {m p} (hp : p.Prime) (h3 : 3<p) (hmp : 2*(m/2)+2*(m%2)-1<p)
    (rows : List (List ℕ)) (ok : wholeCheck m p rows=true) : Good m p := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨hp,h3,hmp,Or.inr ?_⟩
  intro i hi
  have h:=List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [rowCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨short,evals⟩
  · exact Or.inr (rejects_spec h)
  · left
    apply StiffFiniteField.nonsplit _ _ _ _ _ _ short
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp evals x (List.mem_range.mpr (mem_range.mp hx)))
def lowCheck (m : ℕ) (p : ℕ) :=
  ((CryptPrime.Stream.verifyFast 1 p 0 == some 0) && firstCheck m p)
def special (m : ℕ) := [11,12,13,14,15,16,21,22,23,25,27,28,29,30,31,32].contains m
def runLow : ℕ → List ℕ → Bool
  | _, [] => true
  | m,p::ps => (special m || lowCheck m p) && runLow (m+1) ps
theorem runLow_sound (spec : ∀ m, special m=true → ∃ p, Good m p) (a m : ℕ) (xs : List ℕ)
    (ok : runLow a xs=true) (am : a ≤ m) (mb : m<a+xs.length) : ∃ p, Good m p := by
  induction xs generalizing a with
  | nil => simp at mb; omega
  | cons p ps ih =>
    simp only [runLow,Bool.and_eq_true,Bool.or_eq_true] at ok
    by_cases eq : m=a
    · subst m
      rcases ok.1 with h|h
      · exact spec a h
      · simp only [lowCheck,Bool.and_eq_true,beq_iff_eq] at h
        exact ⟨_,firstCheck_good (CryptPrime.Stream.verifyFast_sound h.1) h.2⟩
    · exact ih (a+1) ok.2 (by omega) (by simp at mb;omega)
end StiffPrimeWitness
end

section
namespace StiffPrimeWitness
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows11 : List (List ℕ) := [[],[],[0,0,0],[0,0],[0,1,10],[1,1],[1,1,1],[],[],[7,9,12],[3,14],[16],[2,4,14],[],[],[6,16,18],[4],[6,17],[8,11,13]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof11 : wholeCheck 11 19 rows11=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small11 : ∃ p, Good 11 p := ⟨19, directGood (by decide) (by decide) (by decide) rows11 proof11⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows12 : List (List ℕ) := [[],[],[0,0,0,0],[],[0,0,8,19],[0],[],[],[],[1],[1,1,11,22],[],[1,1,1,1],[],[],[13,18],[19,24],[],[27],[],[],[],[],[],[],[3],[],[6,11],[12,17]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof12 : wholeCheck 12 29 rows12=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small12 : ∃ p, Good 12 p := ⟨29, directGood (by decide) (by decide) (by decide) rows12 proof12⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows13 : List (List ℕ) := [[],[],[],[],[0,0,13,19],[0,1],[1,1,5,11],[],[],[],[],[],[17,21],[],[11],[],[],[],[],[13],[],[3,7],[]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof13 : wholeCheck 13 23 rows13=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small13 : ∃ p, Good 13 p := ⟨23, directGood (by decide) (by decide) (by decide) rows13 proof13⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows14 : List (List ℕ) := [[],[],[],[],[],[0,0,1,9],[0,1,1,15],[],[],[],[],[],[10],[],[],[4],[2],[12],[22],[20],[],[],[14]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof14 : wholeCheck 14 23 rows14=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small14 : ∃ p, Good 14 p := ⟨23, directGood (by decide) (by decide) (by decide) rows14 proof14⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows15 : List (List ℕ) := [[],[],[],[0,0,0,0,34],[],[0,0],[0],[11,30,48],[],[41],[15,48],[32],[],[],[22],[6,39],[13],[],[6,24,43],[1],[1,1],[],[1,1,1,1,20],[],[],[],[14,21,30],[],[],[28],[23],[],[48],[35],[52],[],[36,43],[8,17,30,35],[20],[27],[34],[19,24,37,46],[11,18],[],[2],[19],[6],[],[31],[26],[],[],[24,33,40]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof15 : wholeCheck 15 53 rows15=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small15 : ∃ p, Good 15 p := ⟨53, directGood (by decide) (by decide) (by decide) rows15 proof15⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows16 : List (List ℕ) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[16],[],[],[],[],[],[],[],[8],[]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof16 : wholeCheck 16 23 rows16=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small16 : ∃ p, Good 16 p := ⟨23, directGood (by decide) (by decide) (by decide) rows16 proof16⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows21 : List (List ℕ) := [[],[],[],[0,0,0,0,0,0,0,5],[],[],[],[],[],[],[1,1,1,1,1,1,1,25],[],[],[],[20],[17],[],[],[5,7,11,25],[10],[5],[],[25],[20],[5,19,23,25],[],[],[13],[10]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof21 : wholeCheck 21 29 rows21=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small21 : ∃ p, Good 21 p := ⟨29, directGood (by decide) (by decide) (by decide) rows21 proof21⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows22 : List (List ℕ) := [[],[],[],[],[0,0,0,0,0,0,0,1],[],[],[0,0,0,0,1,1,1,1,15],[],[],[0,1,1,1,1,1,1,1],[],[],[],[],[2,24],[],[],[2],[3],[13,17],[20,27],[3,10],[13,17],[27],[28],[],[],[6,28]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof22 : wholeCheck 22 29 rows22=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small22 : ∃ p, Good 22 p := ⟨29, directGood (by decide) (by decide) (by decide) rows22 proof22⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows23 : List (List ℕ) := [[],[],[],[],[0,0,0,0,0,0,0,1,1],[],[],[],[],[0,0,1,1,1,1,1,1,1],[],[],[],[],[],[],[2,4,11],[],[],[],[24],[15],[6],[],[],[],[19,26,28],[],[]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof23 : wholeCheck 23 29 rows23=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small23 : ∃ p, Good 23 p := ⟨29, directGood (by decide) (by decide) (by decide) rows23 proof23⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows25 : List (List ℕ) := [[],[],[],[],[],[0,0,0,0,0,0,0],[0,0,0,0,0,0,6],[],[],[0,0,0,1],[0,0,1,1,8,36],[0,1,1,1],[],[],[1,1,1,1,1,1,38],[1,1,1,1,1,1,1],[],[],[],[],[],[7],[21],[],[],[5,6],[],[],[26],[],[],[34],[10],[],[],[18],[],[],[38,39],[],[],[23],[37]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof25 : wholeCheck 25 43 rows25=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small25 : ∃ p, Good 25 p := ⟨43, directGood (by decide) (by decide) (by decide) rows25 proof25⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows27 : List (List ℕ) := [[],[],[],[0,0,0,0,0,0,0,0,0,0],[],[0,0,0,0,0,0,0,0,30],[],[],[0,0,0,0,0,1,1,12],[],[],[0,0,1,1,1,1,1,30],[],[],[1,1,1,1,1,1,1,1,12],[],[1,1,1,1,1,1,1,1,1,1],[],[],[],[11,25],[12],[10,39],[8,22,34],[],[6,26],[2,27,28,31,35,36,39],[15],[20,26],[],[21],[],[16,22],[27],[3,6,7,11,14,15,40],[16,36],[],[8,20,34],[3,32],[30],[17,31]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof27 : wholeCheck 27 41 rows27=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small27 : ∃ p, Good 27 p := ⟨41, directGood (by decide) (by decide) (by decide) rows27 proof27⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows28 : List (List ℕ) := [[],[],[],[],[0,0,0,0,0,0,0,0,0,0,38],[],[0,0,0,0,0,0,0,0],[],[],[],[0,0,0,0,1,1,1,1,11,31],[],[],[],[1,1,1,1,1,1,1,1],[],[1,1,1,1,1,1,1,1,1,1,4],[],[],[],[],[],[40],[13],[15,38],[],[],[11,38],[3,39],[12,14],[],[],[28,30],[3,39],[4,31],[],[],[4,27],[29],[2],[]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof28 : wholeCheck 28 41 rows28=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small28 : ∃ p, Good 28 p := ⟨41, directGood (by decide) (by decide) (by decide) rows28 proof28⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows29 : List (List ℕ) := [[],[],[],[],[0,0,0,0,0,0,0,0,0,0,10],[],[0,0,0,0,0,0,0,0,1,30],[],[],[0,0,0,0,0,1,1,1,1,25],[0,0,0,0,1,1,1,1,1,17],[],[],[0,1,1,1,1,1,1,1,1,12],[],[1,1,1,1,1,1,1,1,1,1,32],[],[],[],[],[5,8],[9,17,21],[28],[35],[25],[4,5,15,21,32,40],[],[12],[],[9,30],[7,35],[12,33],[],[30],[],[2,10,21,27,37,38],[17],[7],[14],[21,25,33],[34,37]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof29 : wholeCheck 29 41 rows29=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small29 : ∃ p, Good 29 p := ⟨41, directGood (by decide) (by decide) (by decide) rows29 proof29⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows30 : List (List ℕ) := [[],[],[],[],[],[0,0,0,0,0,0,0,0,0,0,2,15,37],[],[0,0,0,0,0,0,0,0,1,1,5,20,37],[],[],[0,0,0,0,0,1,1,1,1,1,12,21,30],[],[],[0,0,1,1,1,1,1,1,1,1,5,22,37],[],[1,1,1,1,1,1,1,1,1,1,5,27,40],[],[],[],[],[],[38],[18,29],[22,30],[23],[],[2,9,10,33,37],[16,23],[10,40],[],[],[],[],[2,32],[19,26],[5,9,32,33,40],[],[19],[12,20],[13,24],[4]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof30 : wholeCheck 30 41 rows30=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small30 : ∃ p, Good 30 p := ⟨41, directGood (by decide) (by decide) (by decide) rows30 proof30⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows31 : List (List ℕ) := [[],[],[],[0,0,0,0,0,0,0,0,0,0,0,0,1],[],[],[0,0,0,0,0,0,0,0,0,1,1,1,1],[],[],[],[],[0,0,0,0,1,1,1,1,1,1,1,1,1],[],[],[0,1,1,1,1,1,1,1,1,1,1,1,1],[],[],[],[16,27],[28],[2],[],[29],[27],[],[],[],[3,19,35],[],[],[],[11],[9],[],[36],[10],[11,22]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof31 : wholeCheck 31 37 rows31=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small31 : ∃ p, Good 31 p := ⟨37, directGood (by decide) (by decide) (by decide) rows31 proof31⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def rows32 : List (List ℕ) := [[],[],[],[],[],[],[0,0,0,0,0,0,0,0,0,0,1,1,38],[],[0,0,0,0,0,0,0,0,1,1,1,1,15,16],[],[],[],[0,0,0,0,1,1,1,1,1,1,1,1,26,27],[],[0,0,1,1,1,1,1,1,1,1,1,1,4],[],[],[],[],[],[],[3,12],[],[],[4],[],[],[],[28],[],[24,38],[4,18],[],[14],[],[],[],[38],[],[],[30,39]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem proof32 : wholeCheck 32 41 rows32=true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem small32 : ∃ p, Good 32 p := ⟨41, directGood (by decide) (by decide) (by decide) rows32 proof32⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem certified_special (m : ℕ) (h : special m=true) : ∃ p, Good m p := by
  simp [special,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact small11
  · exact small12
  · exact small13
  · exact small14
  · exact small15
  · exact small16
  · exact small21
  · exact small22
  · exact small23
  · exact small25
  · exact small27
  · exact small28
  · exact small29
  · exact small30
  · exact small31
  · exact small32
end StiffPrimeWitness
end

section
namespace StiffPrimeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low11 : List ℕ := [0,0,0,0,0,0,23,23,23,23,0,0,0,29,0,29,0,0,0,0,0,0,47,47]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low11_ok : runLow 11 low11=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low35 : List ℕ := [47,47,41,47,43,43,47,47,47,47,53,53,53,53,53,53,59,59,59,59,59,59,71,61]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low35_ok : runLow 35 low35=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low59 : List ℕ := [67,67,71,67,67,67,71,71,71,71,79,73,83,79,79,79,79,79,83,83,83,83,89,89]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low59_ok : runLow 59 low59=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low83 : List ℕ := [89,89,89,89,97,101,97,97,97,101,97,97,103,101,101,101,103,103,107,107,107,107,109,109]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low83_ok : runLow 83 low83=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low107 : List ℕ := [113,113,113,113,131,131,127,131,127,127,127,127,131,127,127,127,131,127,131,131,131,131,137,137]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low107_ok : runLow 107 low107=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low131 : List ℕ := [137,137,137,137,139,139,149,149,149,149,149,149,149,149,149,149,151,151,157,157,157,157,157,157]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low131_ok : runLow 131 low131=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low155 : List ℕ := [163,163,163,163,163,163,167,167,167,167,173,173,173,173,173,173,179,179,179,179,179,179,181,181]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low155_ok : runLow 155 low155=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low179 : List ℕ := [191,191,191,191,191,191,191,191,191,191,193,193,197,197,197,197,199,199,211,211,211,211,211,211]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low179_ok : runLow 179 low179=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low203 : List ℕ := [211,211,223,211,211,211,223,223,223,223,223,223,223,223,223,223,223,223,227,227,227,227,229,229]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low203_ok : runLow 203 low203=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low227 : List ℕ := [233,233,233,233,239,239,239,239,239,239,241,241,251,251,251,251,251,251,251,251,251,251,257,257]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low227_ok : runLow 227 low227=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low251 : List ℕ := [257,257,257,257,263,263,263,263,263,263,269,269,269,269,269,269,271,271,277,277,277,277,277,277]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low251_ok : runLow 251 low251=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low275 : List ℕ := [281,281,281,281,283,283,293,293,293,293,293,293,293,293,293,293,307,307,307,307,307,307,307,307]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low275_ok : runLow 275 low275=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low299 : List ℕ := [307,307,307,307,307,307,311,311,311,311,313,313,317,317,317,317,331,331,331,331,331,331,331,331]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low299_ok : runLow 299 low299=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low323 : List ℕ := [331,331,331,331,331,331,337,337,337,337,337,337,347,347,347,347,347,347,347,347,347,347,349,349]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low323_ok : runLow 323 low323=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low347 : List ℕ := [353,353,353,353,359,359,359,359,359,359,367,367,367,367,367,367,367,367,373,373,373,373,373,373]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low347_ok : runLow 347 low347=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low371 : List ℕ := [379,379,379,379,379,379,383,383,383,383,389,389,389,389,389,389,397,397,397,397,397,397,397,397]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low371_ok : runLow 371 low371=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low395 : List ℕ := [401,401,401,401,409,409,409,409,409,409,409,409,419,419,419,419,419,419,419,419,419,419,421,421]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low395_ok : runLow 395 low395=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low419 : List ℕ := [431,431,431,431,431,431,431,431,431,431,433,433,439,439,439,439,439,439,443,443,443,443,449,449]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low419_ok : runLow 419 low419=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low443 : List ℕ := [449,449,449,449,457,457,457,457,457,457,457,457,461,461,461,461,463,463,467,467,467,467,479,479]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low443_ok : runLow 443 low443=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low467 : List ℕ := [479,479,479,479,479,479,479,479,479,479,487,487,487,487,487,487,487,487,491,491,491,491,499,499]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low467_ok : runLow 467 low467=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low491 : List ℕ := [499,499,499,499,499,499,503,503,503,503,509,509,509,509,509,509,521,521,521,521,521,521,521,521]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low491_ok : runLow 491 low491=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low515 : List ℕ := [521,521,521,521,523,523,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541,541]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low515_ok : runLow 515 low515=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low539 : List ℕ := [547,547,547,547,547,547,557,557,557,557,557,557,557,557,557,557,563,563,563,563,563,563,569,569]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low539_ok : runLow 539 low539=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low563 : List ℕ := [569,569,569,569,571,571,577,577,577,577,577,577,587,587,587,587,587,587,587,587,587,587,593,593]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low563_ok : runLow 563 low563=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low587 : List ℕ := [593,593,593,593,599,599,599,599,599,599,601,601,607,607,607,607,607,607,613,613,613,613,613,613]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low587_ok : runLow 587 low587=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low611 : List ℕ := [617,617,617,617,619,619,631,631,631,631,631,631,631,631,631,631,631,631,641,641,641,641,641,641]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low611_ok : runLow 611 low611=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low635 : List ℕ := [641,641,641,641,643,643,647,647,647,647,653,653,653,653,653,653,659,659,659,659,659,659,661,661]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low635_ok : runLow 635 low635=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low659 : List ℕ := [673,673,673,673,673,673,673,673,673,673,673,673,677,677,677,677,683,683,683,683,683,683,691,691]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low659_ok : runLow 659 low659=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low683 : List ℕ := [691,691,691,691,691,691,701,701,701,701,701,701,701,701,701,701,709,709,709,709,709,709,709,709]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low683_ok : runLow 683 low683=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low707 : List ℕ := [719,719,719,719,719,719,719,719,719,719,727,727,727,727,727,727,727,727,733,733,733,733,733,733]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low707_ok : runLow 707 low707=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low731 : List ℕ := [739,739,739,739,739,739,743,743,743,743,751,751,751,751,751,751,751,751,757,757,757,757,757,757]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low731_ok : runLow 731 low731=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low755 : List ℕ := [761,761,761,761,769,769,769,769,769,769,769,769,773,773,773,773,787,787,787,787,787,787,787,787]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low755_ok : runLow 755 low755=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low779 : List ℕ := [787,787,787,787,787,787,797,797,797,797,797,797,797,797,797,797,809,809,809,809,809,809,809,809]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low779_ok : runLow 779 low779=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low803 : List ℕ := [809,809,809,809,811,811,821,821,821,821,821,821,821,821,821,821,823,823,827,827,827,827,829,829]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low803_ok : runLow 803 low803=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low827 : List ℕ := [839,839,839,839,839,839,839,839,839,839,853,853,853,853,853,853,853,853,853,853,853,853,853,853]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low827_ok : runLow 827 low827=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low851 : List ℕ := [857,857,857,857,859,859,863,863,863,863,877,877,877,877,877,877,877,877,877,877,877,877,877,877]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low851_ok : runLow 851 low851=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low875 : List ℕ := [881,881,881,881,883,883,887,887,887,887,907,907,907,907,907,907,907,907,907,907,907,907,907,907]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low875_ok : runLow 875 low875=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low899 : List ℕ := [907,907,907,907,907,907,911,911,911,911,919,919,919,919,919,919,919,919,929,929,929,929,929,929]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low899_ok : runLow 899 low899=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low923 : List ℕ := [929,929,929,929,937,937,937,937,937,937,937,937,941,941,941,941,947,947,947,947,947,947,953,953]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low923_ok : runLow 923 low923=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low947 : List ℕ := [953,953,953,953,967,967,967,967,967,967,967,967,967,967,967,967,967,967,971,971,971,971,977,977]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low947_ok : runLow 947 low947=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low971 : List ℕ := [977,977,977,977,983,983,983,983,983,983,991,991,991,991,991,991,991,991,997,997,997,997,997,997]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low971_ok : runLow 971 low971=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low995 : List ℕ := [1009,1009,1009,1009,1009,1009,1009,1009,1009,1009,1009,1009,1013,1013,1013,1013,1019,1019,1019,1019,1019,1019,1021,1021]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low995_ok : runLow 995 low995=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1019 : List ℕ := [1031,1031,1031,1031,1031,1031,1031,1031,1031,1031,1033,1033,1039,1039,1039,1039,1039,1039,1049,1049,1049,1049,1049,1049]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1019_ok : runLow 1019 low1019=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1043 : List ℕ := [1049,1049,1049,1049,1051,1051,1061,1061,1061,1061,1061,1061,1061,1061,1061,1061,1063,1063,1069,1069,1069,1069,1069,1069]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1043_ok : runLow 1043 low1043=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1067 : List ℕ := [1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1087,1091,1091,1091,1091,1093,1093]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1067_ok : runLow 1067 low1067=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1091 : List ℕ := [1097,1097,1097,1097,1103,1103,1103,1103,1103,1103,1109,1109,1109,1109,1109,1109,1117,1117,1117,1117,1117,1117,1117,1117]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1091_ok : runLow 1091 low1091=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1115 : List ℕ := [1123,1123,1123,1123,1123,1123,1129,1129,1129,1129,1129,1129,1151,1151,1151,1151,1151,1151,1151,1151,1151,1151,1151,1151]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1115_ok : runLow 1115 low1115=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1139 : List ℕ := [1151,1151,1151,1151,1151,1151,1151,1151,1151,1151,1153,1153,1163,1163,1163,1163,1163,1163,1163,1163,1163,1163,1171,1171]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1139_ok : runLow 1139 low1139=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1163 : List ℕ := [1171,1171,1171,1171,1171,1171,1181,1181,1181,1181,1181,1181,1181,1181,1181,1181,1187,1187,1187,1187,1187,1187,1193,1193]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1163_ok : runLow 1163 low1163=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1187 : List ℕ := [1193,1193,1193,1193,1201,1201,1201,1201,1201,1201,1201,1201,1213,1213,1213,1213,1213,1213,1213,1213,1213,1213,1213,1213]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1187_ok : runLow 1187 low1187=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1211 : List ℕ := [1217,1217,1217,1217,1223,1223,1223,1223,1223,1223,1229,1229,1229,1229,1229,1229,1231,1231,1237,1237,1237,1237,1237,1237]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1211_ok : runLow 1211 low1211=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1235 : List ℕ := [1249,1249,1249,1249,1249,1249,1249,1249,1249,1249,1249,1249,1259,1259,1259,1259,1259,1259,1259,1259,1259,1259,1277,1277]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1235_ok : runLow 1235 low1235=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1259 : List ℕ := [1277,1277,1277,1277,1277,1277,1277,1277,1277,1277,1277,1277,1277,1277,1277,1277,1279,1279,1283,1283,1283,1283,1289,1289]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1259_ok : runLow 1259 low1259=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1283 : List ℕ := [1289,1289,1289,1289,1291,1291,1297,1297,1297,1297,1297,1297,1301,1301,1301,1301,1303,1303,1307,1307,1307,1307,1319,1319]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1283_ok : runLow 1283 low1283=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private def low1307 : List ℕ := [1319,1319,1319,1319,1319,1319,1319,1319,1319,1319,1321,1321,1327,1327,1327,1327,1327,1327,1361,1361,1361]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem low1307_ok : runLow 1307 low1307=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem small_orders (m : ℕ) (lo : 11 ≤ m) (hi : m < 1328) : ∃ p, Good m p := by
  by_cases b2 : m < 659
  ·
    by_cases b4 : m < 323
    ·
      by_cases b6 : m < 155
      ·
        by_cases b8 : m < 83
        ·
          by_cases b10 : m < 35
          ·
            exact runLow_sound certified_special 11 m low11 low11_ok (by omega) (by change m < 35; omega)
          ·
            by_cases b12 : m < 59
            ·
              exact runLow_sound certified_special 35 m low35 low35_ok (by omega) (by change m < 59; omega)
            ·
              exact runLow_sound certified_special 59 m low59 low59_ok (by omega) (by change m < 83; omega)
        ·
          by_cases b10 : m < 107
          ·
            exact runLow_sound certified_special 83 m low83 low83_ok (by omega) (by change m < 107; omega)
          ·
            by_cases b12 : m < 131
            ·
              exact runLow_sound certified_special 107 m low107 low107_ok (by omega) (by change m < 131; omega)
            ·
              exact runLow_sound certified_special 131 m low131 low131_ok (by omega) (by change m < 155; omega)
      ·
        by_cases b8 : m < 227
        ·
          by_cases b10 : m < 179
          ·
            exact runLow_sound certified_special 155 m low155 low155_ok (by omega) (by change m < 179; omega)
          ·
            by_cases b12 : m < 203
            ·
              exact runLow_sound certified_special 179 m low179 low179_ok (by omega) (by change m < 203; omega)
            ·
              exact runLow_sound certified_special 203 m low203 low203_ok (by omega) (by change m < 227; omega)
        ·
          by_cases b10 : m < 275
          ·
            by_cases b12 : m < 251
            ·
              exact runLow_sound certified_special 227 m low227 low227_ok (by omega) (by change m < 251; omega)
            ·
              exact runLow_sound certified_special 251 m low251 low251_ok (by omega) (by change m < 275; omega)
          ·
            by_cases b12 : m < 299
            ·
              exact runLow_sound certified_special 275 m low275 low275_ok (by omega) (by change m < 299; omega)
            ·
              exact runLow_sound certified_special 299 m low299 low299_ok (by omega) (by change m < 323; omega)
    ·
      by_cases b6 : m < 491
      ·
        by_cases b8 : m < 395
        ·
          by_cases b10 : m < 347
          ·
            exact runLow_sound certified_special 323 m low323 low323_ok (by omega) (by change m < 347; omega)
          ·
            by_cases b12 : m < 371
            ·
              exact runLow_sound certified_special 347 m low347 low347_ok (by omega) (by change m < 371; omega)
            ·
              exact runLow_sound certified_special 371 m low371 low371_ok (by omega) (by change m < 395; omega)
        ·
          by_cases b10 : m < 443
          ·
            by_cases b12 : m < 419
            ·
              exact runLow_sound certified_special 395 m low395 low395_ok (by omega) (by change m < 419; omega)
            ·
              exact runLow_sound certified_special 419 m low419 low419_ok (by omega) (by change m < 443; omega)
          ·
            by_cases b12 : m < 467
            ·
              exact runLow_sound certified_special 443 m low443 low443_ok (by omega) (by change m < 467; omega)
            ·
              exact runLow_sound certified_special 467 m low467 low467_ok (by omega) (by change m < 491; omega)
      ·
        by_cases b8 : m < 563
        ·
          by_cases b10 : m < 515
          ·
            exact runLow_sound certified_special 491 m low491 low491_ok (by omega) (by change m < 515; omega)
          ·
            by_cases b12 : m < 539
            ·
              exact runLow_sound certified_special 515 m low515 low515_ok (by omega) (by change m < 539; omega)
            ·
              exact runLow_sound certified_special 539 m low539 low539_ok (by omega) (by change m < 563; omega)
        ·
          by_cases b10 : m < 611
          ·
            by_cases b12 : m < 587
            ·
              exact runLow_sound certified_special 563 m low563 low563_ok (by omega) (by change m < 587; omega)
            ·
              exact runLow_sound certified_special 587 m low587 low587_ok (by omega) (by change m < 611; omega)
          ·
            by_cases b12 : m < 635
            ·
              exact runLow_sound certified_special 611 m low611 low611_ok (by omega) (by change m < 635; omega)
            ·
              exact runLow_sound certified_special 635 m low635 low635_ok (by omega) (by change m < 659; omega)
  ·
    by_cases b4 : m < 995
    ·
      by_cases b6 : m < 827
      ·
        by_cases b8 : m < 731
        ·
          by_cases b10 : m < 683
          ·
            exact runLow_sound certified_special 659 m low659 low659_ok (by omega) (by change m < 683; omega)
          ·
            by_cases b12 : m < 707
            ·
              exact runLow_sound certified_special 683 m low683 low683_ok (by omega) (by change m < 707; omega)
            ·
              exact runLow_sound certified_special 707 m low707 low707_ok (by omega) (by change m < 731; omega)
        ·
          by_cases b10 : m < 779
          ·
            by_cases b12 : m < 755
            ·
              exact runLow_sound certified_special 731 m low731 low731_ok (by omega) (by change m < 755; omega)
            ·
              exact runLow_sound certified_special 755 m low755 low755_ok (by omega) (by change m < 779; omega)
          ·
            by_cases b12 : m < 803
            ·
              exact runLow_sound certified_special 779 m low779 low779_ok (by omega) (by change m < 803; omega)
            ·
              exact runLow_sound certified_special 803 m low803 low803_ok (by omega) (by change m < 827; omega)
      ·
        by_cases b8 : m < 899
        ·
          by_cases b10 : m < 851
          ·
            exact runLow_sound certified_special 827 m low827 low827_ok (by omega) (by change m < 851; omega)
          ·
            by_cases b12 : m < 875
            ·
              exact runLow_sound certified_special 851 m low851 low851_ok (by omega) (by change m < 875; omega)
            ·
              exact runLow_sound certified_special 875 m low875 low875_ok (by omega) (by change m < 899; omega)
        ·
          by_cases b10 : m < 947
          ·
            by_cases b12 : m < 923
            ·
              exact runLow_sound certified_special 899 m low899 low899_ok (by omega) (by change m < 923; omega)
            ·
              exact runLow_sound certified_special 923 m low923 low923_ok (by omega) (by change m < 947; omega)
          ·
            by_cases b12 : m < 971
            ·
              exact runLow_sound certified_special 947 m low947 low947_ok (by omega) (by change m < 971; omega)
            ·
              exact runLow_sound certified_special 971 m low971 low971_ok (by omega) (by change m < 995; omega)
    ·
      by_cases b6 : m < 1163
      ·
        by_cases b8 : m < 1067
        ·
          by_cases b10 : m < 1019
          ·
            exact runLow_sound certified_special 995 m low995 low995_ok (by omega) (by change m < 1019; omega)
          ·
            by_cases b12 : m < 1043
            ·
              exact runLow_sound certified_special 1019 m low1019 low1019_ok (by omega) (by change m < 1043; omega)
            ·
              exact runLow_sound certified_special 1043 m low1043 low1043_ok (by omega) (by change m < 1067; omega)
        ·
          by_cases b10 : m < 1115
          ·
            by_cases b12 : m < 1091
            ·
              exact runLow_sound certified_special 1067 m low1067 low1067_ok (by omega) (by change m < 1091; omega)
            ·
              exact runLow_sound certified_special 1091 m low1091 low1091_ok (by omega) (by change m < 1115; omega)
          ·
            by_cases b12 : m < 1139
            ·
              exact runLow_sound certified_special 1115 m low1115 low1115_ok (by omega) (by change m < 1139; omega)
            ·
              exact runLow_sound certified_special 1139 m low1139 low1139_ok (by omega) (by change m < 1163; omega)
      ·
        by_cases b8 : m < 1235
        ·
          by_cases b10 : m < 1187
          ·
            exact runLow_sound certified_special 1163 m low1163 low1163_ok (by omega) (by change m < 1187; omega)
          ·
            by_cases b12 : m < 1211
            ·
              exact runLow_sound certified_special 1187 m low1187 low1187_ok (by omega) (by change m < 1211; omega)
            ·
              exact runLow_sound certified_special 1211 m low1211 low1211_ok (by omega) (by change m < 1235; omega)
        ·
          by_cases b10 : m < 1283
          ·
            by_cases b12 : m < 1259
            ·
              exact runLow_sound certified_special 1235 m low1235 low1235_ok (by omega) (by change m < 1259; omega)
            ·
              exact runLow_sound certified_special 1259 m low1259 low1259_ok (by omega) (by change m < 1283; omega)
          ·
            by_cases b12 : m < 1307
            ·
              exact runLow_sound certified_special 1283 m low1283 low1283_ok (by omega) (by change m < 1307; omega)
            ·
              exact runLow_sound certified_special 1307 m low1307 low1307_ok (by omega) (by change m < 1328; omega)
end StiffPrimeWitness
end

section
namespace StiffPrimeWitness
def ladder (top : ℕ) : ℕ → List (ℕ×ℕ) → Bool
  | a, [] => decide (top ≤ a)
  | a, (p,b)::tail =>
    decide (a+3<p ∧ 41*(p-1)<42*a) && (CryptPrime.Stream.verifyFast 2 p b == some 0) && ladder top (p-3) tail
theorem ladder_sound (a top m : ℕ) (xs : List (ℕ×ℕ)) (ok : ladder top a xs=true)
    (lm :1328 ≤ m) (ma:a ≤ m) (mt:m<top) : ∃ p, Good m p := by
  induction xs generalizing a with
  | nil =>
    have h : top ≤ a := of_decide_eq_true ok
    omega
  | cons item more ih =>
    obtain ⟨p,b⟩:=item
    simp only [ladder,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨lower,upper⟩,prime⟩,tail⟩:=ok
    by_cases cover : m+3<p
    · have hp:=CryptPrime.Stream.verifyFast_sound prime
      exact ⟨p,good_narrow lm hp cover (by omega)⟩
    · exact ih (p-3) tail (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad0 : List (ℕ × ℕ) := [(1361,0),(1381,0),(1409,0),(1439,0),(1471,0),(1499,0),(1531,0),(1559,0),(1583,0),(1619,0),(1637,0),(1669,0),(1699,0),(1733,0),(1759,0),(1789,0),(1823,0),(1861,0),(1901,0),(1933,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad0_ok : ladder 1930 1328 lad0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad1 : List (ℕ × ℕ) := [(1973,0),(2017,0),(2063,0),(2111,0),(2153,0),(2203,0),(2251,0),(2297,0),(2347,0),(2399,0),(2447,0),(2503,0),(2557,0),(2617,0),(2677,0),(2731,0),(2791,0),(2851,0),(2917,0),(2971,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad1_ok : ladder 2968 1930 lad1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad2 : List (ℕ × ℕ) := [(3041,0),(3109,0),(3181,0),(3253,0),(3329,0),(3407,0),(3469,0),(3547,0),(3631,0),(3709,0),(3797,0),(3881,0),(3967,0),(4057,0),(4153,0),(4243,0),(4339,0),(4441,0),(4547,0),(4651,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad2_ok : ladder 4648 2968 lad2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad3 : List (ℕ × ℕ) := [(4759,0),(4871,0),(4987,0),(5101,0),(5209,0),(5333,0),(5449,0),(5573,0),(5701,0),(5827,0),(5953,0),(6091,0),(6229,0),(6373,0),(6521,0),(6673,0),(6833,0),(6997,0),(7159,0),(7331,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad3_ok : ladder 7328 4648 lad3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad4 : List (ℕ × ℕ) := [(7507,0),(7687,0),(7867,0),(8053,0),(8243,0),(8431,0),(8629,0),(8837,0),(9049,0),(9257,0),(9479,0),(9697,0),(9931,0),(10169,0),(10399,0),(10639,0),(10891,0),(11149,0),(11411,0),(11681,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad4_ok : ladder 11678 7328 lad4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad5 : List (ℕ × ℕ) := [(11959,0),(12241,0),(12527,0),(12829,0),(13127,0),(13441,0),(13763,0),(14087,0),(14423,0),(14771,0),(15121,0),(15473,0),(15823,0),(16193,0),(16573,0),(16963,0),(17359,0),(17761,0),(18191,0),(18617,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad5_ok : ladder 18614 11678 lad5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad6 : List (ℕ × ℕ) := [(19051,0),(19507,0),(19979,0),(20443,0),(20939,0),(21433,0),(21943,0),(22469,0),(23011,0),(23567,0),(24137,0),(24709,0),(25309,0),(25919,0),(26539,0),(27179,0),(27827,0),(28499,0),(29191,0),(29881,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad6_ok : ladder 29878 18614 lad6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad7 : List (ℕ × ℕ) := [(30593,0),(31337,0),(32099,0),(32869,0),(33647,0),(34457,0),(35291,0),(36137,0),(37013,0),(37907,0),(38821,0),(39761,0),(40709,0),(41687,0),(42701,0),(43721,0),(44777,0),(45863,0),(46957,0),(48091,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad7_ok : ladder 48088 29878 lad7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad8 : List (ℕ × ℕ) := [(49261,0),(50459,0),(51683,0),(52937,0),(54217,0),(55529,0),(56873,0),(58243,0),(59659,0),(61099,0),(62581,0),(64091,0),(65651,0),(67247,0),(68881,0),(70549,0),(72253,0),(73999,0),(75797,0),(77641,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad8_ok : ladder 77638 48088 lad8 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad9 : List (ℕ × ℕ) := [(79531,0),(81463,0),(83443,0),(85469,0),(87547,0),(89671,0),(91841,0),(94063,0),(96353,0),(98689,0),(101089,928),(103457,4),(105953,4),(108529,416),(111109,2),(113797,2),(116533,2),(119321,4),(122209,40),(125101,2)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad9_ok : ladder 125098 77638 lad9 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad10 : List (ℕ × ℕ) := [(128113,48),(131041,32),(134161,40),(137393,4),(140617,1344),(143881,40),(147377,4),(150961,80),(154369,40),(158113,8),(161921,4),(165857,4),(169777,8),(173729,4),(177953,4),(182209,176),(186649,144),(191161,736),(195817,8),(200569,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad10_ok : ladder 200566 125098 lad10 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad11 : List (ℕ × ℕ) := [(205441,144),(210401,208),(215497,8),(220721,4),(226001,4),(231241,40),(236737,32),(242441,24),(248201,4),(254041,80),(260209,176),(266449,80),(272537,4),(279137,4),(285937,144),(292801,40),(299881,352),(307129,928),(314569,40),(322057,48)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad11_ok : ladder 322054 200566 lad11 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad12 : List (ℕ × ℕ) := [(329801,4),(337793,4),(345601,800),(354017,4),(362561,4),(371281,160),(380329,40),(389513,4),(398729,24),(408433,8),(418321,80),(428401,160),(438769,144),(449441,24),(460289,4),(471281,4),(482633,24),(494041,144),(505969,80),(518233,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad12_ok : ladder 518230 322054 lad12 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad13 : List (ℕ × ℕ) := [(530641,288),(543553,8),(556769,4),(570113,4),(583969,1088),(598193,8),(612481,32),(627329,4),(642529,40),(658001,4),(674017,8),(690433,48),(707153,4),(724001,4),(741473,4),(759553,8),(777857,4),(796801,40),(815953,8),(835441,176)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad13_ok : ladder 835438 518230 lad13 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad14 : List (ℕ × ℕ) := [(855713,4),(876481,32),(897601,176),(919393,48),(941489,4),(964433,4),(987713,4),(1011601,176),(1036129,80),(1061057,8),(1086913,160),(1112977,8),(1139713,208),(1167409,40),(1195681,32),(1224529,40),(1254257,4),(1284641,4),(1315969,80),(1348033,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad14_ok : ladder 1348030 835438 lad14 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad15 : List (ℕ × ℕ) := [(1380817,8),(1414321,40),(1448593,8),(1483681,176),(1519201,40),(1555633,8),(1593409,160),(1631521,160),(1671121,416),(1711153,48),(1752721,40),(1795201,144),(1837681,40),(1882369,40),(1928257,8),(1975249,736),(2023201,144),(2071921,40),(2121793,48),(2172673,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad15_ok : ladder 2172670 1348030 lad15 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad16 : List (ℕ × ℕ) := [(2225569,40),(2279393,4),(2333857,8),(2389729,40),(2447329,160),(2506337,4),(2567041,32),(2629537,48),(2693377,8),(2758337,4),(2824097,4),(2892289,32),(2961377,4),(3033409,144),(3107329,160),(3182657,4),(3259649,24),(3338017,48),(3417569,4),(3500353,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad16_ok : ladder 3500350 2172670 lad16 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad17 : List (ℕ × ℕ) := [(3581953,8),(3668257,8),(3757601,4),(3848833,8),(3942401,4),(4037729,4),(4135297,288),(4235041,40),(4337537,4),(4441729,40),(4547329,40),(4657537,40),(4770977,4),(4887073,8),(5005057,8),(5126977,8),(5250689,4),(5378689,80),(5508001,160),(5640961,80)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad17_ok : ladder 5640958 3500350 lad17 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad18 : List (ℕ × ℕ) := [(5778433,48),(5918401,176),(6061921,40),(6209729,4),(6360449,4),(6515329,80),(6674177,8),(6835201,80),(7001089,80),(7171201,144),(7344577,8),(7521793,8),(7705153,8),(7891361,208),(8083297,80),(8279233,8),(8480513,4),(8686721,24),(8897153,4),(9112193,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad18_ok : ladder 9112190 5640958 lad18 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad19 : List (ℕ × ℕ) := [(9332801,4),(9560321,4),(9789121,40),(10027009,40),(10271297,8),(10518401,4),(10774657,48),(11036609,40),(11304961,40),(11580161,4),(11860993,8),(12148033,8),(12444097,8),(12745921,288),(13055233,8),(13372993,8),(13689601,80),(14022913,48),(14361601,144),(14710081,416)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad19_ok : ladder 14710078 9112190 lad19 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad20 : List (ℕ × ℕ) := [(15068161,32),(15434369,4),(15809281,40),(16194817,8),(16589057,4),(16992769,40),(17406401,4),(17826881,4),(18258241,192),(18698497,8),(19153921,40),(19618817,8),(20095489,80),(20584001,4),(21084673,416),(21598657,40),(22125377,4),(22663681,40),(23214721,40),(23779009,160)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad20_ok : ladder 23779006 14710078 lad20 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad21 : List (ℕ × ℕ) := [(24358273,928),(24951809,4),(25554433,8),(26172929,4),(26810369,4),(27461633,8),(28131329,4),(28816897,8),(29519617,48),(30236993,4),(30973697,4),(31728577,8),(32500801,144),(33292801,40),(34101761,4),(34930817,4),(35781761,112),(36650881,144),(37533697,8),(38442241,144)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad21_ok : ladder 38442238 23779006 lad21 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad22 : List (ℕ × ℕ) := [(39379201,160),(40337281,40),(41317121,4),(42319873,48),(43344001,352),(44400641,4),(45467137,8),(46565377,8),(47688577,40),(48850561,160),(50034433,8),(51244801,40),(52494593,4),(53773697,4),(55084801,608),(56424961,288),(57790721,4),(59200129,352),(60641281,80),(62112641,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad22_ok : ladder 62112638 38442238 lad22 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad23 : List (ℕ × ℕ) := [(63624193,8),(65174017,8),(66763393,8),(68390401,928),(70055681,4),(71757313,48),(73498753,8),(75280129,832),(77110529,4),(78984833,4),(80910593,4),(82878721,80),(84896641,144),(86957569,80),(89057281,176),(91228801,176),(93442561,3136),(95719937,8),(98050177,8),(100440577,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad23_ok : ladder 100440574 62112638 lad23 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad24 : List (ℕ × ℕ) := [(102889601,40),(105395201,24),(107965313,4),(110584321,160),(113272321,144),(116034689,4),(118851841,176),(121744897,8),(124703489,4),(127742081,4),(130857217,48),(134027521,40),(137294081,4),(140634881,4),(144061441,40),(147566849,24),(151141121,4),(154796801,24),(158561281,80),(162428417,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad24_ok : ladder 162428414 100440574 lad24 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad25 : List (ℕ × ℕ) := [(166374913,8),(170413057,40),(174558721,80),(178813441,32),(183136001,4),(187579393,160),(192150017,4),(196816897,80),(201611521,176),(206516993,4),(211530497,4),(216615169,416),(221890561,80),(227297281,800),(232804097,4),(238471169,4),(244276481,24),(250232321,4),(256327681,928),(262571521,160)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad25_ok : ladder 262571518 162428414 lad25 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad26 : List (ℕ × ℕ) := [(268952833,8),(275466241,352),(282181121,4),(289057793,4),(296087041,176),(303293953,8),(310689793,48),(318259457,4),(326016001,736),(333944833,48),(342081281,4),(350415361,32),(358961921,24),(367711489,40),(376678657,40),(385862401,32),(395272193,4),(404904961,40),(414763009,40),(424864001,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad26_ok : ladder 424863998 262571518 lad26 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad27 : List (ℕ × ℕ) := [(435174401,24),(445753601,4),(456614401,40),(467736833,4),(479142401,4),(490818049,80),(502775809,32),(515014657,48),(527517953,4),(540282881,4),(553400321,4),(566886401,4),(580709377,40),(594746881,704),(609186817,8),(624033793,144),(639232001,24),(654801409,40),(670765057,80),(687083521,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad27_ok : ladder 687083518 424863998 lad27 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad28 : List (ℕ × ℕ) := [(703819777,8),(720976897,8),(738531841,40),(756497921,112),(774879233,4),(793761281,4),(813109249,80),(832905217,208),(853165057,8),(873953281,288),(895265281,32),(917070337,8),(939432961,736),(962334721,80),(985674241,40),(1009669121,24),(1034288641,928),(1059514369,32),(1085281793,4),(1111731713,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad28_ok : ladder 1111731710 687083518 lad28 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad29 : List (ℕ × ℕ) := [(1138843649,4),(1166550529,1088),(1194912769,80),(1224048641,112),(1253844481,160),(1284403201,416),(1315699201,144),(1347780097,40),(1380648961,40),(1414315009,1856),(1448742401,4),(1484059649,4),(1520243201,4),(1557319681,144),(1595200513,8),(1634096641,32),(1673943041,24),(1714752001,416),(1756531201,176),(1799369729,24)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad29_ok : ladder 1799369726 1111731710 lad29 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad30 : List (ℕ × ℕ) := [(1843201537,8),(1888146433,8),(1934082049,32),(1981224961,160),(2029513729,40),(2078967809,4),(2129551873,8),(2181477377,4),(2234514433,8),(2288959489,144),(2344748033,4),(2401529857,8),(2460057601,192),(2520005633,4),(2581467137,4),(2644316161,144),(2708769793,8),(2774827009,40),(2842490881,80),(2911660033,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad30_ok : ladder 2911660030 1799369726 lad30 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad31 : List (ℕ × ℕ) := [(2982666241,160),(3055360001,24),(3129704449,32),(3206009857,48),(3284176897,48),(3364144129,40),(3446184961,64),(3530232833,4),(3616315393,8),(3704036353,8),(3794058241,80),(3886544897,4),(3981112321,160),(4078133249,4),(4177536001,144),(4279397377,40),(4383498241,144),(4490284033,8),(4599733249,144),(4711776257,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad31_ok : ladder 4711776254 2911660030 lad31 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad32 : List (ℕ × ℕ) := [(4826680321,832),(4944384001,144),(5064975361,40),(5188489217,4),(5314814977,40),(5444405249,4),(5576997889,144),(5712974849,4),(5852127233,4),(5994765313,8),(6140802049,80),(6290513921,4),(6443800577,4),(6600832001,4),(6761779201,32),(6926684161,40),(7095285761,4),(7268282369,4),(7445521409,4),(7627097089,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad32_ok : ladder 7627097086 4711776254 lad32 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad33 : List (ℕ × ℕ) := [(7813079041,288),(8003387393,4),(8198412289,160),(8398329857,4),(8602085377,8),(8811872257,144),(9026762753,4),(9246720001,80),(9471916033,40),(9702359041,144),(9938903041,144),(10180657153,8),(10428844033,40),(10682880001,176),(10943201281,192),(11209728001,288),(11483013121,40),(11762925569,4),(12049723393,144),(12343539713,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad33_ok : ladder 12343539710 7627097086 lad33 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad34 : List (ℕ × ℕ) := [(12644509697,8),(12952780801,928),(13268631553,144),(13592156161,928),(13922375681,4),(14261846017,8),(14609244161,4),(14965364737,8),(15330316289,4),(15703756801,80),(16086630401,4),(16478945281,80),(16880762881,40),(17292132353,4),(17713545217,8),(18145146881,4),(18587553793,8),(19040778241,2176),(19504834561,576),(19980367873,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad34_ok : ladder 19980367870 12343539710 lad34 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad35 : List (ℕ × ℕ) := [(20466948097,48),(20966086657,8),(21477234689,4),(22000859137,8),(22537144321,800),(23086766081,208),(23649804289,144),(24225730561,80),(24816304129,144),(25421412353,4),(26041331713,8),(26676387841,40),(27326914561,144),(27993090049,144),(28675577857,8),(29374844929,40),(30090977281,1088),(30824568833,4),(31576301569,80),(32346058753,48)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad35_ok : ladder 32346058750 19980367870 lad35 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad36 : List (ℕ × ℕ) := [(33134702593,40),(33942577153,8),(34770124801,40),(35616452609,4),(36485038081,352),(37374509057,4),(38285283329,4),(39218913281,4),(40174632961,144),(41153781761,4),(42157301761,9856),(43185111041,4),(44238348289,608),(45316403201,24),(46421618689,80),(47552974849,416),(48712695809,4),(49900748801,4),(51116912641,144),(52363264001,24)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad36_ok : ladder 52363263998 32346058750 lad36 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad37 : List (ℕ × ℕ) := [(53639884801,40),(54947930113,8),(56287875073,8),(57660518401,40),(59065847809,608),(60506214401,4),(61981741057,8),(63493373953,48),(65041715201,4),(66625945601,4),(68250316801,352),(69913559041,80),(71617638401,4),(73364021249,24),(75152736257,4),(76985159681,24),(78862737409,576),(80786067457,8),(82754764801,416),(84772323329,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad37_ok : ladder 84772323326 52363263998 lad37 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad38 : List (ℕ × ℕ) := [(86838501377,4),(88956375041,4),(91124432897,4),(93345546241,40),(95621713921,40),(97953730561,416),(100342767617,8),(102788780033,4),(105295810561,80),(107862343681,576),(110493073409,4),(113187225601,352),(115947245569,416),(118774149121,40),(121669672961,24),(124637061121,40),(127676817409,144),(130790080513,8),(133979688961,40),(137245409281,160)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad38_ok : ladder 137245409278 84772323326 lad38 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad39 : List (ℕ × ℕ) := [(140590964737,40),(144019685377,32),(147531153409,40),(151127654401,176),(154812383233,8),(158587985921,4),(162455887873,40),(166417924097,4),(170474496001,40),(174629855233,208),(178888949761,32),(183251828737,8),(187719958529,4),(192296550401,4),(196986544129,416),(201790218241,176),(206709497857,8),(211750739969,4),(216915238913,4),(222195916801,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad39_ok : ladder 222195916798 137245409278 lad39 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad40 : List (ℕ × ℕ) := [(227612712961,80),(233164234753,8),(238850547713,4),(244675256321,4),(250640465921,4),(256751616001,192),(263011827713,4),(269424967681,32),(275996262401,4),(282725048321,4),(289620582401,4),(296678514689,4),(303910936577,4),(311320748033,4),(318913036289,4),(326686228481,4),(334649835521,4),(342809346049,1088),(351169929217,48),(359733436417,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad40_ok : ladder 359733436414 222195916798 lad40 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad41 : List (ℕ × ℕ) := [(368507338753,48),(377492930561,4),(386698444801,608),(396129779713,48),(405791244289,160),(415686246401,4),(425824616449,144),(436209614849,4),(446846533633,8),(457745154049,160),(468909211649,4),(480344924161,144),(492057182209,40),(504057495553,40),(516351385601,4),(528944824321,416),(541845504001,80),(555056578561,32),(568590254081,4),(582449774593,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad41_ok : ladder 582449774590 359733436414 lad41 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad42 : List (ℕ × ℕ) := [(596652982273,8),(611201056769,4),(626106826753,48),(641368473601,32),(657008558081,4),(673029046273,48),(689443995649,80),(706255699969,80),(723481362433,208),(741118443521,4),(759194075137,160),(777705357313,8),(796673703937,8),(816104472577,208),(835999301633,4),(856382242817,4),(877268041729,80),(898663956481,32),(920580063233,4),(943032631297,224)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad42_ok : ladder 943032631294 582449774590 lad42 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad43 : List (ℕ × ℕ) := [(966031245313,8),(989591879681,4),(1013721071617,48),(1038445772801,4),(1063768473601,144),(1089711587329,352),(1116287549441,4),(1143511842817,8),(1171392380929,416),(1199950397441,4),(1229213270017,40),(1259194023937,40),(1289905274881,144),(1321363341313,208),(1353586311169,928),(1386597580801,40),(1420414205953,48),(1455050096641,32),(1490538692609,80),(1526889349121,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad43_ok : ladder 1526889349118 943032631294 lad43 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad44 : List (ℕ × ℕ) := [(1564110176257,8),(1602244116481,80),(1641311109121,80),(1681342382081,24),(1722342326273,4),(1764347904001,32),(1807375564801,32),(1851454832641,80),(1896611217409,160),(1942867034113,8),(1990242336769,608),(2038784278529,4),(2088503787521,24),(2139440201729,4),(2191614902273,4),(2245047746561,4),(2299789312001,4),(2355878756353,8),(2413330563073,48),(2472189198337,176)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad44_ok : ladder 2472189198334 1526889349118 lad44 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad45 : List (ℕ × ℕ) := [(2532449845249,32),(2594215034881,144),(2657486340097,80),(2722301607937,8),(2788691607553,8),(2856698511361,80),(2926373339137,8),(2997702328321,80),(3070812651521,24),(3145704603649,40),(3222419865601,40),(3301002412033,48),(3381498216449,4),(3463972913153,4),(3548422766593,40),(3634951618561,80),(3723605966849,4),(3814369656833,4),(3907363274753,4),(4002661040129,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad45_ok : ladder 4002661040126 2472189198334 lad45 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad46 : List (ℕ × ℕ) := [(4100270325761,4),(4200201289729,192),(4302645166081,40),(4407579344897,4),(4515078144001,40),(4625197301761,704),(4737936752641,1728),(4853495234561,24),(4971865079809,40),(5093117132801,24),(5217312964609,144),(5344527384577,8),(5474862661633,48),(5608393670657,24),(5745180672001,32),(5885306109953,4),(6028845907969,40),(6175889620993,8),(6326516613121,320),(6480794091521,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad46_ok : ladder 6480794091518 4002661040126 lad46 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad47 : List (ℕ × ℕ) := [(6638854144001,112),(6800759193601,80),(6966627532801,80),(7136494092289,32),(7310545256449,80),(7488823787521,288),(7671462690817,8),(7858567249921,40),(8050228101121,64),(8246569402369,32),(8447653969921,736),(8653693157377,8),(8864752992257,8),(9080966348801,24),(9302450896897,48),(9529302122497,8),(9761719910401,80),(9999775236097,8),(10243637248001,40),(10493452288001,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad47_ok : ladder 10493452287998 6480794091518 lad47 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad48 : List (ℕ × ℕ) := [(10749264003073,48),(11011439984641,40),(11279975841793,8),(11555055861761,24),(11836769697793,48),(12125470720001,4),(12421137039361,80),(12724048691201,4),(13034259939329,4),(13352132935681,608),(13677782630401,800),(14011355824129,40),(14353091985409,144),(14703142502401,40),(15061745664001,1344),(15429102796801,144),(15805419356161,80),(16190864490497,4),(16585762406401,160),(16990192599041,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad48_ok : ladder 16990192599038 10493452287998 lad48 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad49 : List (ℕ × ℕ) := [(17404482551809,40),(17828946903041,4),(18263791042561,160),(18709153382401,176),(19165465804801,928),(19632881664001,144),(20111731720193,4),(20602258259969,24),(21104693149697,4),(21619415580673,208),(22146666725377,40),(22686788812801,1856),(23240097660929,4),(23806889164801,32),(24387507978241,32),(24982266839041,416),(25591498801153,8),(26215612416001,416),(26854948077569,4),(27509941862401,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad49_ok : ladder 27509941862398 16990192599038 lad49 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad50 : List (ℕ × ℕ) := [(28180905984001,928),(28868207443969,40),(29572288413697,48),(30293538635777,4),(31032386519041,80),(31789238255617,40),(32564569440257,4),(33358796292097,160),(34172355280897,8),(35005788979201,80),(35859548471297,4),(36734052990977,8),(37629935616001,800),(38547515375617,176),(39487660883969,4),(40450679635969,144),(41437200384001,144),(42447763931137,8),(43482674626561,192),(44542998085633,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad50_ok : ladder 44542998085630 27509941862398 lad50 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad51 : List (ℕ × ℕ) := [(45629256499201,144),(46742116630529,4),(47882106961921,608),(49049845891073,8),(50246021283841,144),(51471482880001,144),(52726800580609,928),(54012647833601,4),(55330010038273,8),(56679454605313,8),(58061771243521,40),(59477671280641,40),(60928245104641,176),(62414260666369,40),(63936552632321,24),(65495483023361,24),(67092907687937,4),(68729255755777,8),(70405446172673,4),(72122648887297,48)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad51_ok : ladder 72122648887294 44542998085630 lad51 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad52 : List (ℕ × ℕ) := [(73881608519681,4),(75683581001729,4),(77529472565249,4),(79420255764481,144),(81357326254081,176),(83341645578241,80),(85374271488001,144),(87456540000257,4),(89589595373569,160),(91774585405441,416),(94012658679809,4),(96305623859201,4),(98654449041409,80),(101060571955201,40),(103525296242689,40),(106050143911937,4),(108636722429953,8),(111286158360577,80),(114000304930817,4),(116780544294913,48)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad52_ok : ladder 116780544294910 72122648887294 lad52 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad53 : List (ℕ × ℕ) := [(119628762316801,40),(122546277580801,352),(125535197331457,8),(128596867809281,4),(131733357199361,144),(134946050277377,4),(138237362307073,80),(141608817000449,4),(145061966774273,4),(148599829168129,40),(152224102612993,8),(155936823705601,800),(159740071772161,176),(163636067696641,608),(167626501783553,8),(171714823323649,32),(175902920540161,160),(180193119436801,928),(184588073435137,48),(189090219687937,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad53_ok : ladder 189090219687934 116780544294910 lad53 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad54 : List (ℕ × ℕ) := [(193702169149441,1472),(198425864306689,40),(203264892076033,8),(208221938122753,8),(213300497612801,24),(218501893324801,416),(223830818684929,32),(229290013360129,352),(234882291990529,80),(240610698330113,4),(246479178170369,4),(252489804808193,8),(258647968972801,416),(264956226306049,40),(271418528366593,8),(278038101884929,192),(284819498729473,48),(291765485568001,160),(298881550909441,40),(306171221114881,40)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad54_ok : ladder 306171221114878 189090219687934 lad54 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad55 : List (ℕ × ℕ) := [(313638628884481,80),(321287475167233,8),(329122801778689,928),(337150165123073,4),(345373089464321,4),(353796428660737,40),(362425387319297,4),(371264208240641,24),(380319340429313,4),(389595136000001,24),(399097218465793,8),(408831234932737,8),(418802682298369,40),(429017314099201,928),(439481079955457,4),(450199768006657,48),(461179935784961,4),(472428001099777,48),(483950464598017,8),(495753929162753,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad55_ok : ladder 495753929162750 306171221114878 lad55 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad56 : List (ℕ × ℕ) := [(507845202149377,320),(520230719193089,4),(532918997352449,4),(545916807806977,8),(559231744081921,32),(572871448461313,208),(586842585956353,8),(601154250080257,40),(615816189444097,8),(630835193577473,40),(646220887883777,4),(661982162190337,8),(678127151874049,176),(694666408230913,8),(711609181274113,40),(728965120000001,4),(746744027545601,24),(764956358213633,4),(783613782654977,4),(802726040567809,80)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad56_ok : ladder 802726040567806 495753929162750 lad56 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad57 : List (ℕ × ℕ) := [(822304532070401,4),(842360132468737,8),(862905251659777,8),(883950838874113,40),(905509451857921,32),(927594848452609,80),(950219029086209,4),(973394057625601,80),(997134350417921,4),(1021454700249089,4),(1046367782830081,40),(1071886486732801,40),(1098029778075649,40),(1124810487758849,4),(1152244666859521,704),(1180347499806721,896),(1209134465155073,4),(1238625238908929,4),(1268835423354881,4),(1299782327861249,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad57_ok : ladder 1299782327861246 802726040567806 lad57 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad58 : List (ℕ × ℕ) := [(1331483343585281,4),(1363957413052417,8),(1397223994687489,288),(1431302386483201,32),(1466212063641601,288),(1501972138033153,8),(1538605449216001,40),(1576132355817473,4),(1614574387200001,40),(1653954104524801,160),(1694293834596353,4),(1735617997701121,80),(1777949461184513,8),(1821313998520321,80),(1865736231321601,144),(1911240827338753,208),(1957855934545921,144),(2005607557103617,8),(2054523471790081,176),(2104633065472001,24)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad58_ok : ladder 2104633065471998 1299782327861246 lad58 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad59 : List (ℕ × ℕ) := [(2155963796684801,24),(2208547502817281,4),(2262413365739521,416),(2317592166400001,24),(2374118148145153,144),(2432021723873281,144),(2491338483302401,176),(2552102702284801,80),(2614347458150401,80),(2678112022167553,8),(2743431006781441,832),(2810340853153793,8),(2878881851768833,8),(2949096256045057,8),(3021021443522561,4),(3094703989850113,8),(3170184154054657,40),(3247504490496001,416),(3326707325992961,4),(3407844480122881,32)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad59_ok : ladder 3407844480122878 2104633065471998 lad59 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad60 : List (ℕ × ℕ) := [(3490958734786561,40),(3576101669437441,160),(3663320414420993,4),(3752668837183489,40),(3844195106160641,4),(3937955070607361,4),(4034002116673537,144),(4132391134167041,24),(4233179563032577,40),(4336419550003201,40),(4442184855060481,6272),(4550530245328897,8),(4661515310333953,8),(4775208634286081,24),(4891675491041281,80),(5010980995072001,24),(5133199485173761,704),(5258398309285889,4),(5386639166668801,176),(5518019820257281,928)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad60_ok : ladder 5518019820257278 3407844480122878 lad60 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad61 : List (ℕ × ℕ) := [(5652601425100801,144),(5790468737597441,4),(5931697325473793,4),(6076367703638017,48),(6224569266339841,80),(6376383156584449,80),(6531903520768001,4),(6691217882480641,176),(6854416599613441,288),(7021589299200001,144),(7192846276755457,8),(7368279966351361,144),(7547978954833921,80),(7732075293573121,80),(7920658390450177,48),(8113843800637441,176),(8311737167118337,48),(8514462281629697,4),(8722131211780097,4),(8934863935635457,8)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad61_ok : ladder 8934863935635454 5518019820257278 lad61 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def lad62 : List (ℕ × ℕ) := [(9152781342474241,176),(9375999697354753,8),(9604682389389313,8),(9838935408640001,24),(10078889168601089,4)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem lad62_ok : ladder 10078889168601086 8934863935635454 lad62 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem middle (m : ℕ) (low : 1328 ≤ m) (hi : m < 10^16) : ∃ p, Good m p := by
  by_cases bound2 : m < 2911660030
  ·
    by_cases bound4 : m < 1348030
    ·
      by_cases bound6 : m < 29878
      ·
        by_cases bound8 : m < 4648
        ·
          by_cases bound10 : m < 1930
          ·
            exact ladder_sound 1328 1930 m lad0 lad0_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 2968
            ·
              exact ladder_sound 1930 2968 m lad1 lad1_ok low (by omega) (by omega)
            ·
              exact ladder_sound 2968 4648 m lad2 lad2_ok low (by omega) (by omega)
        ·
          by_cases bound10 : m < 11678
          ·
            by_cases bound12 : m < 7328
            ·
              exact ladder_sound 4648 7328 m lad3 lad3_ok low (by omega) (by omega)
            ·
              exact ladder_sound 7328 11678 m lad4 lad4_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 18614
            ·
              exact ladder_sound 11678 18614 m lad5 lad5_ok low (by omega) (by omega)
            ·
              exact ladder_sound 18614 29878 m lad6 lad6_ok low (by omega) (by omega)
      ·
        by_cases bound8 : m < 200566
        ·
          by_cases bound10 : m < 77638
          ·
            by_cases bound12 : m < 48088
            ·
              exact ladder_sound 29878 48088 m lad7 lad7_ok low (by omega) (by omega)
            ·
              exact ladder_sound 48088 77638 m lad8 lad8_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 125098
            ·
              exact ladder_sound 77638 125098 m lad9 lad9_ok low (by omega) (by omega)
            ·
              exact ladder_sound 125098 200566 m lad10 lad10_ok low (by omega) (by omega)
        ·
          by_cases bound10 : m < 518230
          ·
            by_cases bound12 : m < 322054
            ·
              exact ladder_sound 200566 322054 m lad11 lad11_ok low (by omega) (by omega)
            ·
              exact ladder_sound 322054 518230 m lad12 lad12_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 835438
            ·
              exact ladder_sound 518230 835438 m lad13 lad13_ok low (by omega) (by omega)
            ·
              exact ladder_sound 835438 1348030 m lad14 lad14_ok low (by omega) (by omega)
    ·
      by_cases bound6 : m < 62112638
      ·
        by_cases bound8 : m < 9112190
        ·
          by_cases bound10 : m < 3500350
          ·
            by_cases bound12 : m < 2172670
            ·
              exact ladder_sound 1348030 2172670 m lad15 lad15_ok low (by omega) (by omega)
            ·
              exact ladder_sound 2172670 3500350 m lad16 lad16_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 5640958
            ·
              exact ladder_sound 3500350 5640958 m lad17 lad17_ok low (by omega) (by omega)
            ·
              exact ladder_sound 5640958 9112190 m lad18 lad18_ok low (by omega) (by omega)
        ·
          by_cases bound10 : m < 23779006
          ·
            by_cases bound12 : m < 14710078
            ·
              exact ladder_sound 9112190 14710078 m lad19 lad19_ok low (by omega) (by omega)
            ·
              exact ladder_sound 14710078 23779006 m lad20 lad20_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 38442238
            ·
              exact ladder_sound 23779006 38442238 m lad21 lad21_ok low (by omega) (by omega)
            ·
              exact ladder_sound 38442238 62112638 m lad22 lad22_ok low (by omega) (by omega)
      ·
        by_cases bound8 : m < 424863998
        ·
          by_cases bound10 : m < 162428414
          ·
            by_cases bound12 : m < 100440574
            ·
              exact ladder_sound 62112638 100440574 m lad23 lad23_ok low (by omega) (by omega)
            ·
              exact ladder_sound 100440574 162428414 m lad24 lad24_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 262571518
            ·
              exact ladder_sound 162428414 262571518 m lad25 lad25_ok low (by omega) (by omega)
            ·
              exact ladder_sound 262571518 424863998 m lad26 lad26_ok low (by omega) (by omega)
        ·
          by_cases bound10 : m < 1111731710
          ·
            by_cases bound12 : m < 687083518
            ·
              exact ladder_sound 424863998 687083518 m lad27 lad27_ok low (by omega) (by omega)
            ·
              exact ladder_sound 687083518 1111731710 m lad28 lad28_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 1799369726
            ·
              exact ladder_sound 1111731710 1799369726 m lad29 lad29_ok low (by omega) (by omega)
            ·
              exact ladder_sound 1799369726 2911660030 m lad30 lad30_ok low (by omega) (by omega)
  ·
    by_cases bound4 : m < 6480794091518
    ·
      by_cases bound6 : m < 137245409278
      ·
        by_cases bound8 : m < 19980367870
        ·
          by_cases bound10 : m < 7627097086
          ·
            by_cases bound12 : m < 4711776254
            ·
              exact ladder_sound 2911660030 4711776254 m lad31 lad31_ok low (by omega) (by omega)
            ·
              exact ladder_sound 4711776254 7627097086 m lad32 lad32_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 12343539710
            ·
              exact ladder_sound 7627097086 12343539710 m lad33 lad33_ok low (by omega) (by omega)
            ·
              exact ladder_sound 12343539710 19980367870 m lad34 lad34_ok low (by omega) (by omega)
        ·
          by_cases bound10 : m < 52363263998
          ·
            by_cases bound12 : m < 32346058750
            ·
              exact ladder_sound 19980367870 32346058750 m lad35 lad35_ok low (by omega) (by omega)
            ·
              exact ladder_sound 32346058750 52363263998 m lad36 lad36_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 84772323326
            ·
              exact ladder_sound 52363263998 84772323326 m lad37 lad37_ok low (by omega) (by omega)
            ·
              exact ladder_sound 84772323326 137245409278 m lad38 lad38_ok low (by omega) (by omega)
      ·
        by_cases bound8 : m < 943032631294
        ·
          by_cases bound10 : m < 359733436414
          ·
            by_cases bound12 : m < 222195916798
            ·
              exact ladder_sound 137245409278 222195916798 m lad39 lad39_ok low (by omega) (by omega)
            ·
              exact ladder_sound 222195916798 359733436414 m lad40 lad40_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 582449774590
            ·
              exact ladder_sound 359733436414 582449774590 m lad41 lad41_ok low (by omega) (by omega)
            ·
              exact ladder_sound 582449774590 943032631294 m lad42 lad42_ok low (by omega) (by omega)
        ·
          by_cases bound10 : m < 2472189198334
          ·
            by_cases bound12 : m < 1526889349118
            ·
              exact ladder_sound 943032631294 1526889349118 m lad43 lad43_ok low (by omega) (by omega)
            ·
              exact ladder_sound 1526889349118 2472189198334 m lad44 lad44_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 4002661040126
            ·
              exact ladder_sound 2472189198334 4002661040126 m lad45 lad45_ok low (by omega) (by omega)
            ·
              exact ladder_sound 4002661040126 6480794091518 m lad46 lad46_ok low (by omega) (by omega)
    ·
      by_cases bound6 : m < 306171221114878
      ·
        by_cases bound8 : m < 44542998085630
        ·
          by_cases bound10 : m < 16990192599038
          ·
            by_cases bound12 : m < 10493452287998
            ·
              exact ladder_sound 6480794091518 10493452287998 m lad47 lad47_ok low (by omega) (by omega)
            ·
              exact ladder_sound 10493452287998 16990192599038 m lad48 lad48_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 27509941862398
            ·
              exact ladder_sound 16990192599038 27509941862398 m lad49 lad49_ok low (by omega) (by omega)
            ·
              exact ladder_sound 27509941862398 44542998085630 m lad50 lad50_ok low (by omega) (by omega)
        ·
          by_cases bound10 : m < 116780544294910
          ·
            by_cases bound12 : m < 72122648887294
            ·
              exact ladder_sound 44542998085630 72122648887294 m lad51 lad51_ok low (by omega) (by omega)
            ·
              exact ladder_sound 72122648887294 116780544294910 m lad52 lad52_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 189090219687934
            ·
              exact ladder_sound 116780544294910 189090219687934 m lad53 lad53_ok low (by omega) (by omega)
            ·
              exact ladder_sound 189090219687934 306171221114878 m lad54 lad54_ok low (by omega) (by omega)
      ·
        by_cases bound8 : m < 2104633065471998
        ·
          by_cases bound10 : m < 802726040567806
          ·
            by_cases bound12 : m < 495753929162750
            ·
              exact ladder_sound 306171221114878 495753929162750 m lad55 lad55_ok low (by omega) (by omega)
            ·
              exact ladder_sound 495753929162750 802726040567806 m lad56 lad56_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 1299782327861246
            ·
              exact ladder_sound 802726040567806 1299782327861246 m lad57 lad57_ok low (by omega) (by omega)
            ·
              exact ladder_sound 1299782327861246 2104633065471998 m lad58 lad58_ok low (by omega) (by omega)
        ·
          by_cases bound10 : m < 5518019820257278
          ·
            by_cases bound12 : m < 3407844480122878
            ·
              exact ladder_sound 2104633065471998 3407844480122878 m lad59 lad59_ok low (by omega) (by omega)
            ·
              exact ladder_sound 3407844480122878 5518019820257278 m lad60 lad60_ok low (by omega) (by omega)
          ·
            by_cases bound12 : m < 8934863935635454
            ·
              exact ladder_sound 5518019820257278 8934863935635454 m lad61 lad61_ok low (by omega) (by omega)
            ·
              exact ladder_sound 8934863935635454 10078889168601086 m lad62 lad62_ok low (by omega) (by omega)
end StiffPrimeWitness
end

theorem OMA.solution : OMA.R_arxiv_2504_17184_R1.H3 := by
  intro m hm
  change ∃ p, StiffPrimeWitness.Good m p
  by_cases small : m < 1328
  · exact StiffPrimeWitness.small_orders m hm small
  by_cases medium : m < 10^16
  · exact StiffPrimeWitness.middle m (by omega) medium
  exact StiffPrimeWitness.large_order m (by omega)
