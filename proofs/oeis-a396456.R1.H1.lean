import OMAReductions.R_oeis_a396456_R1
import Mathlib

/-! We use a local form of the primitive prime divisor argument for the cyclotomic
value `Φ_m(2)`. The calculation follows the classification of nonprimitive
cyclotomic divisors in Birkhoff and Vandiver (1904) and Roitman (1997), with the
order argument as in Tau Ceti's Bang–Zsigmondy formalization. The lower estimate
uses Möbius inversion on `Φ_m(2)/2^φ(m)` rather than the general exceptional-case
bounds. The primorial estimate reuses our checked A357741 Chebyshev bounds. -/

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

namespace A396456Mersenne
open Finset Polynomial ArithmeticFunction
open scoped BigOperators Moebius

private noncomputable def geometricFactor (n : ℕ) : ℝ := 1 - ((2:ℝ)^n)⁻¹

private theorem factor_pos {n : ℕ} (h : 0<n) : 0 < geometricFactor n := by
  have h2 : (1:ℝ)<2^n := one_lt_pow₀ (by norm_num) h.ne'
  unfold geometricFactor
  rw [sub_pos,inv_lt_one₀ (by positivity)]
  exact h2

private theorem factor_le_one (n : ℕ) : geometricFactor n ≤ 1 := by
  unfold geometricFactor
  have : 0≤((2:ℝ)^n)⁻¹ := by positivity
  linarith

-- The elementary partition-free bound on the product of all preceding factors.
private theorem prod_factors (n : ℕ) (hn : 0<n) :
    (1/4:ℝ)+((2:ℝ)^(n+1))⁻¹ ≤ ∏ k ∈ range n, geometricFactor (k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn'
    · norm_num [geometricFactor]
    rw [prod_range_succ]
    let t := ((2:ℝ)^(n+1))⁻¹
    have ht : 0≤t := by positivity
    have ht' : t≤1/4 := by
      have hp : (4:ℝ)≤2^(n+1) := by
        rw [←show (2:ℝ)^2=4 by norm_num]
        exact pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (show 2≤n+1 by omega)
      simpa only [one_div] using (inv_le_inv₀ (by positivity) (show (0:ℝ)<4 by norm_num)).2 hp
    have nnext : ((2:ℝ)^(n+1+1))⁻¹ = t/2 := by
      rw [pow_succ,mul_inv,div_eq_mul_inv]
    rw [nnext]
    have hp := mul_le_mul_of_nonneg_right (ih hn') (factor_pos (Nat.succ_pos n)).le
    change (1/4+t)*(1-t) ≤ (∏ k ∈ range n, geometricFactor (k+1)) * (1-t) at hp
    change (1/4:ℝ)+t/2 ≤ (∏ k ∈ range n, geometricFactor (k+1)) * (1-t)
    have hpp := mul_nonneg ht (sub_nonneg.mpr ht')
    nlinarith only [hp,hpp]

private noncomputable def cyclotomicNormalized (n : ℕ) : ℝ :=
  eval 2 (cyclotomic n ℝ) / 2^n.totient

private theorem normalized_prod (n : ℕ) (hn : 0<n) :
    (∏ d ∈ n.divisors, cyclotomicNormalized d) = geometricFactor n := by
  unfold cyclotomicNormalized geometricFactor
  rw [Finset.prod_div_distrib,←eval_prod,prod_cyclotomic_eq_X_pow_sub_one hn,eval_sub,eval_pow,eval_X,
    eval_one,Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  field_simp

private theorem normalized_lower (n : ℕ) (hn : 0<n) :
    (1/4:ℝ) ≤ cyclotomicNormalized n := by
  have eq := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f:=cyclotomicNormalized) (g:=geometricFactor)
    (fun m _ => div_ne_zero (cyclotomic_pos' m (by norm_num : (1:ℝ)<2)).ne' (by positivity))
    (fun _ hm => (factor_pos hm).ne')).1 normalized_prod n hn
  rw [← eq]
  have t : ∏ i ∈ n.divisorsAntidiagonal, geometricFactor i.2 ≤
      ∏ i ∈ n.divisorsAntidiagonal, geometricFactor i.2 ^ μ i.1 := by
    apply Finset.prod_le_prod
    · intro i hi
      exact (factor_pos (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hi))).le
    · intro i hi
      have h := factor_pos (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hi))
      have hm : μ i.1 ≤ 1 := (le_abs_self _).trans abs_moebius_le_one
      simpa using (zpow_le_zpow_right_of_le_one₀ h (factor_le_one i.2) hm)
  apply le_trans _ t
  rw [Nat.prod_divisorsAntidiagonal' (fun _ d => geometricFactor d)]
  have inc : n.divisors ⊆ (range n).image Nat.succ := by
    intro d hd
    have d0 := Nat.pos_of_mem_divisors hd
    have hd' := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
    exact Finset.mem_image.mpr ⟨d-1,Finset.mem_range.mpr (by omega),by omega⟩
  apply le_trans _ (Finset.prod_le_prod_of_subset_of_le_one inc
    (by intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi; exact (factor_pos (Nat.succ_pos j)).le)
    (by intro i _ _; exact factor_le_one i))
  rw [Finset.prod_image (fun _ _ _ _ eq => Nat.succ.inj eq)]
  have pos : 0 ≤ ((2:ℝ)^(n+1))⁻¹ := by positivity
  exact le_trans (by linarith only [pos] : (1/4:ℝ) ≤ 1/4+((2:ℝ)^(n+1))⁻¹) (prod_factors n hn)

private theorem cyclotomic_large (n p : ℕ) (hn : 0<n) (hp : p.Prime) (hpn : p∣n) (h11 : 11∣n) :
    (p:ℤ) < eval 2 (cyclotomic n ℤ) := by
  have hφ (q : ℕ) (hq : q.Prime) (hqn : q∣n) : q-1 ≤ n.totient := by
    have hd := Nat.totient_dvd_of_dvd hqn
    rw [Nat.totient_prime hq] at hd
    exact Nat.le_of_dvd (Nat.totient_pos.mpr hn) hd
  have hφp := hφ p hp hpn
  have hφ11 : 10 ≤ n.totient := hφ 11 (by decide) h11
  have hpow (m : ℕ) (hm : 7 ≤ m) : (4*m:ℕ)<2^(m-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 7+(j+1)-1=(7+j-1)+1 by omega,pow_succ]
      omega
  have huge : 4*p<2^n.totient := by
    by_cases h : 7≤p
    · exact (hpow p h).trans_le (Nat.pow_le_pow_right (by decide) hφp)
    · have hsmall : 4*p<2^10 := by norm_num; omega
      exact hsmall.trans_le (Nat.pow_le_pow_right (by decide) hφ11)
  have huge' : (4*p:ℝ)<2^n.totient := by exact_mod_cast huge
  have lo : (1/4:ℝ)*2^n.totient ≤ eval 2 (cyclotomic n ℝ) :=
    (le_div_iff₀ (by positivity)).mp (normalized_lower n hn)
  have e := eval_intCast_map (Int.castRingHom ℝ) (cyclotomic n ℤ) 2
  rw [map_cyclotomic] at e
  simp only [Int.coe_castRingHom,Int.cast_ofNat] at e
  have ans : (p:ℝ) < eval 2 (cyclotomic n ℝ) := by linarith
  exact_mod_cast (show (p:ℝ)<((eval (2:ℤ) (cyclotomic n ℤ):ℤ):ℝ) by rwa [← e])

end A396456Mersenne

namespace A396456Mersenne
open Finset Polynomial
open scoped BigOperators

private noncomputable def phi2 (n : ℕ) : ℤ := eval 2 (cyclotomic n ℤ)

private theorem phi2_pos (n : ℕ) : 0<phi2 n := cyclotomic_pos' n (by decide : (1:ℤ)<2)

private theorem phi2_prod (n : ℕ) (hn : 0<n) :
    ∏ k ∈ n.divisors, phi2 k = (2:ℤ)^n-1 := by
  simp only [phi2,←eval_prod,prod_cyclotomic_eq_X_pow_sub_one hn,eval_sub,eval_pow,eval_X,eval_one]

private theorem phi2_divides (n : ℕ) (hn : 0<n) : phi2 n ∣ (2:ℤ)^n-1 := by
  rw [←phi2_prod n hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self _ hn.ne')

private theorem phi2_order {n p : ℕ} (hn : 0<n) (hp : p.Prime) :
    (p:ℤ) ∣ phi2 n ↔ orderOf (2 : ZMod p) = ordCompl[p] n := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero ((ordCompl[p] n:ℕ) : ZMod p) :=
    ⟨fun h => Nat.not_dvd_ordCompl hp hn.ne' ((ZMod.natCast_eq_zero_iff _ p).mp h)⟩
  have em := eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic n ℤ) 2
  rw [map_cyclotomic] at em
  simp only [Int.coe_castRingHom,Int.cast_ofNat] at em
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd, phi2, ←em, ←IsRoot.def]
  have h := isRoot_cyclotomic_prime_pow_mul_iff_of_charP
    (p:=p) (m:=ordCompl[p] n) (k:=n.factorization p) (R:=ZMod p) (μ:=(2:ZMod p))
  rw [Nat.ordProj_mul_ordCompl_eq_self] at h
  exact h.trans IsPrimitiveRoot.iff_orderOf

private theorem order_dvd_sub_one {n p : ℕ} (hn : 0<n) (hp : p.Prime) (hd : (p:ℤ)∣phi2 n) :
    ordCompl[p] n ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have ho := (phi2_order hn hp).1 hd
  rw [←ho]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0
  rw [h0,orderOf_zero] at ho
  exact (Nat.ordCompl_pos p hn.ne').ne' ho.symm

private theorem phi2_max_index_prime {n p q : ℕ} (hn : 0<n) (hp : p.Prime) (hq : q.Prime)
    (hd : (p:ℤ)∣phi2 n) (hqn : q∣n) : q≤p := by
  rcases eq_or_ne q p with rfl | he
  · rfl
  have hnq : ¬p∣q := fun hd => he ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd).symm
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
    ((Nat.dvd_ordCompl_of_dvd_not_dvd hqn hnq).trans (order_dvd_sub_one hn hp hd))
  omega

private theorem phi2_dvd_geom {p k : ℕ} (hp : p.Prime) (hk : 0<k) :
    phi2 (p*k) ∣ ∑ i ∈ range p, ((2:ℤ)^k)^i := by
  let n := p*k
  have hn : 0<n := Nat.mul_pos hp.pos hk
  have kd : k∣n := dvd_mul_left _ _
  let U := n.divisors \ k.divisors
  have hmem : n∈U := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors_self n hn.ne',fun hi => ?_⟩
    have he := Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hi)
    have hp2 := Nat.mul_le_mul_right k hp.two_le
    dsimp [n] at he
    omega
  have mulprod := Finset.prod_sdiff (f:=phi2) (Nat.divisors_subset_of_dvd hn.ne' kd)
  change (∏ i ∈ U, phi2 i) * (∏ i ∈ k.divisors, phi2 i) = ∏ i ∈ n.divisors, phi2 i at mulprod
  rw [phi2_prod k hk, phi2_prod n hn] at mulprod
  have hgeom : (∑ i ∈ range p, ((2:ℤ)^k)^i)*((2:ℤ)^k-1) = (2:ℤ)^n-1 := by
    rw [geom_sum_mul,show n=k*p by simp [n,mul_comm],pow_mul]
  have he : (∏ i ∈ U, phi2 i) = ∑ i ∈ range p, ((2:ℤ)^k)^i := by
    have hne : (2:ℤ)^k-1≠0 := sub_ne_zero.mpr (one_lt_pow₀ (by decide : (1:ℤ)<2) hk.ne').ne'
    exact mul_right_cancel₀ hne (mulprod.trans hgeom.symm)
  rw [←he]
  exact Finset.dvd_prod_of_mem _ hmem

private theorem phi2_not_sq {n p : ℕ} (hn : 0<n) (hp : p.Prime) (hpN : (p:ℤ)∣phi2 n)
    (hpn : p∣n) : ¬(p:ℤ)^2∣phi2 n := by
  letI : Fact p.Prime := ⟨hp⟩
  have ho := (phi2_order hn hp).1 hpN
  have h2 : p≠2 := by
    intro eq
    subst p
    rw [show (2:ZMod 2)=0 by exact ZMod.natCast_self 2,orderOf_zero] at ho
    exact (Nat.ordCompl_pos 2 hn.ne').ne' ho.symm
  obtain ⟨k,rfl⟩ := hpn
  have hk : 0<k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
  have hoc : ordCompl[p] (p*k) = ordCompl[p] k := by simpa using Nat.ordCompl_self_pow_mul k 1 hp
  have ordD : orderOf (2:ZMod p) ∣ k := ho ▸ hoc ▸ Nat.ordCompl_dvd k p
  have d2 : (p:ℤ)∣(2:ℤ)^k-1 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (orderOf_dvd_iff_pow_eq_one.mp ordD)
  have nd : ¬(p:ℤ)∣(2:ℤ)^k := by
    intro hd
    have dv : p∣(2:ℕ)^k := Int.natCast_dvd_natCast.mp (by exact_mod_cast hd)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dv))
  have em := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hp) (hp.odd_of_ne_two h2) d2 nd
  simp only [one_pow,mul_one] at em
  have eq : emultiplicity (p:ℤ) (∑ i ∈ range p, ((2:ℤ)^k)^i) = (1:ℕ) := by simpa using em
  exact fun h => (emultiplicity_eq_coe.mp eq).2 (h.trans (phi2_dvd_geom hp hk))

/-- The part of Bang–Zsigmondy needed here. We only need indices divisible by 11, so the
simple uniform lower estimate suffices and there are no exceptional indices to treat. -/
private theorem primitive_order {n : ℕ} (hn : 0<n) (h11 : 11∣n) :
    ∃ p : ℕ, p.Prime ∧ orderOf (2:ZMod p)=n := by
  by_contra no
  let N := (phi2 n).natAbs
  have hfloat : (N:ℤ) = phi2 n := Int.natAbs_of_nonneg (phi2_pos n).le
  have hN0 : 0<N := by exact_mod_cast (hfloat.symm ▸ phi2_pos n)
  have hN1 : N≠1 := by
    have h := cyclotomic_large n 11 hn (by decide) h11 h11
    change (11:ℤ)<phi2 n at h
    omega
  have want {p : ℕ} (hp : p.Prime) (hpN : p∣N) : (p:ℤ)∣phi2 n ∧ p∣n := by
    have d : (p:ℤ)∣phi2 n := hfloat ▸ Int.natCast_dvd_natCast.mpr hpN
    refine ⟨d, ?_⟩
    by_contra hpn
    have h := (phi2_order hn hp).1 d
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hp).2 (Or.inr hpn)] at h
    exact no ⟨p,hp,h⟩
  obtain ⟨p,hp,hpN⟩ := Nat.exists_prime_and_dvd hN1
  have hp' := want hp hpN
  have huniq (q : ℕ) (hq : q.Prime) (hqN : q∣N) : q=p := by
    have hq' := want hq hqN
    exact le_antisymm (phi2_max_index_prime hn hp hq hp'.1 hq'.2)
      (phi2_max_index_prime hn hq hp hq'.1 hp'.2)
  let k := N.primeFactorsList.length
  have hk : N=p^k := Nat.eq_prime_pow_of_unique_prime_dvd hN0.ne' (fun hq hqN => huniq _ hq hqN)
  have hk0 : k≠0 := by intro e; exact hN1 (by simp [hk,e])
  have hk2 : ¬2≤k := by
    intro le
    have h : p^2∣N := hk ▸ pow_dvd_pow p le
    exact phi2_not_sq hn hp hp'.1 hp'.2 (by rw [←hfloat,←Nat.cast_pow,Int.natCast_dvd_natCast];exact h)
  have e : k=1 := by omega
  rw [e,pow_one] at hk
  have ht := cyclotomic_large n p hn hp hp'.2 h11
  change (p:ℤ)<phi2 n at ht
  rw [←hfloat,hk] at ht
  exact (lt_irrefl _) ht

end A396456Mersenne

namespace A396456Mersenne
open Finset Nat

private def mer (m : ℕ) : ℕ := 2^m-1

private theorem mer_pos {m : ℕ} (hm : 0< m) : 0< mer m := by
  unfold mer
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1<(2:ℕ)) hm.ne')

private theorem mer_order (p m : ℕ) : p∣mer m ↔ orderOf (2:ZMod p)∣m := by
  rw [orderOf_dvd_iff_pow_eq_one,←Int.natCast_dvd_natCast,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [mer,Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ)≤2)),Int.natCast_pow,Int.cast_sub,
    Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat,Int.cast_one,Nat.cast_one,sub_eq_zero]

private theorem no_two {m : ℕ} (hm : 0< m) : ¬2∣mer m := by
  intro h
  have t := (orderOf_dvd_iff_pow_eq_one).mp ((mer_order 2 m).mp h)
  rw [show (2:ZMod 2)=0 by exact ZMod.natCast_self 2,zero_pow hm.ne'] at t
  exact zero_ne_one t

private theorem order_exact (p n : ℕ) (hn : 0< n) (power : (2:ZMod p)^n=1)
    (smaller : ∀ k< n, 0< k → (2:ZMod p)^k≠1) : orderOf (2:ZMod p)=n := by
  have hd := orderOf_dvd_iff_pow_eq_one.mpr power
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have hlo := Nat.le_of_dvd hn hd
  by_contra hne
  exact smaller _ (lt_of_le_of_ne hlo hne) hp (pow_orderOf_eq_one _)

private theorem o3 : orderOf (2:ZMod 3)=2 := order_exact 3 2 (by decide) (by decide) (by decide +kernel)
private theorem o5 : orderOf (2:ZMod 5)=4 := order_exact 5 4 (by decide) (by decide) (by decide +kernel)
private theorem o7 : orderOf (2:ZMod 7)=3 := order_exact 7 3 (by decide) (by decide) (by decide +kernel)
private theorem o11 : orderOf (2:ZMod 11)=10 := order_exact 11 10 (by decide) (by decide) (by decide +kernel)
private theorem o17 : orderOf (2:ZMod 17)=8 := order_exact 17 8 (by decide) (by decide) (by decide +kernel)
private theorem o19 : orderOf (2:ZMod 19)=18 := order_exact 19 18 (by decide) (by decide) (by decide +kernel)
private theorem o23 : orderOf (2:ZMod 23)=11 := order_exact 23 11 (by decide) (by decide) (by decide +kernel)
private theorem o29 : orderOf (2:ZMod 29)=28 := order_exact 29 28 (by decide) (by decide) (by decide +kernel)
private theorem o47 : orderOf (2:ZMod 47)=23 := order_exact 47 23 (by decide) (by decide) (by decide +kernel)
private theorem o53 : orderOf (2:ZMod 53)=52 := order_exact 53 52 (by decide) (by decide) (by decide +kernel)

private def Initial (m : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q∣mer m → p≤ q → p≠2 → p∣mer m

private theorem odd_has_large_prime {m : ℕ} (ho : Odd m) (hm : 1< m) :
    ∃ p, p.Prime ∧ p∣mer m ∧ 7≤ p := by
  have ne : mer m≠1 := by
    have hb := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show 2≤ m by omega)
    norm_num at hb
    unfold mer
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  have n2 : p≠2 := fun e => no_two (by omega : 0< m) (e ▸ hd)
  have n3 : p≠3 := by
    rintro rfl
    have h := (mer_order 3 m).mp hd
    rw [o3] at h
    exact ho.not_two_dvd_nat h
  have n5 : p≠5 := by
    rintro rfl
    have h := (mer_order 5 m).mp hd
    rw [o5] at h
    exact ho.not_two_dvd_nat ((by decide : 2∣4).trans h)
  refine ⟨p,hp,hd,?_⟩
  by_contra! hsmall
  have e := hp.two_le
  interval_cases p <;> first | contradiction | exact (by decide : ¬ (4:ℕ).Prime) hp | exact (by decide : ¬ (6:ℕ).Prime) hp

private theorem extend_mer {p m k : ℕ} (hd : p∣mer k) (hm : k∣m) : p∣mer m :=
  (mer_order p m).mpr (((mer_order p k).mp hd).trans hm)

private theorem force_large_index {m : ℕ} (hm : 0< m) (hi : Initial m)
    (h1 : m≠1) (h2 : m≠2) (h4 : m≠4) : 11∣m ∧ 6250000≤ m := by
  have e2 : 2∣m := by
    by_contra h
    have ho : Odd m := (Nat.not_even_iff_odd).mp (fun he => h (even_iff_two_dvd.mp he))
    obtain ⟨q,hq,hd,hq7⟩ := odd_has_large_prime ho (by omega)
    have ex := hi 3 q (by decide) hq hd (by omega) (by decide)
    exact h (o3 ▸ (mer_order 3 m).mp ex)
  have e4 : 4∣m := by
    by_contra h
    obtain ⟨t,ht⟩ := e2
    have ho : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro he
      obtain ⟨u,hu⟩ := even_iff_two_dvd.mp he
      exact h ⟨u,by rw [ht,hu];omega⟩
    obtain ⟨q,hq,hd,hq7⟩ := odd_has_large_prime ho (by omega)
    have ex := hi 5 q (by decide) hq (extend_mer hd (ht ▸ dvd_mul_left _ _)) (by omega) (by decide)
    exact h (o5 ▸ (mer_order 5 m).mp ex)
  have p7 : 7∣mer m := by
    by_cases e8 : 8∣m
    · have h17 := (mer_order 17 m).mpr (o17.symm ▸ e8)
      exact hi 7 17 (by decide) (by decide) h17 (by decide) (by decide)
    · obtain ⟨t,ht⟩ := e4
      have ho : Odd t := by
        apply Nat.not_even_iff_odd.mp
        intro he
        obtain ⟨u,hu⟩ := even_iff_two_dvd.mp he
        exact e8 ⟨u,by rw [ht,hu];omega⟩
      obtain ⟨q,hq,hd,hq7⟩ := odd_has_large_prime ho (by omega)
      exact hi 7 q (by decide) hq (extend_mer hd (ht ▸ dvd_mul_left _ _)) hq7 (by decide)
  have e3 : 3∣m := o7 ▸ (mer_order 7 m).mp p7
  have e12 : 12∣m := by
    have t := Nat.lcm_dvd e3 e4
    change 12∣m at t
    exact t
  have p13 := extend_mer (by decide : 13∣mer 12) e12
  have p11 := hi 11 13 (by decide) (by decide) p13 (by decide) (by decide)
  have e10 : 10∣m := o11 ▸ (mer_order 11 m).mp p11
  have e5 : 5∣m := (by decide : 5∣10).trans e10
  have p31 := extend_mer (by decide : 31∣mer 5) e5
  have p23 := hi 23 31 (by decide) (by decide) p31 (by decide) (by decide)
  have e11 : 11∣m := o23 ▸ (mer_order 23 m).mp p23
  have p89 := extend_mer (by decide : 89∣mer 11) e11
  have low (p : ℕ) (hp : p.Prime) (hle : p≤89) (h2 : p≠2) := hi p 89 hp (by decide) p89 hle h2
  have e8 : 8∣m := o17 ▸ (mer_order 17 m).mp (low 17 (by decide) (by decide) (by decide))
  have e18 : 18∣m := o19 ▸ (mer_order 19 m).mp (low 19 (by decide) (by decide) (by decide))
  have e28 : 28∣m := o29 ▸ (mer_order 29 m).mp (low 29 (by decide) (by decide) (by decide))
  have e23 : 23∣m := o47 ▸ (mer_order 47 m).mp (low 47 (by decide) (by decide) (by decide))
  have e52 : 52∣m := o53 ▸ (mer_order 53 m).mp (low 53 (by decide) (by decide) (by decide))
  have eBig := Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd e5 e11) e8) e18) e28) e23) e52
  change 8288280∣m at eBig
  exact ⟨e11,(by decide : 6250000≤8288280).trans (Nat.le_of_dvd hm eBig)⟩

end A396456Mersenne

namespace A396456Mersenne
open Finset Nat A357741Chebyshev

private theorem sqrtEnough {n : ℕ} (h : 6250000≤ n) : (2500:ℝ)≤ Real.sqrt n := by
  have hR : (6250000:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  have a := Real.sqrt_le_sqrt hR
  rw [show (6250000:ℝ)=2500^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2500)] at a
  exact a

private theorem thinLog {n : ℕ} (h : 6250000≤ n) :
    2*Real.log n*Real.sqrt n ≤ (8/50:ℝ)*n := by
  let r := Real.sqrt (Real.sqrt n)
  have hR : (50:ℝ) ≤ r := by
    have a := Real.sqrt_le_sqrt (sqrtEnough h)
    rw [show (2500:ℝ)=50^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤50)] at a
    exact a
  have hr0 : 0< r := by linarith
  have hr2 : r^2=Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r^4=(n:ℝ) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hr2,Real.sq_sqrt (by positivity)]
  have hlog := Real.log_le_sub_one_of_pos hr0
  have hlogn : Real.log n = 4*Real.log r := by rw [← hr4,Real.log_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_right (show 2*Real.log n≤8*r by linarith) (Real.sqrt_nonneg (n:ℝ))
  have hcube := mul_le_mul_of_nonneg_right hR (show 0≤ r^3 by positivity)
  calc
    _ ≤ 8*r*Real.sqrt n := hmul
    _ = 8*r^3 := by rw [← hr2]; ring
    _ ≤ (8/50:ℝ)*n := by rw [← hr4]; nlinarith only [hcube]

private theorem thetaEnough (n : ℕ) (h : 6250000≤ n) : (74/100:ℝ)*n ≤ Chebyshev.theta (n:ℝ) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤ n by omega)
  have h0 := S_ge_L1_7 n
  have hmul := mul_le_mul_of_nonneg_right (sqrtEnough h) (Real.sqrt_nonneg (n:ℝ))
  have hs := Real.sq_sqrt (show (0:ℝ)≤ n by positivity)
  have lg := thinLog h
  have err := Chebyshev.psi_sub_theta_le hn
  rw [psi_nat] at err
  nlinarith only [h0,err,hmul,hs,lg]

private theorem contradiction_large {m : ℕ} (h11 : 11∣m) (large : 6250000≤ m) (hi : Initial m) : False := by
  have hm : 0< m := by omega
  obtain ⟨q,hq,ord⟩ := primitive_order hm h11
  letI : Fact q.Prime := ⟨hq⟩
  have qNZ : (2:ZMod q)≠0 := by
    intro eq
    rw [eq,orderOf_zero] at ord
    omega
  have d := ZMod.orderOf_dvd_card_sub_one qNZ
  rw [ord] at d
  have mq := (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) d).trans (Nat.sub_le _ _)
  have qmer := (mer_order q m).2 (by rw [ord])
  let u := 2*mer m
  have hu : 0< u := Nat.mul_pos (by decide) (mer_pos hm)
  have subset : m.primesLE⊆u.primeFactors := by
    intro p hp
    obtain ⟨hpm,hpp⟩ := Nat.mem_primesLE.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨hpp,?_,hu.ne'⟩
    rcases eq_or_ne p 2 with rfl | ne
    · exact dvd_mul_right 2 _
    · exact dvd_mul_of_dvd_right (hi p q hpp hq qmer (hpm.trans mq) ne) _
  have dvd : primorial m∣u := by
    rw [primorial_eq_prod_primesLE]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ subset).trans (Nat.prod_primeFactors_dvd u)
  have bound : primorial m≤2^(m+1) := by
    apply (Nat.le_of_dvd hu dvd).trans
    rw [pow_succ]
    unfold u mer
    omega
  have hb : (primorial m:ℝ) ≤ 2^(m+1) := by exact_mod_cast bound
  have hlog := Real.log_le_log (by exact_mod_cast (primorial_pos m) : (0:ℝ)< primorial m) hb
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have ht := thetaEnough m large
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at ht
  have log2 : Real.log 2 ≤ (7/10:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num)
  have lp := mul_le_mul_of_nonneg_left log2 (show (0:ℝ)≤(m:ℝ)+1 by positivity)
  have mlarge : (6250000:ℝ) ≤ m := by exact_mod_cast large
  linarith only [ht,hlog,lp,mlarge]

end A396456Mersenne

open A396456Mersenne OMA.S_oeis_a396456

theorem OMA.solution : OMA.R_oeis_a396456_R1.H1 := by
  intro b m _ hc
  have hm : 0< m := by
    by_contra! h
    have hz : m=0 := by omega
    subst m
    have z := hc.1
    simp at z
  have hi : Initial m := by
    intro p q hp hq hd le np
    have hd' : q∣2^b*mer m := dvd_mul_of_dvd_right hd _
    have he := hc.2 p q hp hq hd' le
    exact (hp.dvd_mul.mp he).resolve_left (fun h =>
      np ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)))
  by_contra! notSmall
  obtain ⟨h11,large⟩ := force_large_index hm hi notSmall.1 notSmall.2.1 notSmall.2.2
  exact contradiction_large h11 large hi
