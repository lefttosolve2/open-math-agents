import OMAStatements.S_mo_116682
import Mathlib

/-!
# mo-116682: the midpoint series for `∫ (A J_ν(kr) + B Y_ν(kr))² dr`

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/116682

Proof outline.
* Part A (`main_of_ode`). Any `w` on `(0, ∞)` with `w'' = -w'/x - (1 - ν²/x²) w` satisfies the
  claim. The recursion of `taylorState` is exactly the coefficient recursion of the ODE in
  `z = r/c - 1`; its solutions grow at most polynomially (`growth'`), so the series has radius
  of convergence at least `1 > q`. The series solves the ODE termwise (`series_ode`), agrees
  with `w` by a Gronwall uniqueness argument (`gron2`), and its Cauchy square is integrated
  termwise through an antiderivative power series.
* Part B. `besselJ`: writing `J_μ(x) = (x/2)^μ E_μ((x/2)²)` with an entire power series gives
  `J_μ' = -J_{μ+1} + (μ/x) J_μ` and the three-term recurrence, hence Bessel's equation.
  `besselY`: the order-`μ` series is entire in complex `μ` (Weierstrass M-test with a uniform
  bound on `1/Γ`), and `cos(πμ) J_μ - J_{-μ}` vanishes at integers, so the punctured limit
  exists for every real order (`Fq_exists_lim`). For nearby orders the quotient solves Bessel's
  equation, so it equals the Part A power series around any `x₀`; that series is continuous in
  the order and in the initial data (`series_cont`), so the limit `Y_ν` is locally given by the
  same series (`Y_local`) and therefore solves Bessel's equation (`local_ode`).
The hypothesis `D ≠ 0` is not needed.
-/

namespace OMA.P116682
open OMA.S_mo_116682
open Filter Set
open scoped BigOperators Topology

/-- shifted coefficients: `sc n = u_{n-2}`, zero for `n < 2`. -/
noncomputable def sc (ν κ u₀ u₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => taylorCoeff ν κ u₀ u₁ n

lemma state_succ (ν κ u₀ u₁ : ℝ) (n : ℕ) :
    taylorState ν κ u₀ u₁ (n + 1) =
      (-(((n:ℝ) + 1) * (2 * n + 1) * (taylorState ν κ u₀ u₁ n).1 +
        ((n:ℝ) ^ 2 + κ ^ 2 - ν ^ 2) * (taylorState ν κ u₀ u₁ n).2.1 +
        2 * κ ^ 2 * (taylorState ν κ u₀ u₁ n).2.2.1 +
        κ ^ 2 * (taylorState ν κ u₀ u₁ n).2.2.2) / (((n:ℝ) + 2) * ((n:ℝ) + 1)),
       (taylorState ν κ u₀ u₁ n).1, (taylorState ν κ u₀ u₁ n).2.1,
       (taylorState ν κ u₀ u₁ n).2.2.1) := by
  rfl

lemma state_eq (ν κ u₀ u₁ : ℝ) (n : ℕ) :
    taylorState ν κ u₀ u₁ n =
      (sc ν κ u₀ u₁ (n + 3), sc ν κ u₀ u₁ (n + 2), sc ν κ u₀ u₁ (n + 1), sc ν κ u₀ u₁ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : sc ν κ u₀ u₁ (n + 1 + 3) = (taylorState ν κ u₀ u₁ (n + 1)).1 := rfl
    rw [h1, state_succ, ih]

lemma sc_rec (ν κ u₀ u₁ : ℝ) (n : ℕ) :
    ((n:ℝ) + 2) * ((n:ℝ) + 1) * sc ν κ u₀ u₁ (n + 4) =
      -(((n:ℝ) + 1) * (2 * n + 1) * sc ν κ u₀ u₁ (n + 3) +
        ((n:ℝ) ^ 2 + κ ^ 2 - ν ^ 2) * sc ν κ u₀ u₁ (n + 2) +
        2 * κ ^ 2 * sc ν κ u₀ u₁ (n + 1) + κ ^ 2 * sc ν κ u₀ u₁ n) := by
  have h := state_eq ν κ u₀ u₁ (n + 1)
  rw [state_succ, state_eq ν κ u₀ u₁ n] at h
  have h1 : sc ν κ u₀ u₁ (n + 4) = _ := (congrArg Prod.fst h).symm
  have hpos : ((n:ℝ) + 2) * ((n:ℝ) + 1) ≠ 0 := by positivity
  rw [h1]
  field_simp

/-- Polynomial growth of any solution of the recursion. -/
lemma growth' (a : ℕ → ℝ) (κ ν : ℝ)
    (hrec : ∀ n : ℕ, ((n:ℝ) + 2) * ((n:ℝ) + 1) * a (n + 4) =
      -(((n:ℝ) + 1) * (2 * n + 1) * a (n + 3) + ((n:ℝ) ^ 2 + κ ^ 2 - ν ^ 2) * a (n + 2) +
        2 * κ ^ 2 * a (n + 1) + κ ^ 2 * a n))
    (k : ℕ) (hkK : |κ ^ 2 - ν ^ 2| + 3 * κ ^ 2 ≤ k) (B0 : ℝ)
    (hB0 : |a 0| + |a 1| + |a 2| + (|a 3| + |a 2|) ≤ B0) :
    ∀ m : ℕ, |a m| ≤ B0 * ((m:ℝ) + 1) ^ k := by
  set K : ℝ := |κ ^ 2 - ν ^ 2| + 3 * κ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hB0' : 0 ≤ B0 := le_trans (by positivity) hB0
  have key : ∀ m : ℕ, |a m| ≤ B0 * ((m:ℝ) + 1) ^ k ∧ |a (m + 1)| ≤ B0 * ((m:ℝ) + 1) ^ k ∧
      |a (m + 2)| ≤ B0 * ((m:ℝ) + 1) ^ k ∧
      |((m:ℝ) + 1) * a (m + 3) + m * a (m + 2)| ≤ B0 * ((m:ℝ) + 1) ^ k := by
    intro m
    induction m with
    | zero =>
      have e0 := abs_nonneg (a 0)
      have e1 := abs_nonneg (a 1)
      have e2 := abs_nonneg (a 2)
      have e3 := abs_nonneg (a 3)
      simp only [Nat.cast_zero, zero_add, one_pow, mul_one, one_mul, zero_mul, add_zero]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    | succ m ih =>
      obtain ⟨h0, h1, h2, hP⟩ := ih
      have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
      set B : ℝ := B0 * ((m:ℝ) + 1) ^ k with hB
      have hB' : 0 ≤ B := by positivity
      have hstrong : B * (1 + K / ((m:ℝ) + 1)) ≤ B0 * ((m:ℝ) + 2) ^ k := by
        have t : 1 + K / ((m:ℝ) + 1) ≤ (1 + 1 / ((m:ℝ) + 1)) ^ k := by
          have h0' : (0:ℝ) ≤ 1 / ((m:ℝ) + 1) := by positivity
          calc 1 + K / ((m:ℝ) + 1) ≤ 1 + (k:ℝ) * (1 / ((m:ℝ) + 1)) := by
                rw [mul_one_div]
                have := div_le_div_of_nonneg_right hkK hm1.le
                linarith
            _ ≤ _ := one_add_mul_le_pow (by linarith) k
        have e : ((m:ℝ) + 2) ^ k = ((m:ℝ) + 1) ^ k * (1 + 1 / ((m:ℝ) + 1)) ^ k := by
          rw [← mul_pow]; congr 1; field_simp; ring
        rw [e, hB, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left t (by positivity)) hB0'
      have hBB : B ≤ B0 * ((m:ℝ) + 2) ^ k := by
        refine le_trans ?_ hstrong
        have : 0 ≤ K / ((m:ℝ) + 1) := by positivity
        exact le_mul_of_one_le_right hB' (by linarith)
      -- bound a (m+3)
      have h3 : |a (m + 3)| ≤ B := by
        have hP' := abs_le.mp hP
        have h2' := abs_le.mp h2
        have q1 : (m:ℝ) * a (m + 2) ≤ m * B := mul_le_mul_of_nonneg_left h2'.2 hm
        have q2 : (m:ℝ) * (-B) ≤ m * a (m + 2) := mul_le_mul_of_nonneg_left h2'.1 hm
        have hx : ((m:ℝ) + 1) * a (m + 3) ≤ ((m:ℝ) + 1) * B := by linarith [hP'.1, hP'.2]
        have hy : ((m:ℝ) + 1) * (-B) ≤ ((m:ℝ) + 1) * a (m + 3) := by linarith [hP'.1, hP'.2]
        rw [abs_le]
        exact ⟨le_of_mul_le_mul_left hy hm1, le_of_mul_le_mul_left hx hm1⟩
      -- bound P (m+1)
      have hr := hrec m
      have e1 : |(κ ^ 2 - ν ^ 2) * a (m + 2)| ≤ |κ ^ 2 - ν ^ 2| * B := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have e2 : |2 * κ ^ 2 * a (m + 1)| ≤ 2 * κ ^ 2 * B := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * κ ^ 2)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have e3 : |κ ^ 2 * a m| ≤ κ ^ 2 * B := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ κ ^ 2)]
        exact mul_le_mul_of_nonneg_left h0 (by positivity)
      have e4 : |(m:ℝ) * (((m:ℝ) + 1) * a (m + 3) + m * a (m + 2))| ≤ m * B := by
        rw [abs_mul, abs_of_nonneg hm]
        exact mul_le_mul_of_nonneg_left hP hm
      have hid : ((m:ℝ) + 1) * (((m:ℝ) + 2) * a (m + 4) + ((m:ℝ) + 1) * a (m + 3)) =
          -((κ ^ 2 - ν ^ 2) * a (m + 2)) - 2 * κ ^ 2 * a (m + 1) - κ ^ 2 * a m
            - (m:ℝ) * (((m:ℝ) + 1) * a (m + 3) + m * a (m + 2)) := by
        linear_combination hr
      have hP1 : |((m:ℝ) + 2) * a (m + 4) + ((m:ℝ) + 1) * a (m + 3)| ≤ B0 * ((m:ℝ) + 2) ^ k := by
        refine le_trans ?_ hstrong
        have hb : |((m:ℝ) + 1) * (((m:ℝ) + 2) * a (m + 4) + ((m:ℝ) + 1) * a (m + 3))|
            ≤ (K + m) * B := by
          rw [hid, abs_le]
          have f1 := abs_le.mp e1
          have f2 := abs_le.mp e2
          have f3 := abs_le.mp e3
          have f4 := abs_le.mp e4
          have hKB : (K + m) * B = |κ ^ 2 - ν ^ 2| * B + 2 * κ ^ 2 * B + κ ^ 2 * B + m * B := by
            rw [hK]; ring
          rw [hKB]
          constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2, f4.1, f4.2]
        rw [abs_mul, abs_of_pos hm1] at hb
        have : B * (1 + K / ((m:ℝ) + 1)) = (B * ((m:ℝ) + 1) + B * K) / ((m:ℝ) + 1) := by
          field_simp
        rw [this, le_div_iff₀ hm1]
        linarith
      have c1 : (((m + 1 : ℕ) : ℝ) + 1) = (m:ℝ) + 2 := by push_cast; ring
      rw [c1]
      have c2 : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
      rw [c2]
      exact ⟨le_trans h1 hBB, le_trans h2 hBB, le_trans h3 hBB, hP1⟩
  exact fun m => (key m).1

lemma growth (a : ℕ → ℝ) (κ ν : ℝ)
    (hrec : ∀ n : ℕ, ((n:ℝ) + 2) * ((n:ℝ) + 1) * a (n + 4) =
      -(((n:ℝ) + 1) * (2 * n + 1) * a (n + 3) + ((n:ℝ) ^ 2 + κ ^ 2 - ν ^ 2) * a (n + 2) +
        2 * κ ^ 2 * a (n + 1) + κ ^ 2 * a n)) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ m : ℕ, |a m| ≤ C * ((m:ℝ) + 1) ^ k :=
  ⟨|a 0| + |a 1| + |a 2| + (|a 3| + |a 2|), ⌈|κ ^ 2 - ν ^ 2| + 3 * κ ^ 2⌉₊, by positivity,
    growth' a κ ν hrec ⌈|κ ^ 2 - ν ^ 2| + 3 * κ ^ 2⌉₊ (Nat.le_ceil _)
    (|a 0| + |a 1| + |a 2| + (|a 3| + |a 2|)) le_rfl⟩

/-- Polynomially bounded sequences. -/
def PB (c : ℕ → ℝ) : Prop := ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ n : ℕ, |c n| ≤ C * ((n:ℝ) + 1) ^ k

lemma PB.shift {c : ℕ → ℝ} (h : PB c) : PB (fun n => c (n + 1)) := by
  obtain ⟨C, k, hC, h⟩ := h
  refine ⟨C * 2 ^ k, k, by positivity, fun n => ?_⟩
  refine (h (n + 1)).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  push_cast; linarith

lemma PB.mul {c d : ℕ → ℝ} (h : PB c) (h' : PB d) : PB (fun n => c n * d n) := by
  obtain ⟨C, k, hC, h⟩ := h
  obtain ⟨C', k', hC', h'⟩ := h'
  refine ⟨C * C', k + k', by positivity, fun n => ?_⟩
  rw [abs_mul, pow_add]
  calc |c n| * |d n| ≤ (C * ((n:ℝ) + 1) ^ k) * (C' * ((n:ℝ) + 1) ^ k') :=
        mul_le_mul (h n) (h' n) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma PB.add {c d : ℕ → ℝ} (h : PB c) (h' : PB d) : PB (fun n => c n + d n) := by
  obtain ⟨C, k, hC, h⟩ := h
  obtain ⟨C', k', hC', h'⟩ := h'
  refine ⟨C + C', k + k', by positivity, fun n => ?_⟩
  have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have p1 : ((n:ℝ) + 1) ^ k ≤ ((n:ℝ) + 1) ^ (k + k') := pow_le_pow_right₀ hn (by omega)
  have p2 : ((n:ℝ) + 1) ^ k' ≤ ((n:ℝ) + 1) ^ (k + k') := pow_le_pow_right₀ hn (by omega)
  calc |c n + d n| ≤ |c n| + |d n| := abs_add_le _ _
    _ ≤ C * ((n:ℝ) + 1) ^ k + C' * ((n:ℝ) + 1) ^ k' := add_le_add (h n) (h' n)
    _ ≤ C * ((n:ℝ) + 1) ^ (k + k') + C' * ((n:ℝ) + 1) ^ (k + k') :=
        add_le_add (mul_le_mul_of_nonneg_left p1 hC) (mul_le_mul_of_nonneg_left p2 hC')
    _ = _ := by ring

lemma PB.const (r : ℝ) : PB (fun _ => r) :=
  ⟨|r|, 0, abs_nonneg _, fun n => by simp⟩

lemma PB.natCast : PB (fun n => (n:ℝ)) :=
  ⟨1, 1, zero_le_one, fun n => by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_of_nonneg this]; linarith⟩

lemma PB.abs {c : ℕ → ℝ} (h : PB c) : PB (fun n => |c n|) := by
  obtain ⟨C, k, hC, h⟩ := h
  exact ⟨C, k, hC, fun n => by rw [abs_abs]; exact h n⟩

lemma PB.summable_norm {c : ℕ → ℝ} (h : PB c) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n => ‖c n * z ^ n‖) := by
  obtain ⟨C, k, hC, h⟩ := h
  set r : ℝ := (|z| + 1) / 2 with hr
  have hz0 := abs_nonneg z
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hzr : |z| ≤ r := by rw [hr]; linarith
  have hs : Summable (fun n : ℕ => ((n:ℝ)) ^ k * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  have hs' : Summable (fun n : ℕ => C / r * ((Nat.cast (n + 1) : ℝ) ^ k * r ^ (n + 1))) :=
    ((summable_nat_add_iff 1).mpr hs).mul_left _
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs'
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h1 : |c n| * |z| ^ n ≤ (C * ((n:ℝ) + 1) ^ k) * r ^ n :=
    mul_le_mul (h n) (pow_le_pow_left₀ hz0 hzr n) (by positivity) (by positivity)
  refine h1.trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

lemma PB.summable {c : ℕ → ℝ} (h : PB c) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n => c n * z ^ n) := (h.summable_norm hz).of_norm

/-- Termwise differentiation of a power series with polynomially bounded coefficients. -/
lemma PB.hasDerivAt {c : ℕ → ℝ} (h : PB c) {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun y => ∑' n, c n * y ^ n) (∑' n : ℕ, ((n:ℝ) + 1) * c (n + 1) * z ^ n) z := by
  set r : ℝ := (|z| + 1) / 2 with hr
  have hz0 := abs_nonneg z
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hzr : |z| < r := by rw [hr]; linarith
  have hd : PB (fun n => ((n:ℝ) + 1) * c (n + 1)) :=
    (PB.natCast.add (PB.const 1)).mul h.shift
  have hbs : Summable (fun n : ℕ => |c n| * (n * r ^ (n - 1))) := by
    rw [← summable_nat_add_iff 1]
    have := hd.summable_norm (z := r) (by rw [abs_of_pos hr0]; exact hr1)
    refine this.congr (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hr0,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hmain := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (t := Metric.ball (0:ℝ) r)
    (g := fun n y => c n * y ^ n) (g' := fun n y => c n * (n * y ^ (n - 1)))
    (y₀ := 0) (y := z) hbs Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n y _ => by
      simpa using ((hasDerivAt_pow n y).const_mul (c n)))
    (fun n y hy => by
      have hy' : |y| ≤ r := by
        have := Metric.mem_ball.mp hy
        rw [Real.dist_eq, sub_zero] at this
        exact this.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' _) (Nat.cast_nonneg n))
        (abs_nonneg _))
    (Metric.mem_ball_self hr0)
    (h.summable (z := 0) (by simp))
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hzr)
  have hsum : Summable (fun n : ℕ => c n * (n * z ^ (n - 1))) := by
    rw [← summable_nat_add_iff 1]
    refine (hd.summable hz).congr (fun n => ?_)
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have heq : (∑' n : ℕ, c n * ((n:ℝ) * z ^ (n - 1))) =
      ∑' n : ℕ, ((n:ℝ) + 1) * c (n + 1) * z ^ n := by
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr (fun n => ?_)
    push_cast
    ring
  rw [← heq]
  exact hmain


noncomputable def S (c : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n, c n * z ^ n

lemma PB.hasSum {c : ℕ → ℝ} (h : PB c) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => c n * z ^ n) (S c z) := (h.summable hz).hasSum

lemma S_zero (c : ℕ → ℝ) : S c 0 = c 0 := by
  unfold S
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

lemma shift_hasSum {g h : ℕ → ℝ} {z s : ℝ} (hs : HasSum (fun n => h n * z ^ n) s) (g0 : g 0 = 0)
    (hg : ∀ n, g (n + 1) = h n) : HasSum (fun n => g n * z ^ n) (z * s) := by
  have h1 : HasSum (fun n => g (n + 1) * z ^ (n + 1)) (z * s) := by
    have e : (fun n => g (n + 1) * z ^ (n + 1)) = fun n => z * (h n * z ^ n) := by
      funext n; rw [hg n, pow_succ]; ring
    rw [e]; exact hs.mul_left z
  have h2 := (hasSum_nat_add_iff (f := fun n => g n * z ^ n) 1).mp h1
  simpa [g0] using h2

/-- The power series built from the recursion solves the (shifted) Bessel equation. -/
lemma series_ode (a : ℕ → ℝ) (κ ν : ℝ) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hrec : ∀ n : ℕ, ((n:ℝ) + 2) * ((n:ℝ) + 1) * a (n + 4) =
      -(((n:ℝ) + 1) * (2 * n + 1) * a (n + 3) + ((n:ℝ) ^ 2 + κ ^ 2 - ν ^ 2) * a (n + 2) +
        2 * κ ^ 2 * a (n + 1) + κ ^ 2 * a n))
    (hPB : PB a) {z : ℝ} (hz : |z| < 1) :
    (1 + z) ^ 2 * S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z +
      (1 + z) * S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) z +
      (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * S (fun n : ℕ => a (n + 2)) z = 0 := by
  have P1 : PB (fun n => a (n + 1)) := hPB.shift
  have P2 : PB (fun n => a (n + 2)) := P1.shift
  have P3 : PB (fun n => a (n + 3)) := P2.shift
  have P4 : PB (fun n => a (n + 4)) := P3.shift
  have Q1 : PB (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) := (PB.natCast.add (PB.const 1)).mul P3
  have Q2 : PB (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) :=
    (PB.natCast.add (PB.const 1)).mul ((PB.natCast.add (PB.const 2)).mul P4)
  have s0 := P2.hasSum hz
  have s1 := Q1.hasSum hz
  have s2 := Q2.hasSum hz
  generalize S (fun n : ℕ => a (n + 2)) z = F0 at *
  generalize S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) z = F1 at *
  generalize S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z = F2 at *
  have t1 : HasSum (fun n => a (n + 1) * z ^ n) (z * F0) := shift_hasSum s0 ha1 (fun n => rfl)
  have t2 : HasSum (fun n => a n * z ^ n) (z * (z * F0)) := shift_hasSum t1 ha0 (fun n => rfl)
  have v1 : HasSum (fun n : ℕ => ((n:ℝ) * a (n + 2)) * z ^ n) (z * F1) :=
    shift_hasSum s1 (by simp) (fun n => by
      show ((n + 1 : ℕ) : ℝ) * a (n + 3) = ((n:ℝ) + 1) * a (n + 3)
      push_cast; ring)
  have w1 : HasSum (fun n : ℕ => ((n:ℝ) * (((n:ℝ) + 1) * a (n + 3))) * z ^ n) (z * F2) :=
    shift_hasSum s2 (by simp) (fun n => by
      show ((n + 1 : ℕ) : ℝ) * ((((n + 1 : ℕ) : ℝ) + 1) * a (n + 4)) =
        ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))
      push_cast; ring)
  have w2 : HasSum (fun n : ℕ => ((n:ℝ) * (((n:ℝ) - 1) * a (n + 2))) * z ^ n) (z * (z * F2)) :=
    shift_hasSum w1 (by simp) (fun n => by
      show ((n + 1 : ℕ) : ℝ) * ((((n + 1 : ℕ) : ℝ) - 1) * a (n + 3)) =
        (n:ℝ) * (((n:ℝ) + 1) * a (n + 3))
      push_cast; ring)
  have tot := ((((((s2.add (w1.mul_left 2)).add w2).add s1).add v1).add
    (s0.mul_left (κ ^ 2 - ν ^ 2))).add (t1.mul_left (2 * κ ^ 2))).add (t2.mul_left (κ ^ 2))
  have hzero : HasSum (fun _ : ℕ => (0:ℝ)) (F2 + 2 * (z * F2) + z * (z * F2) + F1 + z * F1 +
      (κ ^ 2 - ν ^ 2) * F0 + 2 * κ ^ 2 * (z * F0) + κ ^ 2 * (z * (z * F0))) := by
    have hfun : (fun _ : ℕ => (0:ℝ)) = fun n : ℕ =>
        ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4)) * z ^ n +
        2 * (((n:ℝ) * (((n:ℝ) + 1) * a (n + 3))) * z ^ n) +
        ((n:ℝ) * (((n:ℝ) - 1) * a (n + 2))) * z ^ n + ((n:ℝ) + 1) * a (n + 3) * z ^ n +
        ((n:ℝ) * a (n + 2)) * z ^ n + (κ ^ 2 - ν ^ 2) * (a (n + 2) * z ^ n) +
        2 * κ ^ 2 * (a (n + 1) * z ^ n) + κ ^ 2 * (a n * z ^ n) := by
      funext n
      linear_combination (-(z ^ n)) * hrec n
    rw [hfun]; exact tot
  have key := hzero.unique hasSum_zero
  linear_combination key


lemma gron (δ ε p r : ℝ → ℝ) (T Pm Rm : ℝ)
    (hδ : ∀ t ∈ Icc 0 T, HasDerivAt δ (ε t) t)
    (hε : ∀ t ∈ Icc 0 T, HasDerivAt ε (-(p t * ε t) - r t * δ t) t)
    (hp : ∀ t ∈ Icc 0 T, |p t| ≤ Pm) (hr : ∀ t ∈ Icc 0 T, |r t| ≤ Rm)
    (h0 : δ 0 = 0) (h0' : ε 0 = 0) : ∀ t ∈ Icc 0 T, δ t = 0 := by
  have hE : ∀ t ∈ Icc (0:ℝ) T, HasDerivAt (fun s => δ s ^ 2 + ε s ^ 2)
      (2 * δ t * ε t + 2 * ε t * (-(p t * ε t) - r t * δ t)) t := by
    intro t ht
    have := ((hδ t ht).pow 2).add ((hε t ht).pow 2)
    refine this.congr_deriv ?_
    simp
  have bound : ∀ t ∈ Ico (0:ℝ) T,
      ‖2 * δ t * ε t + 2 * ε t * (-(p t * ε t) - r t * δ t)‖ ≤
        (1 + 2 * Pm + Rm) * ‖δ t ^ 2 + ε t ^ 2‖ := by
    intro t ht
    have hp' := hp t ⟨ht.1, ht.2.le⟩
    have hr' := hr t ⟨ht.1, ht.2.le⟩
    generalize δ t = d at *
    generalize ε t = e at *
    generalize p t = P at *
    generalize r t = R at *
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ d ^ 2 + e ^ 2)]
    have b1 : |2 * d * e| ≤ d ^ 2 + e ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (d + e)], by nlinarith [sq_nonneg (d - e)]⟩
    have hPm : 0 ≤ Pm := (abs_nonneg P).trans hp'
    have hRm : 0 ≤ Rm := (abs_nonneg R).trans hr'
    have b2 : |P * (2 * e ^ 2)| ≤ 2 * Pm * (d ^ 2 + e ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * e ^ 2)]
      calc |P| * (2 * e ^ 2) ≤ Pm * (2 * e ^ 2) := mul_le_mul_of_nonneg_right hp' (by positivity)
        _ ≤ 2 * Pm * (d ^ 2 + e ^ 2) := by nlinarith [sq_nonneg d]
    have b3 : |R * (2 * d * e)| ≤ Rm * (d ^ 2 + e ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hr' b1 (abs_nonneg _) hRm
    have f1 := abs_le.mp b1
    have f2 := abs_le.mp b2
    have f3 := abs_le.mp b3
    rw [abs_le]
    constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, f3.1, f3.2]
  have main := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 1 + 2 * Pm + Rm)
    (f := fun s => δ s ^ 2 + ε s ^ 2)
    (f' := fun t => 2 * δ t * ε t + 2 * ε t * (-(p t * ε t) - r t * δ t)) (a := 0) (b := T)
    (fun t ht => (hE t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hE t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [h0, h0']) bound
  intro t ht
  have h1 : δ t ^ 2 + ε t ^ 2 = 0 := main t ht
  have h2 : δ t ^ 2 = 0 := by nlinarith [sq_nonneg (δ t), sq_nonneg (ε t)]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h2

lemma gron2 (δ ε p r : ℝ → ℝ) (q Pm Rm : ℝ)
    (hδ : ∀ t ∈ Icc (-q) q, HasDerivAt δ (ε t) t)
    (hε : ∀ t ∈ Icc (-q) q, HasDerivAt ε (-(p t * ε t) - r t * δ t) t)
    (hp : ∀ t ∈ Icc (-q) q, |p t| ≤ Pm) (hr : ∀ t ∈ Icc (-q) q, |r t| ≤ Rm)
    (h0 : δ 0 = 0) (h0' : ε 0 = 0) : ∀ t ∈ Icc (-q) q, δ t = 0 := by
  intro t ht
  rcases le_total 0 t with h | h
  · have hq : 0 ≤ q := h.trans ht.2
    have sub : ∀ s ∈ Icc (0:ℝ) q, s ∈ Icc (-q) q := fun s hs => ⟨by linarith [hs.1], hs.2⟩
    exact gron δ ε p r q Pm Rm (fun s hs => hδ s (sub s hs)) (fun s hs => hε s (sub s hs))
      (fun s hs => hp s (sub s hs)) (fun s hs => hr s (sub s hs)) h0 h0' t ⟨h, ht.2⟩
  · have sub : ∀ s ∈ Icc (0:ℝ) q, -s ∈ Icc (-q) q := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
    have := gron (fun s => δ (-s)) (fun s => -ε (-s)) (fun s => -p (-s)) (fun s => r (-s)) q Pm Rm
      (fun s hs => by
        have := (hδ (-s) (sub s hs)).comp s (hasDerivAt_neg s)
        exact this.congr_deriv (by ring))
      (fun s hs => by
        have := ((hε (-s) (sub s hs)).comp s (hasDerivAt_neg s)).neg
        exact this.congr_deriv (by ring))
      (fun s hs => by rw [abs_neg]; exact hp _ (sub s hs))
      (fun s hs => hr _ (sub s hs)) (by simpa using h0) (by simpa using h0')
      (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa using this

lemma PB.cauchy {c d : ℕ → ℝ} (h : PB c) (h' : PB d) :
    PB (fun n => ∑ j ∈ Finset.range (n + 1), c j * d (n - j)) := by
  obtain ⟨C, k, hC, h⟩ := h
  obtain ⟨C', k', hC', h'⟩ := h'
  refine ⟨C * C', k + k' + 1, by positivity, fun n => ?_⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  calc |∑ j ∈ Finset.range (n + 1), c j * d (n - j)|
      ≤ ∑ j ∈ Finset.range (n + 1), |c j * d (n - j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), (C * ((n:ℝ) + 1) ^ k) * (C' * ((n:ℝ) + 1) ^ k') := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul]
        have hjr : (j:ℝ) ≤ n := Nat.cast_le.mpr hj'
        have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        have hjn : ((n - j : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n j)
        have hjn0 : (0:ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.cast_nonneg _
        refine mul_le_mul ((h j).trans ?_) ((h' (n - j)).trans ?_) (abs_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hC
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k') hC'
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

lemma PB.antideriv {c : ℕ → ℝ} (h : PB c) : PB (fun n : ℕ => c (n - 1) / (n:ℝ)) := by
  obtain ⟨C, k, hC, h⟩ := h
  refine ⟨C, k, hC, fun n => ?_⟩
  rcases n with _ | n
  · simp; positivity
  · rw [abs_div]
    simp only [Nat.add_sub_cancel]
    have hn : (1:ℝ) ≤ |((n + 1 : ℕ) : ℝ)| := by
      rw [Nat.abs_cast]; exact_mod_cast Nat.succ_pos n
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    calc |c n| / |((n + 1 : ℕ) : ℝ)| ≤ |c n| := div_le_self (abs_nonneg _) hn
      _ ≤ C * ((n:ℝ) + 1) ^ k := h n
      _ ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k) hC


/-- Part A: any solution of Bessel's equation on `(0, ∞)` has the midpoint-series integral. -/
lemma main_of_ode (ν κ c q : ℝ) (w w' : ℝ → ℝ) (hκ : 0 < κ) (hq0 : 0 ≤ q) (hq : q < 1)
    (hw : ∀ x, 0 < x → HasDerivAt w (w' x) x)
    (hw' : ∀ x, 0 < x → HasDerivAt w' (-(w' x / x) - (1 - ν ^ 2 / x ^ 2) * w x) x) :
    HasSum (integralTerm ν κ (w κ) (κ * w' κ) c q)
      (c * ∫ z in (-q)..q, (w (κ * (1 + z))) ^ 2) := by
  have hrec := sc_rec ν κ (w κ) (κ * w' κ)
  have ha0 : sc ν κ (w κ) (κ * w' κ) 0 = 0 := rfl
  have ha1 : sc ν κ (w κ) (κ * w' κ) 1 = 0 := rfl
  have ha2 : sc ν κ (w κ) (κ * w' κ) 2 = w κ := rfl
  have ha3 : sc ν κ (w κ) (κ * w' κ) 3 = κ * w' κ := rfl
  have htc : ∀ n, taylorCoeff ν κ (w κ) (κ * w' κ) n = sc ν κ (w κ) (κ * w' κ) (n + 2) :=
    fun n => rfl
  generalize sc ν κ (w κ) (κ * w' κ) = a at *
  have hPB : PB a := growth a κ ν hrec
  have P2 : PB (fun n => a (n + 2)) := hPB.shift.shift
  have P3 : PB (fun n => a (n + 3)) := P2.shift
  have Q1 : PB (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) := (PB.natCast.add (PB.const 1)).mul P3
  have d0 : ∀ z, |z| < 1 → HasDerivAt (S (fun n => a (n + 2)))
      (S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) z) z := fun z hz => P2.hasDerivAt hz
  have d1 : ∀ z, |z| < 1 → HasDerivAt (S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)))
      (S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z) z := fun z hz => by
    have := Q1.hasDerivAt hz
    have e : S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z =
        ∑' n : ℕ, ((n:ℝ) + 1) * ((((n + 1 : ℕ) : ℝ) + 1) * a (n + 4)) * z ^ n := by
      unfold S
      refine tsum_congr fun n => ?_
      push_cast; ring
    rw [e]; exact this
  have hode : ∀ z : ℝ, |z| < 1 →
      (1 + z) ^ 2 * S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z +
      (1 + z) * S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) z +
      (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * S (fun n : ℕ => a (n + 2)) z = 0 :=
    fun z hz => series_ode a κ ν ha0 ha1 hrec hPB hz
  generalize hf0 : S (fun n => a (n + 2)) = f0 at *
  generalize hf1 : S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) = f1 at *
  generalize hf2 : S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) = f2 at *
  have hη : 0 < 1 - q := by linarith
  have habs : ∀ z ∈ Icc (-q) q, |z| < 1 := fun z hz =>
    (abs_le.mpr ⟨hz.1, hz.2⟩).trans_lt hq
  have heq : ∀ z ∈ Icc (-q) q, w (κ * (1 + z)) - f0 z = 0 := by
    refine gron2 (fun z => w (κ * (1 + z)) - f0 z) (fun z => κ * w' (κ * (1 + z)) - f1 z)
      (fun z => 1 / (1 + z)) (fun z => κ ^ 2 - ν ^ 2 / (1 + z) ^ 2) q (1 / (1 - q))
      (κ ^ 2 + ν ^ 2 / (1 - q) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    · intro z hz
      have h1z : 0 < 1 + z := by linarith [hz.1]
      have hx : 0 < κ * (1 + z) := mul_pos hκ h1z
      have hlin : HasDerivAt (fun y : ℝ => κ * (1 + y)) (κ * 1) z :=
        ((hasDerivAt_id z).const_add 1).const_mul κ
      have := ((hw _ hx).comp z hlin).sub (d0 z (habs z hz))
      exact this.congr_deriv (by ring)
    · intro z hz
      have h1z : 0 < 1 + z := by linarith [hz.1]
      have hx : 0 < κ * (1 + z) := mul_pos hκ h1z
      have hlin : HasDerivAt (fun y : ℝ => κ * (1 + y)) (κ * 1) z :=
        ((hasDerivAt_id z).const_add 1).const_mul κ
      have := (((hw' _ hx).comp z hlin).const_mul κ).sub (d1 z (habs z hz))
      refine this.congr_deriv ?_
      have ho := hode z (habs z hz)
      have hS2 : f2 z = -(f1 z / (1 + z)) - (κ ^ 2 - ν ^ 2 / (1 + z) ^ 2) * f0 z := by
        field_simp
        linear_combination ho
      rw [hS2]
      field_simp
      ring
    · intro z hz
      have h1z : 1 - q ≤ 1 + z := by linarith [hz.1]
      rw [abs_of_pos (one_div_pos.mpr (by linarith))]
      exact one_div_le_one_div_of_le hη h1z
    · intro z hz
      have h1z : 1 - q ≤ 1 + z := by linarith [hz.1]
      have h1z' : 0 < 1 + z := by linarith
      have h2 : ν ^ 2 / (1 + z) ^ 2 ≤ ν ^ 2 / (1 - q) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity)
          (pow_le_pow_left₀ hη.le h1z 2)
      have h3 : 0 ≤ ν ^ 2 / (1 + z) ^ 2 := by positivity
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg κ]
    · simp only [add_zero, mul_one]
      rw [← hf0, S_zero, ha2]; ring
    · simp only [add_zero, mul_one]
      rw [← hf1, S_zero, ha3]; simp
  -- Cauchy square
  set cc : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 1), a (j + 2) * a (n - j + 2) with hcc
  have Pcc : PB cc := P2.cauchy P2
  have hsq : ∀ z, |z| < 1 → S cc z = f0 z ^ 2 := by
    intro z hz
    have hn := P2.summable_norm hz
    have h1 := hasSum_sum_range_mul_of_summable_norm hn hn
    have h2 := Pcc.hasSum hz
    have e : (fun n => cc n * z ^ n) = fun n => ∑ k ∈ Finset.range (n + 1),
        a (k + 2) * z ^ k * (a (n - k + 2) * z ^ (n - k)) := by
      funext n
      rw [hcc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
      rw [this]; ring
    rw [e] at h2
    have := h2.unique h1
    rw [this, ← hf0, sq]; rfl
  have Pg : PB (fun n : ℕ => cc (n - 1) / (n:ℝ)) := Pcc.antideriv
  have dG : ∀ z, |z| < 1 → HasDerivAt (S (fun n : ℕ => cc (n - 1) / (n:ℝ))) (f0 z ^ 2) z := by
    intro z hz
    have := Pg.hasDerivAt hz
    rw [← hsq z hz]
    have e : S cc z = ∑' n : ℕ, ((n:ℝ) + 1) * (cc (n + 1 - 1) / ((n + 1 : ℕ) : ℝ)) * z ^ n := by
      unfold S
      refine tsum_congr fun n => ?_
      have : ((n:ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
    rw [e]; exact this
  have hcong : ∫ z in (-q)..q, (w (κ * (1 + z))) ^ 2 = ∫ z in (-q)..q, f0 z ^ 2 := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by linarith)] at hz
    have := heq z hz
    rw [sub_eq_zero.mp this]
  have hFTC : ∫ z in (-q)..q, f0 z ^ 2 =
      S (fun n : ℕ => cc (n - 1) / (n:ℝ)) q - S (fun n : ℕ => cc (n - 1) / (n:ℝ)) (-q) := by
    have hsub : ∀ z ∈ uIcc (-q) q, |z| < 1 := fun z hz => by
      rw [uIcc_of_le (by linarith)] at hz; exact habs z hz
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => dG z (hsub z hz)) ?_
    refine ContinuousOn.intervalIntegrable fun z hz => ?_
    have : ContinuousAt f0 z := (d0 z (hsub z hz)).continuousAt
    exact (this.pow 2).continuousWithinAt
  rw [hcong, hFTC]
  have hq' : |q| < 1 := by rw [abs_of_nonneg hq0]; exact hq
  have hq'' : |-q| < 1 := by rw [abs_neg]; exact hq'
  have hs := (((Pg.hasSum hq').sub (Pg.hasSum hq'')).mul_left c)
  have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun x y h => by
    simp only at h; omega
  rw [← hinj.hasSum_iff] at hs
  · have e : integralTerm ν κ (w κ) (κ * w' κ) c q =
        (fun n : ℕ => c * (cc (n - 1) / (n:ℝ) * q ^ n - cc (n - 1) / (n:ℝ) * (-q) ^ n)) ∘
          fun m : ℕ => 2 * m + 1 := by
      funext m
      have hodd : (-q) ^ (2 * m + 1) = -(q ^ (2 * m + 1)) := Odd.neg_pow ⟨m, rfl⟩ q
      have hne : (2 * (m:ℝ) + 1) ≠ 0 := by positivity
      simp only [Function.comp, integralTerm, htc, Nat.add_sub_cancel, hodd, hcc]
      push_cast
      field_simp
      try ring
    rw [e]; exact hs
  · intro x hx
    rcases Nat.even_or_odd x with he | ho
    · show c * (cc (x - 1) / (x:ℝ) * q ^ x - cc (x - 1) / (x:ℝ) * (-q) ^ x) = 0
      rw [he.neg_pow]; ring
    · obtain ⟨m, rfl⟩ := ho
      exact absurd ⟨m, rfl⟩ hx


/-! ### Bessel `J`: derivative and recurrence -/

lemma gamma_inv_bound (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℂ, ‖μ‖ ≤ R → ∀ m : ℕ,
    ‖(Complex.Gamma (m + μ + 1))⁻¹‖ ≤ C := by
  set N : ℕ := ⌈R⌉₊ + 1 with hN
  have hNR : R + 1 ≤ N := by
    rw [hN]; push_cast; linarith [Nat.le_ceil R]
  have hcont : Continuous (fun s : ℂ => (Complex.Gamma s)⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) (R + N + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun μ hμ m => ?_⟩
  have small : ∀ m : ℕ, m ≤ N → ‖(Complex.Gamma (m + μ + 1))⁻¹‖ ≤ max M 0 := by
    intro m hm
    refine (hM _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff]
    have hm' : (m:ℝ) ≤ N := Nat.cast_le.mpr hm
    calc ‖(m:ℂ) + μ + 1‖ ≤ ‖(m:ℂ) + μ‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(m:ℂ)‖ + ‖μ‖ + ‖(1:ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ R + N + 1 := by
          rw [Complex.norm_natCast, norm_one]; linarith
  induction m with
  | zero => exact small 0 (Nat.zero_le _)
  | succ m ih =>
    by_cases hm : m + 1 ≤ N
    · exact small _ hm
    · have hmN : (N:ℝ) ≤ m := by
        have : N ≤ m := by omega
        exact Nat.cast_le.mpr this
      set s : ℂ := (m:ℂ) + μ + 1 with hs
      have hre : 1 ≤ s.re := by
        have h1 := Complex.abs_re_le_norm μ
        have h2 := abs_le.mp h1
        simp only [hs, Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith [h2.1]
      have hs1 : 1 ≤ ‖s‖ := hre.trans (Complex.re_le_norm s)
      have hs0 : s ≠ 0 := by
        intro h; rw [h, norm_zero] at hs1; linarith
      have e : ((m + 1 : ℕ) : ℂ) + μ + 1 = s + 1 := by rw [hs]; push_cast; ring
      rw [e, Complex.Gamma_add_one s hs0, mul_inv, norm_mul, norm_inv]
      calc ‖s‖⁻¹ * ‖(Complex.Gamma s)⁻¹‖ ≤ 1 * ‖(Complex.Gamma s)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs1) (norm_nonneg _)
        _ = ‖(Complex.Gamma s)⁻¹‖ := one_mul _
        _ ≤ _ := ih

/-- reciprocal Gamma -/
noncomputable def rG (s : ℝ) : ℝ := (Real.Gamma s)⁻¹

lemma rG_cast (s : ℝ) : ((rG s : ℝ) : ℂ) = (Complex.Gamma (s:ℂ))⁻¹ := by
  unfold rG
  rw [Complex.ofReal_inv, Complex.Gamma_ofReal]

lemma rgamma_bound (μ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, |rG (m + μ + 1)| ≤ C := by
  obtain ⟨C, hC, h⟩ := gamma_inv_bound |μ|
  refine ⟨C, hC, fun m => ?_⟩
  have := h (μ:ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]) m
  have e : (Complex.Gamma ((m:ℂ) + (μ:ℂ) + 1))⁻¹ = ((rG (m + μ + 1) : ℝ) : ℂ) := by
    rw [rG_cast]; push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at this
  exact this

lemma rG_rec (s : ℝ) : rG s = s * rG (s + 1) := by
  unfold rG
  by_cases hs : s = 0
  · subst hs; simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

noncomputable def ec (μ Λ : ℝ) (m : ℕ) : ℝ :=
  (-1) ^ m * rG (m + μ + 1) * Λ ^ m / m.factorial

lemma ec_PB (μ Λ : ℝ) (hΛ : 0 ≤ Λ) : PB (ec μ Λ) := by
  obtain ⟨C, hC, h⟩ := rgamma_bound μ
  refine ⟨C * Real.exp Λ, 0, by positivity, fun m => ?_⟩
  simp only [pow_zero, mul_one]
  unfold ec
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_nonneg hΛ, Nat.abs_cast, mul_div_assoc]
  exact mul_le_mul (h m) (Real.pow_div_factorial_le_exp Λ hΛ m) (by positivity) hC

lemma ec_succ (μ Λ : ℝ) (m : ℕ) :
    ((m:ℝ) + 1) * ec μ Λ (m + 1) = -Λ * ec (μ + 1) Λ m := by
  unfold ec
  have e : ((m + 1 : ℕ) : ℝ) + μ + 1 = (m:ℝ) + (μ + 1) + 1 := by push_cast; ring
  rw [e, Nat.factorial_succ]
  have h1 : ((m:ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma ec_pred (μ Λ : ℝ) (m : ℕ) : ec (μ - 1) Λ m = ((m:ℝ) + μ) * ec μ Λ m := by
  unfold ec
  have e : (m:ℝ) + (μ - 1) + 1 = (m:ℝ) + μ := by ring
  rw [e, rG_rec ((m:ℝ) + μ)]
  ring

lemma ec_hasDerivAt (μ Λ : ℝ) (hΛ : 0 ≤ Λ) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (S (ec μ Λ)) (-Λ * S (ec (μ + 1) Λ) s) s := by
  have := (ec_PB μ Λ hΛ).hasDerivAt hs
  have e : -Λ * S (ec (μ + 1) Λ) s = ∑' n : ℕ, ((n:ℝ) + 1) * ec μ Λ (n + 1) * s ^ n := by
    unfold S
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [ec_succ]; ring
  rw [e]; exact this

lemma besselJ_eq (μ : ℝ) {x X : ℝ} (hx : 0 < x) (hX : 0 < X) :
    besselJ μ x = (x / 2) ^ μ * S (ec μ ((X / 2) ^ 2)) ((x / X) ^ 2) := by
  unfold besselJ S
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx2 : 0 < x / 2 := by positivity
  have e1 : (x / 2) ^ (2 * (m:ℝ) + μ) = ((x / 2) ^ 2) ^ m * (x / 2) ^ μ := by
    rw [Real.rpow_add hx2, Real.rpow_mul hx2.le, Real.rpow_two, Real.rpow_natCast]
  have e2 : ((X / 2) ^ 2) ^ m * ((x / X) ^ 2) ^ m = ((x / 2) ^ 2) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e1, ← e2]
  unfold ec rG
  ring

lemma besselJ_hasDerivAt (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ μ) (-besselJ (μ + 1) x + μ / x * besselJ μ x) x := by
  have hX : 0 < 2 * x := by positivity
  have hs : |(x / (2 * x)) ^ 2| < 1 := by
    have : x / (2 * x) = 1 / 2 := by field_simp
    rw [this]; norm_num
  have heq : besselJ μ =ᶠ[𝓝 x] fun y =>
      (y / 2) ^ μ * S (ec μ ((2 * x / 2) ^ 2)) ((y / (2 * x)) ^ 2) := by
    filter_upwards [lt_mem_nhds hx] with y hy using besselJ_eq μ hy hX
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hx2 : x / 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => (y / 2) ^ μ) (μ * (x / 2) ^ (μ - 1) * (1 / 2)) x := by
    have := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hx2)).comp x
      ((hasDerivAt_id x).div_const 2)
    exact this
  have h2 : HasDerivAt (fun y : ℝ => (y / (2 * x)) ^ 2) (2 * (x / (2 * x)) * (1 / (2 * x))) x := by
    have := ((hasDerivAt_id x).div_const (2 * x)).pow 2
    refine this.congr_deriv ?_
    simp
  have h3 := (ec_hasDerivAt μ ((2 * x / 2) ^ 2) (by positivity) hs).comp x h2
  have := h1.mul h3
  refine this.congr_deriv ?_
  simp only [Function.comp]
  rw [besselJ_eq (μ + 1) hx hX, besselJ_eq μ hx hX, Real.rpow_add_one hx2, Real.rpow_sub_one hx2]
  generalize S (ec μ ((2 * x / 2) ^ 2)) ((x / (2 * x)) ^ 2) = E
  generalize S (ec (μ + 1) ((2 * x / 2) ^ 2)) ((x / (2 * x)) ^ 2) = E1
  generalize (x / 2) ^ μ = P
  field_simp
  ring

lemma ec_rec_sum (μ Λ : ℝ) {s : ℝ} (hΛ : 0 < Λ) (hs : |s| < 1) :
    S (ec (μ - 1) Λ) s = μ * S (ec μ Λ) s - Λ * (s * S (ec (μ + 1) Λ) s) := by
  have A := (ec_PB (μ - 1) _ hΛ.le).hasSum hs
  have B := (ec_PB μ _ hΛ.le).hasSum hs
  have C := (ec_PB (μ + 1) _ hΛ.le).hasSum hs
  have C' : HasSum (fun m : ℕ => (-(m:ℝ) * ec μ Λ m / Λ) * s ^ m) (s * S (ec (μ + 1) Λ) s) :=
    shift_hasSum C (by simp) (fun m => by
      have := ec_succ μ Λ m
      rw [div_eq_iff hΛ.ne']
      push_cast
      linear_combination -this)
  have D := (B.mul_left μ).sub (C'.mul_left Λ)
  have e : (fun m : ℕ => ec (μ - 1) Λ m * s ^ m) =
      fun m : ℕ => μ * (ec μ Λ m * s ^ m) - Λ * ((-(m:ℝ) * ec μ Λ m / Λ) * s ^ m) := by
    funext m
    rw [ec_pred]
    field_simp
    ring
  rw [e] at A
  exact A.unique D

/-- three-term recurrence -/
lemma besselJ_rec (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJ (μ - 1) x + besselJ (μ + 1) x = 2 * μ / x * besselJ μ x := by
  have hX : 0 < 2 * x := by positivity
  have hs : |(x / (2 * x)) ^ 2| < 1 := by
    have : x / (2 * x) = 1 / 2 := by field_simp
    rw [this]; norm_num
  have hΛ : (0:ℝ) < (2 * x / 2) ^ 2 := by positivity
  have hx2 : x / 2 ≠ 0 := by positivity
  rw [besselJ_eq (μ - 1) hx hX, besselJ_eq (μ + 1) hx hX, besselJ_eq μ hx hX,
    ec_rec_sum μ _ hΛ hs, Real.rpow_add_one hx2, Real.rpow_sub_one hx2]
  generalize S (ec μ ((2 * x / 2) ^ 2)) ((x / (2 * x)) ^ 2) = E
  generalize S (ec (μ + 1) ((2 * x / 2) ^ 2)) ((x / (2 * x)) ^ 2) = E1
  generalize (x / 2) ^ μ = P
  field_simp
  ring

noncomputable def Jd (μ x : ℝ) : ℝ := -besselJ (μ + 1) x + μ / x * besselJ μ x

lemma Jd_hasDerivAt (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Jd μ) (-(Jd μ x / x) - (1 - μ ^ 2 / x ^ 2) * besselJ μ x) x := by
  have e : Jd μ = fun y => -besselJ (μ + 1) y + μ * y⁻¹ * besselJ μ y := by
    funext y; unfold Jd; rw [div_eq_mul_inv]
  rw [e]
  have h1 := besselJ_hasDerivAt (μ + 1) hx
  have h0 := besselJ_hasDerivAt μ hx
  have hinv := (hasDerivAt_inv hx.ne').const_mul μ
  have := h1.neg.add (hinv.mul h0)
  refine this.congr_deriv ?_
  have r := besselJ_rec (μ + 1) hx
  rw [add_sub_cancel_right] at r
  have hj2 : besselJ (μ + 1 + 1) x = 2 * (μ + 1) / x * besselJ (μ + 1) x - besselJ μ x := by
    linarith
  beta_reduce
  rw [hj2]
  generalize besselJ (μ + 1) x = j1
  generalize besselJ μ x = j0
  field_simp
  ring


/-! ### Analytic dependence on the order; existence of the limit defining `Y` -/

noncomputable def Jc (x : ℝ) (μ : ℂ) : ℂ :=
  ∑' m : ℕ, ((-1:ℂ) ^ m * ((x / 2 : ℝ) : ℂ) ^ (2 * (m:ℂ) + μ) *
    (Complex.Gamma ((m:ℂ) + μ + 1))⁻¹ / (m.factorial : ℂ))

lemma Jc_ofReal {x : ℝ} (hx : 0 < x) (μ : ℝ) : Jc x (μ:ℂ) = ((besselJ μ x : ℝ) : ℂ) := by
  unfold Jc besselJ
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  have hx2 : 0 < x / 2 := by positivity
  have e0 : ((2 * (m:ℝ) + μ : ℝ) : ℂ) = 2 * (m:ℂ) + (μ:ℂ) := by push_cast; ring
  have h1 : ((x / 2 : ℝ) : ℂ) ^ (2 * (m:ℂ) + (μ:ℂ)) = (((x / 2) ^ (2 * (m:ℝ) + μ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx2.le, e0]
  have h2 : Complex.Gamma ((m:ℂ) + (μ:ℂ) + 1) = ((Real.Gamma (m + μ + 1) : ℝ) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [h1, h2]
  generalize (x / 2) ^ (2 * (m:ℝ) + μ) = P
  generalize Real.Gamma (m + μ + 1) = G
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

lemma Jc_differentiable {x : ℝ} (hx : 0 < x) : Differentiable ℂ (Jc x) := by
  have hx2 : 0 < x / 2 := by positivity
  have hxh : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx2.ne'
  have hball : ∀ R : ℝ, 0 < R → DifferentiableOn ℂ (Jc x) (Metric.ball 0 R) := by
    intro R hR
    obtain ⟨C, hC, h⟩ := gamma_inv_bound R
    set P : ℝ := (x / 2) ^ R + (x / 2) ^ (-R) with hP
    have hP0 : 0 ≤ P := by positivity
    have hu : Summable (fun m : ℕ => P * C * (((x / 2) ^ 2) ^ m / m.factorial)) :=
      (Real.summable_pow_div_factorial _).mul_left _
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun m => ?_) Metric.isOpen_ball
      (fun m μ hμ => ?_)
    · have : Differentiable ℂ (fun μ : ℂ => (-1:ℂ) ^ m * ((x / 2 : ℝ) : ℂ) ^ (2 * (m:ℂ) + μ) *
          (Complex.Gamma ((m:ℂ) + μ + 1))⁻¹ / (m.factorial : ℂ)) := by
        refine ((Differentiable.const_mul ?_ _).mul ?_).div_const _
        · exact fun μ => (differentiableAt_id.const_add _).const_cpow (Or.inl hxh)
        · exact Complex.differentiable_one_div_Gamma.comp
            ((differentiable_id.const_add _).add_const _)
      exact this.differentiableOn
    · have hμ' : ‖μ‖ ≤ R := by
        have := Metric.mem_ball.mp hμ
        rw [dist_zero_right] at this
        exact this.le
      have hre := abs_le.mp ((Complex.abs_re_le_norm μ).trans hμ')
      have hcp : ‖((x / 2 : ℝ) : ℂ) ^ (2 * (m:ℂ) + μ)‖ ≤ ((x / 2) ^ 2) ^ m * P := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx2]
        have : (2 * (m:ℂ) + μ).re = 2 * (m:ℝ) + μ.re := by simp
        rw [this, Real.rpow_add hx2, Real.rpow_mul hx2.le, Real.rpow_two, Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total 1 (x / 2) with h1 | h1
        · calc (x / 2) ^ μ.re ≤ (x / 2) ^ R := Real.rpow_le_rpow_of_exponent_le h1 hre.2
            _ ≤ P := by rw [hP]; linarith [Real.rpow_nonneg hx2.le (-R)]
        · calc (x / 2) ^ μ.re ≤ (x / 2) ^ (-R) :=
                Real.rpow_le_rpow_of_exponent_ge hx2 h1 hre.1
            _ ≤ P := by rw [hP]; linarith [Real.rpow_nonneg hx2.le R]
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast]
      calc ‖((x / 2 : ℝ) : ℂ) ^ (2 * (m:ℂ) + μ)‖ * ‖(Complex.Gamma ((m:ℂ) + μ + 1))⁻¹‖ /
            (m.factorial : ℝ) ≤ (((x / 2) ^ 2) ^ m * P) * C / (m.factorial : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul hcp (h μ hμ' m) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  intro μ
  exact (hball (‖μ‖ + 1) (by positivity)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))

lemma besselJ_neg_nat (n : ℕ) (x : ℝ) :
    besselJ (-(n:ℝ)) x = (-1) ^ n * besselJ (n:ℝ) x := by
  unfold besselJ
  rw [← tsum_mul_left]
  have hinj : Function.Injective (fun j : ℕ => j + n) := fun a b h => by
    simp only at h; omega
  rw [← hinj.tsum_eq (f := fun m : ℕ => (-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + -(n:ℝ)) /
      ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + -(n:ℝ) + 1)))]
  · refine tsum_congr fun j => ?_
    have e1 : ((j + n : ℕ) : ℝ) + -(n:ℝ) + 1 = (j:ℝ) + 1 := by push_cast; ring
    have e2 : 2 * ((j + n : ℕ) : ℝ) + -(n:ℝ) = 2 * (j:ℝ) + n := by push_cast; ring
    have e3 : (j:ℝ) + (n:ℝ) + 1 = ((j + n : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e1, e2, e3, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, pow_add]
    ring
  · intro m hm
    by_contra hcon
    have hlt : m < n := by
      by_contra h'
      exact hcon ⟨m - n, by simp only; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
    have e : (m:ℝ) + -((m + k + 1 : ℕ) : ℝ) + 1 = -(k:ℝ) := by push_cast; ring
    rw [Function.mem_support] at hm
    apply hm
    rw [e, Real.Gamma_neg_nat_eq_zero]
    simp

lemma G_zero {ν x : ℝ} (h : Real.sin (Real.pi * ν) = 0) :
    Real.cos (Real.pi * ν) * besselJ ν x - besselJ (-ν) x = 0 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have hν : ν = n := by
    have : (n:ℝ) * Real.pi = ν * Real.pi := by rw [hn]; ring
    exact (mul_right_cancel₀ Real.pi_ne_zero this).symm
  subst hν
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have hc : Real.cos (Real.pi * ((k:ℤ):ℝ)) = (-1) ^ k := by
      rw [mul_comm]; exact_mod_cast Real.cos_nat_mul_pi k
    rw [hc]
    have := besselJ_neg_nat k x
    push_cast at this ⊢
    rw [this]; ring
  · have hc : Real.cos (Real.pi * ((-(k:ℤ) : ℤ) : ℝ)) = (-1) ^ k := by
      push_cast
      rw [mul_neg, Real.cos_neg, mul_comm]; exact_mod_cast Real.cos_nat_mul_pi k
    rw [hc]
    have := besselJ_neg_nat k x
    push_cast at this ⊢
    rw [neg_neg, this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num

noncomputable def Fq (μ x : ℝ) : ℝ :=
  (Real.cos (Real.pi * μ) * besselJ μ x - besselJ (-μ) x) / Real.sin (Real.pi * μ)

lemma Fq_exists_lim (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ L : ℝ, Tendsto (fun μ => Fq μ x) (𝓝[≠] ν) (𝓝 L) := by
  set Gc : ℂ → ℂ := fun μ => Complex.cos (Real.pi * μ) * Jc x μ - Jc x (-μ) with hGc
  set Sc : ℂ → ℂ := fun μ => Complex.sin (Real.pi * μ) with hSc
  have hJd := Jc_differentiable hx
  have hGd : Differentiable ℂ Gc := by
    have h1 : Differentiable ℂ (fun μ : ℂ => Complex.cos (Real.pi * μ)) :=
      Complex.differentiable_cos.comp (differentiable_id.const_mul _)
    exact (h1.mul hJd).sub (hJd.comp differentiable_neg)
  have hSd : ∀ μ : ℂ, HasDerivAt Sc (Complex.cos (Real.pi * μ) * Real.pi) μ := by
    intro μ
    have h := ((hasDerivAt_id μ).const_mul (Real.pi : ℂ)).csin
    simp only [id, mul_one] at h
    exact h
  have hcast : ∀ μ : ℝ, ((Fq μ x : ℝ) : ℂ) = Gc μ / Sc μ := by
    intro μ
    simp only [hGc, hSc, Fq]
    rw [Jc_ofReal hx, ← Complex.ofReal_neg, Jc_ofReal hx]
    push_cast
    rfl
  have hcomplex : ∃ L : ℂ, Tendsto (fun μ : ℂ => Gc μ / Sc μ) (𝓝[≠] (ν:ℂ)) (𝓝 L) := by
    by_cases h : Real.sin (Real.pi * ν) = 0
    · have hG0 : Gc ν = 0 := by
        have := G_zero (x := x) h
        simp only [hGc]
        rw [Jc_ofReal hx, ← Complex.ofReal_neg, Jc_ofReal hx]
        have h2 := congrArg (fun t : ℝ => (t : ℂ)) this
        beta_reduce at h2
        push_cast at h2 ⊢
        exact h2
      have hS0 : Sc ν = 0 := by
        simp only [hSc]
        have h2 := congrArg (fun t : ℝ => (t : ℂ)) h
        beta_reduce at h2
        push_cast at h2 ⊢
        exact h2
      have hcos : Complex.cos (Real.pi * ν) * Real.pi ≠ 0 := by
        refine mul_ne_zero ?_ (by exact_mod_cast Real.pi_ne_zero)
        intro hc
        have hc' : Real.cos (Real.pi * ν) = 0 := by
          have : ((Real.cos (Real.pi * ν) : ℝ) : ℂ) = 0 := by push_cast; exact hc
          exact_mod_cast this
        have := Real.sin_sq_add_cos_sq (Real.pi * ν)
        rw [h, hc'] at this
        norm_num at this
      have T1 := hasDerivAt_iff_tendsto_slope.mp (hGd (ν:ℂ)).hasDerivAt
      have T2 := hasDerivAt_iff_tendsto_slope.mp (hSd (ν:ℂ))
      refine ⟨_, (T1.div T2 hcos).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      have hne : μ - (ν:ℂ) ≠ 0 := sub_ne_zero.mpr hμ
      simp only [Pi.div_apply, slope_def_field, hG0, hS0, sub_zero]
      rw [div_div_div_cancel_right₀ hne]
    · have hS0 : Sc ν ≠ 0 := by
        simp only [hSc]
        intro hc
        apply h
        have : ((Real.sin (Real.pi * ν) : ℝ) : ℂ) = 0 := by push_cast; exact hc
        exact_mod_cast this
      have hcont : ContinuousAt (fun μ : ℂ => Gc μ / Sc μ) ν :=
        (hGd (ν:ℂ)).continuousAt.div (hSd (ν:ℂ)).continuousAt hS0
      exact ⟨_, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩
  obtain ⟨L, hL⟩ := hcomplex
  have hof : Tendsto (fun μ : ℝ => (μ:ℂ)) (𝓝[≠] ν) (𝓝[≠] (ν:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto ν).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    simpa using hμ
  refine ⟨L.re, ?_⟩
  have := (Complex.continuous_re.tendsto L).comp (hL.comp hof)
  refine this.congr fun μ => ?_
  simp only [Function.comp]
  rw [← hcast, Complex.ofReal_re]

lemma Y_tendsto (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun μ => Fq μ x) (𝓝[≠] ν) (𝓝 (besselY ν x)) := by
  obtain ⟨L, hL⟩ := Fq_exists_lim ν hx
  have : besselY ν x = L := hL.limUnder_eq
  rw [this]; exact hL


/-! ### Local series representations -/

lemma series_repr (ν κ q : ℝ) (w w' : ℝ → ℝ) (hκ : 0 < κ) (_hq0 : 0 ≤ q) (hq : q < 1)
    (hw : ∀ x, 0 < x → HasDerivAt w (w' x) x)
    (hw' : ∀ x, 0 < x → HasDerivAt w' (-(w' x / x) - (1 - ν ^ 2 / x ^ 2) * w x) x) :
    ∀ z ∈ Icc (-q) q, w (κ * (1 + z)) - S (fun n => sc ν κ (w κ) (κ * w' κ) (n + 2)) z = 0 := by
  have hrec := sc_rec ν κ (w κ) (κ * w' κ)
  have ha0 : sc ν κ (w κ) (κ * w' κ) 0 = 0 := rfl
  have ha1 : sc ν κ (w κ) (κ * w' κ) 1 = 0 := rfl
  have ha2 : sc ν κ (w κ) (κ * w' κ) 2 = w κ := rfl
  have ha3 : sc ν κ (w κ) (κ * w' κ) 3 = κ * w' κ := rfl
  have htc : ∀ n, taylorCoeff ν κ (w κ) (κ * w' κ) n = sc ν κ (w κ) (κ * w' κ) (n + 2) :=
    fun n => rfl
  generalize sc ν κ (w κ) (κ * w' κ) = a at *
  have hPB : PB a := growth a κ ν hrec
  have P2 : PB (fun n => a (n + 2)) := hPB.shift.shift
  have P3 : PB (fun n => a (n + 3)) := P2.shift
  have Q1 : PB (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) := (PB.natCast.add (PB.const 1)).mul P3
  have d0 : ∀ z, |z| < 1 → HasDerivAt (S (fun n => a (n + 2)))
      (S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) z) z := fun z hz => P2.hasDerivAt hz
  have d1 : ∀ z, |z| < 1 → HasDerivAt (S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)))
      (S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z) z := fun z hz => by
    have := Q1.hasDerivAt hz
    have e : S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z =
        ∑' n : ℕ, ((n:ℝ) + 1) * ((((n + 1 : ℕ) : ℝ) + 1) * a (n + 4)) * z ^ n := by
      unfold S
      refine tsum_congr fun n => ?_
      push_cast; ring
    rw [e]; exact this
  have hode : ∀ z : ℝ, |z| < 1 →
      (1 + z) ^ 2 * S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z +
      (1 + z) * S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) z +
      (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * S (fun n : ℕ => a (n + 2)) z = 0 :=
    fun z hz => series_ode a κ ν ha0 ha1 hrec hPB hz
  generalize hf0 : S (fun n => a (n + 2)) = f0 at *
  generalize hf1 : S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) = f1 at *
  generalize hf2 : S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) = f2 at *
  have hη : 0 < 1 - q := by linarith
  have habs : ∀ z ∈ Icc (-q) q, |z| < 1 := fun z hz =>
    (abs_le.mpr ⟨hz.1, hz.2⟩).trans_lt hq
  have heq : ∀ z ∈ Icc (-q) q, w (κ * (1 + z)) - f0 z = 0 := by
    refine gron2 (fun z => w (κ * (1 + z)) - f0 z) (fun z => κ * w' (κ * (1 + z)) - f1 z)
      (fun z => 1 / (1 + z)) (fun z => κ ^ 2 - ν ^ 2 / (1 + z) ^ 2) q (1 / (1 - q))
      (κ ^ 2 + ν ^ 2 / (1 - q) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    · intro z hz
      have h1z : 0 < 1 + z := by linarith [hz.1]
      have hx : 0 < κ * (1 + z) := mul_pos hκ h1z
      have hlin : HasDerivAt (fun y : ℝ => κ * (1 + y)) (κ * 1) z :=
        ((hasDerivAt_id z).const_add 1).const_mul κ
      have := ((hw _ hx).comp z hlin).sub (d0 z (habs z hz))
      exact this.congr_deriv (by ring)
    · intro z hz
      have h1z : 0 < 1 + z := by linarith [hz.1]
      have hx : 0 < κ * (1 + z) := mul_pos hκ h1z
      have hlin : HasDerivAt (fun y : ℝ => κ * (1 + y)) (κ * 1) z :=
        ((hasDerivAt_id z).const_add 1).const_mul κ
      have := (((hw' _ hx).comp z hlin).const_mul κ).sub (d1 z (habs z hz))
      refine this.congr_deriv ?_
      have ho := hode z (habs z hz)
      have hS2 : f2 z = -(f1 z / (1 + z)) - (κ ^ 2 - ν ^ 2 / (1 + z) ^ 2) * f0 z := by
        field_simp
        linear_combination ho
      rw [hS2]
      field_simp
      ring
    · intro z hz
      have h1z : 1 - q ≤ 1 + z := by linarith [hz.1]
      rw [abs_of_pos (one_div_pos.mpr (by linarith))]
      exact one_div_le_one_div_of_le hη h1z
    · intro z hz
      have h1z : 1 - q ≤ 1 + z := by linarith [hz.1]
      have h1z' : 0 < 1 + z := by linarith
      have h2 : ν ^ 2 / (1 + z) ^ 2 ≤ ν ^ 2 / (1 - q) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity)
          (pow_le_pow_left₀ hη.le h1z 2)
      have h3 : 0 ≤ ν ^ 2 / (1 + z) ^ 2 := by positivity
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg κ]
    · simp only [add_zero, mul_one]
      rw [← hf0, S_zero, ha2]; ring
    · simp only [add_zero, mul_one]
      rw [← hf1, S_zero, ha3]; simp
  exact heq

lemma series_facts (ν κ u₀ u₁ : ℝ) : ∃ f1 f2 : ℝ → ℝ,
    (∀ z : ℝ, |z| < 1 → HasDerivAt (S (fun n => sc ν κ u₀ u₁ (n + 2))) (f1 z) z) ∧
    (∀ z : ℝ, |z| < 1 → HasDerivAt f1 (f2 z) z) ∧
    (∀ z : ℝ, |z| < 1 → (1 + z) ^ 2 * f2 z + (1 + z) * f1 z +
      (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * S (fun n => sc ν κ u₀ u₁ (n + 2)) z = 0) := by
  have hrec := sc_rec ν κ u₀ u₁
  have ha0 : sc ν κ u₀ u₁ 0 = 0 := rfl
  have ha1 : sc ν κ u₀ u₁ 1 = 0 := rfl
  generalize sc ν κ u₀ u₁ = a at *
  have hPB : PB a := growth a κ ν hrec
  have P2 : PB (fun n => a (n + 2)) := hPB.shift.shift
  have P3 : PB (fun n => a (n + 3)) := P2.shift
  have Q1 : PB (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) := (PB.natCast.add (PB.const 1)).mul P3
  have d0 : ∀ z, |z| < 1 → HasDerivAt (S (fun n => a (n + 2)))
      (S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) z) z := fun z hz => P2.hasDerivAt hz
  have d1 : ∀ z, |z| < 1 → HasDerivAt (S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)))
      (S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z) z := fun z hz => by
    have := Q1.hasDerivAt hz
    have e : S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z =
        ∑' n : ℕ, ((n:ℝ) + 1) * ((((n + 1 : ℕ) : ℝ) + 1) * a (n + 4)) * z ^ n := by
      unfold S
      refine tsum_congr fun n => ?_
      push_cast; ring
    rw [e]; exact this
  have hode : ∀ z : ℝ, |z| < 1 →
      (1 + z) ^ 2 * S (fun n : ℕ => ((n:ℝ) + 1) * (((n:ℝ) + 2) * a (n + 4))) z +
      (1 + z) * S (fun n : ℕ => ((n:ℝ) + 1) * a (n + 3)) z +
      (κ ^ 2 * (1 + z) ^ 2 - ν ^ 2) * S (fun n : ℕ => a (n + 2)) z = 0 :=
    fun z hz => series_ode a κ ν ha0 ha1 hrec hPB hz
  exact ⟨_, _, d0, d1, hode⟩

lemma local_ode (g : ℝ → ℝ) (ν x₀ u₀ u₁ : ℝ) (hx₀ : 0 < x₀)
    (h : ∀ z : ℝ, |z| < 1 → g (x₀ * (1 + z)) = S (fun n => sc ν x₀ u₀ u₁ (n + 2)) z) :
    HasDerivAt g (deriv g x₀) x₀ ∧
    HasDerivAt (deriv g) (-(deriv g x₀ / x₀) - (1 - ν ^ 2 / x₀ ^ 2) * g x₀) x₀ := by
  obtain ⟨f1, f2, d0, d1, hode⟩ := series_facts ν x₀ u₀ u₁
  generalize S (fun n => sc ν x₀ u₀ u₁ (n + 2)) = f0 at *
  have hzx : ∀ x ∈ Ioo (0:ℝ) (2 * x₀), |x / x₀ - 1| < 1 := by
    intro x hx
    rw [abs_lt]
    have h1 : 0 < x / x₀ := div_pos hx.1 hx₀
    have h2 : x / x₀ < 2 := by rw [div_lt_iff₀ hx₀]; linarith [hx.2]
    constructor <;> linarith
  have hgx : ∀ x ∈ Ioo (0:ℝ) (2 * x₀), g x = f0 (x / x₀ - 1) := by
    intro x hx
    have := h _ (hzx x hx)
    rw [← this]; congr 1; field_simp; ring
  have hopen : ∀ x ∈ Ioo (0:ℝ) (2 * x₀), Ioo (0:ℝ) (2 * x₀) ∈ 𝓝 x :=
    fun x hx => isOpen_Ioo.mem_nhds hx
  have hloc : ∀ x ∈ Ioo (0:ℝ) (2 * x₀), HasDerivAt g (f1 (x / x₀ - 1) * (1 / x₀)) x := by
    intro x hx
    have hlin : HasDerivAt (fun y : ℝ => y / x₀ - 1) (1 / x₀) x :=
      ((hasDerivAt_id x).div_const x₀).sub_const 1
    have := (d0 _ (hzx x hx)).comp x hlin
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hopen x hx] with y hy using hgx y hy
  have hx₀mem : x₀ ∈ Ioo (0:ℝ) (2 * x₀) := ⟨hx₀, by linarith⟩
  have hderiv : ∀ x ∈ Ioo (0:ℝ) (2 * x₀), deriv g x = f1 (x / x₀ - 1) * (1 / x₀) :=
    fun x hx => (hloc x hx).deriv
  have hz0 : x₀ / x₀ - 1 = 0 := by rw [div_self hx₀.ne', sub_self]
  have h2 : HasDerivAt (deriv g) (f2 (x₀ / x₀ - 1) * (1 / x₀) * (1 / x₀)) x₀ := by
    have hlin : HasDerivAt (fun y : ℝ => y / x₀ - 1) (1 / x₀) x₀ :=
      ((hasDerivAt_id x₀).div_const x₀).sub_const 1
    have := ((d1 _ (hzx x₀ hx₀mem)).comp x₀ hlin).mul_const (1 / x₀)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hopen x₀ hx₀mem] with y hy using hderiv y hy
  refine ⟨(hloc x₀ hx₀mem).differentiableAt.hasDerivAt, h2.congr_deriv ?_⟩
  have ho := hode 0 (by simp)
  rw [hderiv x₀ hx₀mem, hgx x₀ hx₀mem, hz0]
  simp only [add_zero, one_pow, one_mul, mul_one] at ho
  field_simp
  linear_combination ho

/-! ### The combination defining `Y`, for nearby orders -/

noncomputable def Wd (μ x : ℝ) : ℝ :=
  (Real.cos (Real.pi * μ) * Jd μ x - Jd (-μ) x) / Real.sin (Real.pi * μ)

lemma Fq_hasDerivAt (μ : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (Fq μ) (Wd μ x) x :=
  (((besselJ_hasDerivAt μ hx).const_mul (Real.cos (Real.pi * μ))).sub
    (besselJ_hasDerivAt (-μ) hx)).div_const (Real.sin (Real.pi * μ))

lemma Wd_hasDerivAt (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Wd μ) (-(Wd μ x / x) - (1 - μ ^ 2 / x ^ 2) * Fq μ x) x := by
  have := (((Jd_hasDerivAt μ hx).const_mul (Real.cos (Real.pi * μ))).sub
    (Jd_hasDerivAt (-μ) hx)).div_const (Real.sin (Real.pi * μ))
  refine this.congr_deriv ?_
  unfold Wd Fq
  ring

lemma Wd_eq (μ : ℝ) {x : ℝ} (hx : 0 < x) : Wd μ x = Fq (μ - 1) x - μ / x * Fq μ x := by
  have hc : Real.cos (Real.pi * (μ - 1)) = -Real.cos (Real.pi * μ) := by
    rw [mul_sub, mul_one, Real.cos_sub_pi]
  have hs : Real.sin (Real.pi * (μ - 1)) = -Real.sin (Real.pi * μ) := by
    rw [mul_sub, mul_one, Real.sin_sub_pi]
  have e1 : -(μ - 1) = -μ + 1 := by ring
  have r := besselJ_rec μ hx
  have ha : besselJ (μ - 1) x = 2 * μ / x * besselJ μ x - besselJ (μ + 1) x := by linarith
  unfold Wd Fq Jd
  rw [hc, hs, e1, ha, div_neg]
  ring

lemma series_cont (κ ν : ℝ) {l : Filter ℝ} (u₀ u₁ : ℝ → ℝ) (U₀ U₁ : ℝ)
    (hl : Tendsto (fun μ : ℝ => μ) l (𝓝 ν)) (h0 : Tendsto u₀ l (𝓝 U₀))
    (h1 : Tendsto u₁ l (𝓝 U₁)) {z : ℝ} (hz : |z| < 1) :
    Tendsto (fun μ => S (fun n => sc μ κ (u₀ μ) (u₁ μ) (n + 2)) z) l
      (𝓝 (S (fun n => sc ν κ U₀ U₁ (n + 2)) z)) := by
  have hform : ∀ (m : ℕ) (μ' u v : ℝ), sc μ' κ u v (m + 4) =
      -(((m:ℝ) + 1) * (2 * m + 1) * sc μ' κ u v (m + 3) +
        ((m:ℝ) ^ 2 + κ ^ 2 - μ' ^ 2) * sc μ' κ u v (m + 2) +
        2 * κ ^ 2 * sc μ' κ u v (m + 1) + κ ^ 2 * sc μ' κ u v m) /
        (((m:ℝ) + 2) * ((m:ℝ) + 1)) := by
    intro m μ' u v
    rw [eq_div_iff (by positivity)]
    linear_combination sc_rec μ' κ u v m
  have coef : ∀ m : ℕ,
      Tendsto (fun μ => sc μ κ (u₀ μ) (u₁ μ) m) l (𝓝 (sc ν κ U₀ U₁ m)) ∧
      Tendsto (fun μ => sc μ κ (u₀ μ) (u₁ μ) (m + 1)) l (𝓝 (sc ν κ U₀ U₁ (m + 1))) ∧
      Tendsto (fun μ => sc μ κ (u₀ μ) (u₁ μ) (m + 2)) l (𝓝 (sc ν κ U₀ U₁ (m + 2))) ∧
      Tendsto (fun μ => sc μ κ (u₀ μ) (u₁ μ) (m + 3)) l (𝓝 (sc ν κ U₀ U₁ (m + 3))) := by
    intro m
    induction m with
    | zero => exact ⟨tendsto_const_nhds, tendsto_const_nhds, h0, h1⟩
    | succ m ih =>
      obtain ⟨t0, t1, t2, t3⟩ := ih
      refine ⟨t1, t2, t3, ?_⟩
      have e : (fun μ => sc μ κ (u₀ μ) (u₁ μ) (m + 4)) = fun μ =>
          -(((m:ℝ) + 1) * (2 * m + 1) * sc μ κ (u₀ μ) (u₁ μ) (m + 3) +
            ((m:ℝ) ^ 2 + κ ^ 2 - μ ^ 2) * sc μ κ (u₀ μ) (u₁ μ) (m + 2) +
            2 * κ ^ 2 * sc μ κ (u₀ μ) (u₁ μ) (m + 1) + κ ^ 2 * sc μ κ (u₀ μ) (u₁ μ) m) /
            (((m:ℝ) + 2) * ((m:ℝ) + 1)) := funext fun μ => hform m μ _ _
      show Tendsto (fun μ => sc μ κ (u₀ μ) (u₁ μ) (m + 4)) l (𝓝 (sc ν κ U₀ U₁ (m + 4)))
      rw [e, hform m ν U₀ U₁]
      exact ((((t3.const_mul _).add
        (((tendsto_const_nhds (x := (m:ℝ) ^ 2 + κ ^ 2)).sub (hl.pow 2)).mul t2)).add
        (t1.const_mul _)).add (t0.const_mul _)).neg.div_const _
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, |κ ^ 2 - ν ^ 2| + 3 * κ ^ 2 + 1 ≤ k₀ := ⟨_, Nat.le_ceil _⟩
  have ev1 : ∀ᶠ μ in l, |κ ^ 2 - μ ^ 2| + 3 * κ ^ 2 ≤ k₀ := by
    have ht : Tendsto (fun μ => |κ ^ 2 - μ ^ 2| + 3 * κ ^ 2) l
        (𝓝 (|κ ^ 2 - ν ^ 2| + 3 * κ ^ 2)) :=
      ((tendsto_const_nhds.sub (hl.pow 2)).abs).add_const _
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _))] with μ hμ
    exact hμ.le.trans hk₀
  have ev2 : ∀ᶠ μ in l, |u₀ μ| ≤ |U₀| + 1 := by
    filter_upwards [h0.abs.eventually (gt_mem_nhds (lt_add_one _))] with μ hμ using hμ.le
  have ev3 : ∀ᶠ μ in l, |u₁ μ| ≤ |U₁| + 1 := by
    filter_upwards [h1.abs.eventually (gt_mem_nhds (lt_add_one _))] with μ hμ using hμ.le
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = 2 * (|U₀| + 1) + (|U₁| + 1) := ⟨_, rfl⟩
  have hB0nn : 0 ≤ B0 := by rw [hB0]; positivity
  have hc : PB (fun n : ℕ => B0 * ((n:ℝ) + 3) ^ k₀) :=
    ⟨B0 * 3 ^ k₀, k₀, by positivity, fun n => by
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_of_nonneg (by positivity), mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hB0nn⟩
  unfold S
  refine tendsto_tsum_of_dominated_convergence (hc.summable_norm hz)
    (fun n => ((coef n).2.2.1).mul_const _) ?_
  filter_upwards [ev1, ev2, ev3] with μ h1' h2' h3' n
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ B0 * ((n:ℝ) + 3) ^ k₀)]
  have a0 : sc μ κ (u₀ μ) (u₁ μ) 0 = 0 := rfl
  have a1 : sc μ κ (u₀ μ) (u₁ μ) 1 = 0 := rfl
  have a2 : sc μ κ (u₀ μ) (u₁ μ) 2 = u₀ μ := rfl
  have a3 : sc μ κ (u₀ μ) (u₁ μ) 3 = u₁ μ := rfl
  have hb : |sc μ κ (u₀ μ) (u₁ μ) 0| + |sc μ κ (u₀ μ) (u₁ μ) 1| + |sc μ κ (u₀ μ) (u₁ μ) 2| +
      (|sc μ κ (u₀ μ) (u₁ μ) 3| + |sc μ κ (u₀ μ) (u₁ μ) 2|) ≤ B0 := by
    rw [a0, a1, a2, a3, abs_zero, hB0]; linarith
  have := growth' (sc μ κ (u₀ μ) (u₁ μ)) κ μ (sc_rec μ κ (u₀ μ) (u₁ μ)) k₀ h1' B0 hb (n + 2)
  have e : (((n + 2 : ℕ) : ℝ) + 1) = (n:ℝ) + 3 := by push_cast; ring
  rw [e] at this
  exact this

lemma Y_local (ν : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) {z : ℝ} (hz : |z| < 1) :
    besselY ν (x₀ * (1 + z)) = S (fun n => sc ν x₀ (besselY ν x₀)
      (x₀ * (besselY (ν - 1) x₀ - ν / x₀ * besselY ν x₀)) (n + 2)) z := by
  have h1z : 0 < 1 + z := by linarith [(abs_lt.mp hz).1]
  have TL := Y_tendsto ν (mul_pos hx₀ h1z)
  have T0 := Y_tendsto ν hx₀
  have hid : Tendsto (fun μ : ℝ => μ) (𝓝[≠] ν) (𝓝 ν) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have Tm1 : Tendsto (fun μ => Fq (μ - 1) x₀) (𝓝[≠] ν) (𝓝 (besselY (ν - 1) x₀)) := by
    have hshift : Tendsto (fun μ : ℝ => μ - 1) (𝓝[≠] ν) (𝓝[≠] (ν - 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hid.sub_const 1, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      simp only [mem_compl_iff, mem_singleton_iff] at hμ ⊢
      intro h; exact hμ (by linarith)
    exact (Y_tendsto (ν - 1) hx₀).comp hshift
  have T1 : Tendsto (fun μ => x₀ * Wd μ x₀) (𝓝[≠] ν)
      (𝓝 (x₀ * (besselY (ν - 1) x₀ - ν / x₀ * besselY ν x₀))) := by
    have := (Tm1.sub ((hid.div_const x₀).mul T0)).const_mul x₀
    refine this.congr fun μ => ?_
    rw [Wd_eq μ hx₀]
  have TR := series_cont x₀ ν (fun μ => Fq μ x₀) (fun μ => x₀ * Wd μ x₀) _ _ hid T0 T1 hz
  refine tendsto_nhds_unique TL (TR.congr fun μ => ?_)
  have h1 := series_repr μ x₀ |z| (Fq μ) (Wd μ) hx₀ (abs_nonneg z) hz
    (fun y hy => Fq_hasDerivAt μ hy) (fun y hy => Wd_hasDerivAt μ hy) z
    ⟨neg_abs_le z, le_abs_self z⟩
  exact (sub_eq_zero.mp h1).symm

lemma final : type_of% @OMA.S_mo_116682.main := by
  intro ν a b k V ha hab hk J Y D hD A B c q κ u₀ u₁
  have hc : 0 < c := by show 0 < (a + b) / 2; linarith
  have hκ : 0 < κ := mul_pos hk hc
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq : q < 1 := by
    show (b - a) / (b + a) < 1
    rw [div_lt_one (by linarith)]; linarith
  have hJ : ∀ x, 0 < x → HasDerivAt J (deriv J x) x ∧
      HasDerivAt (deriv J) (-(deriv J x / x) - (1 - ν ^ 2 / x ^ 2) * J x) x := by
    intro x hx
    refine local_ode J ν x (J x) (x * Jd ν x) hx (fun z hz => ?_)
    have h1 := series_repr ν x |z| (besselJ ν) (Jd ν) hx (abs_nonneg z) hz
      (fun y hy => besselJ_hasDerivAt ν hy) (fun y hy => Jd_hasDerivAt ν hy) z
      ⟨neg_abs_le z, le_abs_self z⟩
    exact sub_eq_zero.mp h1
  have hY : ∀ x, 0 < x → HasDerivAt Y (deriv Y x) x ∧
      HasDerivAt (deriv Y) (-(deriv Y x / x) - (1 - ν ^ 2 / x ^ 2) * Y x) x := by
    intro x hx
    exact local_ode Y ν x _ _ hx (fun z hz => Y_local ν hx hz)
  have key := main_of_ode ν κ c q (fun x => A * J x + B * Y x)
    (fun x => A * deriv J x + B * deriv Y x) hκ hq0 hq
    (fun x hx => ((hJ x hx).1.const_mul A).add ((hY x hx).1.const_mul B))
    (fun x hx => (((hJ x hx).2.const_mul A).add ((hY x hx).2.const_mul B)).congr_deriv (by ring))
  have hint : c * ∫ z in (-q)..q, (A * J (κ * (1 + z)) + B * Y (κ * (1 + z))) ^ 2 =
      ∫ r in a..b, (A * J (k * r) + B * Y (k * r)) ^ 2 := by
    have := intervalIntegral.integral_comp_add_mul
      (f := fun r => (A * J (k * r) + B * Y (k * r)) ^ 2) (a := -q) (b := q) hc.ne' c
    have hab' : b + a ≠ 0 := by linarith
    have e1 : c + c * (-q) = a := by
      show (a + b) / 2 + (a + b) / 2 * (-((b - a) / (b + a))) = a
      field_simp; ring
    have e2 : c + c * q = b := by
      show (a + b) / 2 + (a + b) / 2 * ((b - a) / (b + a)) = b
      field_simp; ring
    rw [e1, e2] at this
    have e3 : (fun z => (A * J (κ * (1 + z)) + B * Y (κ * (1 + z))) ^ 2) =
        fun z => (fun r => (A * J (k * r) + B * Y (k * r)) ^ 2) (c + c * z) := by
      funext z
      have : κ * (1 + z) = k * (c + c * z) := by show k * c * (1 + z) = _; ring
      rw [this]
    rw [e3, this, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [← hint]
  exact key

end OMA.P116682

theorem OMA.solution : type_of% @OMA.S_mo_116682.main := OMA.P116682.final
