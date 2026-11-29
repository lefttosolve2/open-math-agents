import OMAStatements.S_oeis_a330445
import Mathlib

/-!
# Proof of OEIS A330445

We prove that `a(n) ~ (n - 1)! / (log 2)^(n - 1)` as `n → ∞`, where
`a(n) = n! [x^n] ∑_{k=1}^n ∑_{m=1}^n ((-1)^(m+1) / (k m)) (exp(x) - 1)^(k m)`.

The proof proceeds in four elementary steps:
1. Express `a(n) = ∑_{d=1}^n c(n, d) f(d)` where `c(n, d) = (d - 1)! S(n, d)` and
   `f(d) = ∑_{m ∣ d} (-1)^(m+1)`, and apply Abel summation with
   `F(x) = ∑_{d=1}^x f(d) - x log 2`.
2. Show `T1(n) = ∑_{d=1}^n c(n, d) = ∑_{j=1}^∞ j^(n-1) / 2^j ~ (n - 1)! / (log 2)^n`.
3. Prove `c(n, d)` is log-concave in `d`, deduce its total variation is at most
   `2 max_d c(n, d)`, and prove `max_d c(n, d) = O(T1(n) / √n)` via a variance lower bound.
4. Prove `|F(x)| = o(√x)` via Dirichlet's hyperbola identity `∑_{d≤x} f(d) = D(x) - 2 D(⌊x/2⌋)`
   and an elementary pigeonhole / piecewise-linear bound on `∑_{m≤√x} ({x/m} - 1/2)`.
-/

namespace OMA.A330445Proof

open PowerSeries Filter Asymptotics BigOperators MeasureTheory

/-! ### Part 1: Combinatorial identity and Abel summation -/

/-- Stirling numbers of the second kind. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, d + 1 => (d + 1) * stirling2 n (d + 1) + stirling2 n d

lemma stirling2_eq_zero_of_lt {n d : ℕ} (h : n < d) : stirling2 n d = 0 := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d => rfl
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [stirling2]
      rw [ih (by omega), ih (by omega)]
      ring

lemma stirling2_self (n : ℕ) : stirling2 n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stirling2, stirling2_eq_zero_of_lt (Nat.lt_succ_self n), ih]
    ring

lemma stirling2_one (n : ℕ) (hn : 1 ≤ n) : stirling2 n 1 = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change 1 * stirling2 (m + 1) 1 + stirling2 (m + 1) 0 = 1
      rw [ih (by omega)]
      rfl

lemma derivative_exp_sub_one :
    PowerSeries.derivative ℚ (PowerSeries.exp ℚ - 1) = PowerSeries.exp ℚ := by
  ext n
  rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
    PowerSeries.coeff_exp]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
    Nat.factorial_succ]
  push_cast
  field_simp

lemma coeff_exp_sub_one_pow (n d : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ d) =
      (d.factorial * stirling2 n d : ℚ) := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [stirling2]
    | succ d =>
      simp [stirling2, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        PowerSeries.constantCoeff_exp]
  | succ n ih =>
    cases d with
    | zero =>
      simp [stirling2, PowerSeries.coeff_one]
    | succ d =>
      have hderiv : PowerSeries.derivative ℚ ((PowerSeries.exp ℚ - 1) ^ (d + 1)) =
          PowerSeries.C ((d + 1 : ℕ) : ℚ) * ((PowerSeries.exp ℚ - 1) ^ (d + 1) +
            (PowerSeries.exp ℚ - 1) ^ d) := by
        rw [PowerSeries.derivative_pow, derivative_exp_sub_one]
        simp only [Nat.add_sub_cancel, map_natCast]
        rw [pow_succ]
        ring
      have hcoeff := congr_arg (PowerSeries.coeff n) hderiv
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, map_add] at hcoeff
      have hmul : (n.factorial : ℚ) * ((↑n + 1) *
          PowerSeries.coeff (n + 1) ((PowerSeries.exp ℚ - 1) ^ (d + 1))) =
          (n.factorial : ℚ) * (((d + 1 : ℕ) : ℚ) *
            (PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ (d + 1)) +
              PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ d))) := by
        rw [mul_comm ((↑n : ℚ) + 1), hcoeff]
      have hfac : ((n + 1).factorial : ℚ) = (n.factorial : ℚ) * ((n : ℚ) + 1) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, mul_assoc]
      rw [hmul]
      have h1 := ih (d + 1)
      have h2 := ih d
      have h3 : (n.factorial : ℚ) * (((d + 1 : ℕ) : ℚ) *
          (PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ (d + 1)) +
            PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ d))) =
          ((d + 1 : ℕ) : ℚ) * ((n.factorial : ℚ) *
            PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ (d + 1)) +
            (n.factorial : ℚ) * PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ d)) := by ring
      rw [h3, h1, h2]
      simp only [stirling2, Nat.factorial_succ]
      push_cast
      ring

/-- Weights `c(n, d) = (d - 1)! * S(n, d)`. -/
def c (n d : ℕ) : ℕ := (d - 1).factorial * stirling2 n d

/-- Divisor alternating sum `f(d) = ∑_{m ∣ d} (-1)^(m + 1)`. -/
def fDiv (d : ℕ) : ℤ := ∑ m ∈ d.divisors, (-1 : ℤ) ^ (m + 1)

lemma a_eq_sum_c_mul_fDiv (n : ℕ) :
    ((OMA.S_oeis_a330445.a n : ℚ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (c n d : ℝ) * (fDiv d : ℝ) := by
  have hq : OMA.S_oeis_a330445.a n =
      ∑ d ∈ Finset.Icc 1 n, (c n d : ℚ) * (fDiv d : ℚ) := by
    unfold OMA.S_oeis_a330445.a
    simp only [map_sum, PowerSeries.coeff_C_mul, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 n, ∀ m ∈ Finset.Icc 1 n,
        (n.factorial : ℚ) * (((-1 : ℚ) ^ (m + 1) / ((k : ℚ) * (m : ℚ))) *
          PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ (k * m))) =
        ((-1 : ℚ) ^ (m + 1)) * (c n (k * m) : ℚ) := by
      intro k hk m hm
      have hk0 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hm0 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hkm0 : 1 ≤ k * m := Nat.mul_pos hk0 hm0
      have hfac : ((k * m).factorial : ℚ) = ((k * m : ℕ) : ℚ) * ((k * m - 1).factorial : ℚ) := by
        cases h : k * m with
        | zero => omega
        | succ t => simp [Nat.factorial_succ]
      have hceq := coeff_exp_sub_one_pow n (k * m)
      have hkm_ne : ((k : ℚ) * (m : ℚ)) ≠ 0 := by positivity
      calc (n.factorial : ℚ) * (((-1 : ℚ) ^ (m + 1) / ((k : ℚ) * (m : ℚ))) *
            PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ (k * m)))
          = ((-1 : ℚ) ^ (m + 1) / ((k : ℚ) * (m : ℚ))) *
              ((n.factorial : ℚ) * PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ (k * m))) := by
            ring
        _ = ((-1 : ℚ) ^ (m + 1) / ((k : ℚ) * (m : ℚ))) *
              (((k * m).factorial : ℚ) * (stirling2 n (k * m) : ℚ)) := by
            rw [hceq]
        _ = ((-1 : ℚ) ^ (m + 1)) * (c n (k * m) : ℚ) := by
            rw [hfac]
            simp only [c, Nat.cast_mul]
            field_simp [hkm_ne]
    rw [Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun m hm => hterm k hk m hm))]
    have hzero : ∀ k ∈ Finset.Icc 1 n, ∀ m ∈ Finset.Icc 1 n, n < k * m →
        ((-1 : ℚ) ^ (m + 1)) * (c n (k * m) : ℚ) = 0 := by
      intro k _ m _ hlt
      simp [c, stirling2_eq_zero_of_lt hlt]
    have hbi : ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n,
        ((-1 : ℚ) ^ (m + 1)) * (c n (k * m) : ℚ) =
        ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ d.divisors, ((-1 : ℚ) ^ (m + 1)) * (c n d : ℚ) := by
      rw [← Finset.sum_product']
      let S1 := ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 * p.2 ≤ n))
      have hfilt : ∑ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n,
          ((-1 : ℚ) ^ (p.2 + 1)) * (c n (p.1 * p.2) : ℚ) =
          ∑ p ∈ S1, ((-1 : ℚ) ^ (p.2 + 1)) * (c n (p.1 * p.2) : ℚ) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hp'
        simp only [Finset.mem_filter, not_and, not_le] at hp'
        have hp1 := (Finset.mem_product.mp hp).1
        have hp2 := (Finset.mem_product.mp hp).2
        exact hzero p.1 hp1 p.2 hp2 (hp' hp)
      rw [hfilt]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩, ⟨p.1, mul_comm _ _⟩,
          Nat.ne_of_gt (Nat.mul_pos hp.1.1.1 hp.1.2.1)⟩
      · intro p1 hp1 p2 hp2 h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        obtain ⟨hprod, hm⟩ := h
        simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
        have hmpos : 0 < p2.2 := hp2.1.2.1
        have hk : p1.1 = p2.1 :=
          Nat.eq_of_mul_eq_mul_right hmpos (by rw [hm] at hprod; exact hprod)
        exact Prod.ext hk hm
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
        obtain ⟨⟨hd1, hdn⟩, ⟨k, hk⟩, hd0⟩ := hx
        have hm1 : 1 ≤ x.2 := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
        have hkn : k ≤ n := le_trans (Nat.le_mul_of_pos_right k hm1) (by rw [mul_comm, ← hk]; exact hdn)
        have hmn : x.2 ≤ n := le_trans (Nat.le_mul_of_pos_left x.2 hk1) (by rw [mul_comm, ← hk]; exact hdn)
        refine ⟨(k, x.2), ?_, ?_⟩
        · simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨hk1, hkn⟩, ⟨hm1, hmn⟩⟩, by rw [mul_comm, ← hk]; exact hdn⟩
        · exact Sigma.ext (by rw [mul_comm, ← hk]) (heq_of_eq rfl)
      · intro p _
        rfl
    rw [hbi]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_mul, mul_comm]
    simp [fDiv]
  rw [hq]
  push_cast
  rfl

/-- Total weight `T1(n) = ∑_{d=1}^n c(n, d)`. -/
noncomputable def T1 (n : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 n, (c n d : ℝ)

/-- Centered partial sum of `fDiv`: `F(x) = ∑_{d=1}^x fDiv(d) - x log 2`. -/
noncomputable def Fsum (x : ℕ) : ℝ :=
  (∑ d ∈ Finset.Icc 1 x, (fDiv d : ℝ)) - (x : ℝ) * Real.log 2

lemma Fsum_zero : Fsum 0 = 0 := by
  simp [Fsum]

lemma Fsum_succ (d : ℕ) : Fsum (d + 1) - Fsum d = (fDiv (d + 1) : ℝ) - Real.log 2 := by
  unfold Fsum
  rw [show Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  push_cast
  ring

lemma abel_summation (n : ℕ) (hn : 1 ≤ n) :
    ((OMA.S_oeis_a330445.a n : ℚ) : ℝ) - Real.log 2 * T1 n =
      (c n n : ℝ) * Fsum n +
        ∑ d ∈ Finset.Icc 1 (n - 1), ((c n d : ℝ) - (c n (d + 1) : ℝ)) * Fsum d := by
  rw [a_eq_sum_c_mul_fDiv n, T1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1 : ∀ d ∈ Finset.Icc 1 n,
      (c n d : ℝ) * (fDiv d : ℝ) - Real.log 2 * (c n d : ℝ) =
      (c n d : ℝ) * (Fsum d - Fsum (d - 1)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd1
    simp only [Nat.add_sub_cancel]
    rw [Fsum_succ]
    ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ d ∈ Finset.Icc 1 n, (c n d : ℝ) * (Fsum d - Fsum (d - 1)) =
      (∑ d ∈ Finset.Icc 1 n, (c n d : ℝ) * Fsum d) -
      (∑ d ∈ Finset.Icc 1 n, (c n d : ℝ) * Fsum (d - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  rw [h2]
  have hsplit1 : ∑ d ∈ Finset.Icc 1 n, (c n d : ℝ) * Fsum d =
      (c n n : ℝ) * Fsum n + ∑ d ∈ Finset.Icc 1 (n - 1), (c n d : ℝ) * Fsum d := by
    have : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp; omega)]
  have hsplit2 : ∑ d ∈ Finset.Icc 1 n, (c n d : ℝ) * Fsum (d - 1) =
      ∑ d ∈ Finset.Icc 1 (n - 1), (c n (d + 1) : ℝ) * Fsum d := by
    have : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Fsum_zero, mul_zero, zero_add]
    refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
    · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_Icc] at hd1 hd2; omega
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      exact ⟨d + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      rw [Nat.sub_add_cancel (by omega)]
  rw [hsplit1, hsplit2]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun d _ => by ring)

/-! ### Part 2: Exact series and asymptotics for `T1(n)` -/

lemma mul_choose_eq (j d : ℕ) :
    j * Nat.choose j d = (d + 1) * Nat.choose j (d + 1) + d * Nat.choose j d := by
  by_cases h : d ≤ j
  · have h1 := Nat.choose_succ_right_eq j d
    -- h1 : j.choose (d + 1) * (d + 1) = j.choose d * (j - d)
    have h2 : j * j.choose d = (j - d) * j.choose d + d * j.choose d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h]
    rw [h2]
    have h3 : (d + 1) * j.choose (d + 1) = (j - d) * j.choose d := by
      rw [mul_comm, h1, mul_comm]
    rw [h3]
  · have hlt : j < d := Nat.lt_of_not_ge h
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma pow_eq_sum_stirling2_choose (r j : ℕ) :
    (j : ℝ) ^ r =
      ∑ d ∈ Finset.range (r + 1), (d.factorial * stirling2 r d : ℝ) * (Nat.choose j d : ℝ) := by
  induction r with
  | zero => simp [stirling2]
  | succ r ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hterm : ∀ d ∈ Finset.range (r + 1),
        (j : ℝ) * ((d.factorial * stirling2 r d : ℝ) * (Nat.choose j d : ℝ)) =
        ((d + 1).factorial * stirling2 r d : ℝ) * (Nat.choose j (d + 1) : ℝ) +
          (d.factorial * (d * stirling2 r d) : ℝ) * (Nat.choose j d : ℝ) := by
      intro d _
      have hmc : (j : ℝ) * (Nat.choose j d : ℝ) =
          ((d + 1 : ℕ) : ℝ) * (Nat.choose j (d + 1) : ℝ) + (d : ℝ) * (Nat.choose j d : ℝ) := by
        exact_mod_cast mul_choose_eq j d
      rw [show (j : ℝ) * ((d.factorial * stirling2 r d : ℝ) * (Nat.choose j d : ℝ)) =
          (d.factorial * stirling2 r d : ℝ) * ((j : ℝ) * (Nat.choose j d : ℝ)) by ring]
      rw [hmc, Nat.factorial_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Reindex first sum to range (r + 2)
    have hs1 : ∑ d ∈ Finset.range (r + 1),
        ((d + 1).factorial * stirling2 r d : ℝ) * (Nat.choose j (d + 1) : ℝ) =
        ∑ d ∈ Finset.range (r + 2),
          (d.factorial * (if d = 0 then 0 else stirling2 r (d - 1)) : ℝ) * (Nat.choose j d : ℝ) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel, Nat.cast_zero]
    have hs2 : ∑ d ∈ Finset.range (r + 1),
        (d.factorial * (d * stirling2 r d) : ℝ) * (Nat.choose j d : ℝ) =
        ∑ d ∈ Finset.range (r + 2),
          (d.factorial * (d * stirling2 r d) : ℝ) * (Nat.choose j d : ℝ) := by
      symm
      rw [Finset.sum_range_succ, stirling2_eq_zero_of_lt (Nat.lt_succ_self r)]
      simp
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    cases d with
    | zero => simp [stirling2]
    | succ d =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        stirling2]
      push_cast
      ring

lemma summable_choose_div_two_pow (d : ℕ) :
    Summable (fun j : ℕ => (Nat.choose j d : ℝ) / (2 : ℝ) ^ j) := by
  have hdom : Summable (fun j : ℕ => ((j : ℝ) ^ d + 1) * (1 / 2 : ℝ) ^ j) := by
    have h1 : Summable (fun j : ℕ => (j : ℝ) ^ d * (1 / 2 : ℝ) ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)
    have h2 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [add_mul] using h1.add h2
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hdom
  rw [div_eq_mul_inv, ← inv_pow, one_div]
  gcongr
  have hle : Nat.choose j d ≤ j ^ d + 1 := by
    cases d with
    | zero => simp
    | succ d =>
      have : Nat.choose j (d + 1) ≤ j ^ (d + 1) := by
        calc Nat.choose j (d + 1) ≤ j.descFactorial (d + 1) := by
              rw [Nat.choose_eq_descFactorial_div_factorial]
              exact Nat.div_le_self _ _
          _ ≤ j ^ (d + 1) := Nat.descFactorial_le_pow j (d + 1)
      omega
  exact_mod_cast hle

lemma tsum_choose_div_two_pow (d : ℕ) :
    ∑' j : ℕ, (Nat.choose j d : ℝ) / (2 : ℝ) ^ j = 2 := by
  induction d with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_div, ← inv_pow]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  | succ d ih =>
    have hsum1 := summable_choose_div_two_pow (d + 1)
    have hsum0 := summable_choose_div_two_pow d
    have hshift := hsum1.tsum_eq_zero_add
    simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_div, zero_add] at hshift
    have hstep : ∀ j : ℕ, (Nat.choose (j + 1) (d + 1) : ℝ) / (2 : ℝ) ^ (j + 1) =
        (1 / 2 : ℝ) * ((Nat.choose j (d + 1) : ℝ) / (2 : ℝ) ^ j +
          (Nat.choose j d : ℝ) / (2 : ℝ) ^ j) := by
      intro j
      rw [Nat.choose_succ_succ, pow_succ]
      push_cast
      ring
    simp_rw [hstep] at hshift
    rw [tsum_mul_left, hsum1.tsum_add hsum0, ih] at hshift
    linarith

lemma T1_eq_two_mul_bell (r : ℕ) (hr : 1 ≤ r) :
    T1 (r + 1) = 2 * ∑ d ∈ Finset.Icc 1 r, (d.factorial * stirling2 r d : ℝ) := by
  unfold T1
  have hterm : ∀ d ∈ Finset.Icc 1 (r + 1),
      (c (r + 1) d : ℝ) =
      (d.factorial * stirling2 r d : ℝ) + ((d - 1).factorial * stirling2 r (d - 1) : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd1
    simp only [c, Nat.add_sub_cancel, stirling2, Nat.factorial_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hs1 : ∑ d ∈ Finset.Icc 1 (r + 1), (d.factorial * stirling2 r d : ℝ) =
      ∑ d ∈ Finset.Icc 1 r, (d.factorial * stirling2 r d : ℝ) := by
    have : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
    simp [stirling2_eq_zero_of_lt (Nat.lt_succ_self r)]
  have hs2 : ∑ d ∈ Finset.Icc 1 (r + 1), ((d - 1).factorial * stirling2 r (d - 1) : ℝ) =
      ∑ d ∈ Finset.Icc 1 r, (d.factorial * stirling2 r d : ℝ) := by
    have : Finset.Icc 1 (r + 1) = insert 1 (Finset.Icc 2 (r + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp)]
    have hs0 : stirling2 r 0 = 0 := by
      cases r with
      | zero => omega
      | succ m => rfl
    simp only [Nat.sub_self, hs0, Nat.cast_zero, mul_zero, zero_add]
    refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
    · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_Icc] at hd1 hd2; omega
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      exact ⟨d + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro d _; rfl
  rw [hs1, hs2]
  ring

lemma T1_eq_tsum (n : ℕ) (hn : 2 ≤ n) :
    T1 n = ∑' j : ℕ, (j : ℝ) ^ (n - 1) / (2 : ℝ) ^ j := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  simp only [Nat.add_sub_cancel]
  rw [T1_eq_two_mul_bell r hr]
  have hterm : ∀ j : ℕ, (j : ℝ) ^ r / (2 : ℝ) ^ j =
      ∑ d ∈ Finset.range (r + 1),
        (d.factorial * stirling2 r d : ℝ) * ((Nat.choose j d : ℝ) / (2 : ℝ) ^ j) := by
    intro j
    rw [pow_eq_sum_stirling2_choose r j, Finset.sum_div]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun d _ => (summable_choose_div_two_pow d).mul_left _)]
  simp_rw [tsum_mul_left, tsum_choose_div_two_pow]
  rw [Finset.sum_range_succ']
  have hs0 : stirling2 r 0 = 0 := by cases r with | zero => omega | succ m => rfl
  simp only [hs0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  symm
  refine Finset.sum_bij (fun d _ => d + 1) ?_ ?_ ?_ ?_
  · intro d hd; simp only [Finset.mem_range, Finset.mem_Icc] at hd ⊢; omega
  · intro d1 _ d2 _ h; omega
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    exact ⟨d - 1, by simp only [Finset.mem_range]; omega, by omega⟩
  · intro d _; rfl

/-- Gamma integral `∫_0^∞ t^r * exp(-t * log 2) dt = r! / (log 2)^(r + 1)`. -/
lemma integral_pow_mul_exp_neg_log2 (r : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-t * Real.log 2) =
      (r.factorial : ℝ) / (Real.log 2) ^ (r + 1) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : ∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-t * Real.log 2) =
      (Real.log 2)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
        ((Real.log 2)⁻¹ * u) ^ r * Real.exp (-u) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => ((Real.log 2)⁻¹ * u) ^ r * Real.exp (-u)) 0 hlog2
    simp only [mul_zero, smul_eq_mul] at h
    rw [← h]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    have h1 : (Real.log 2)⁻¹ * (Real.log 2 * t) = t := by field_simp
    rw [h1, mul_comm (Real.log 2) t, neg_mul]
  rw [hsub]
  have hpull : ∫ u in Set.Ioi (0 : ℝ), ((Real.log 2)⁻¹ * u) ^ r * Real.exp (-u) =
      (Real.log 2)⁻¹ ^ r * ∫ u in Set.Ioi (0 : ℝ), u ^ r * Real.exp (-u) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    rw [mul_pow]; ring
  rw [hpull]
  have hgamma : ∫ u in Set.Ioi (0 : ℝ), u ^ r * Real.exp (-u) = (r.factorial : ℝ) := by
    have hG := Real.Gamma_nat_eq_factorial r
    rw [Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (r : ℝ) + 1)] at hG
    rw [← hG]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := hu
    rw [show ((r : ℝ) + 1) - 1 = (r : ℝ) by ring, Real.rpow_natCast, mul_comm]
  rw [hgamma, inv_pow, pow_succ']
  field_simp

/-- Unimodal sum-integral comparison on `[0, ∞)`. -/
lemma abs_tsum_sub_integral_le_of_unimodal {g : ℝ → ℝ} {t0 : ℝ} (ht0 : 0 ≤ t0)
    (hcont : ContinuousOn g (Set.Ici 0))
    (hnonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hmono : MonotoneOn g (Set.Icc 0 t0))
    (hanti : AntitoneOn g (Set.Ici t0))
    (hint : IntegrableOn g (Set.Ioi 0))
    (hsum : Summable (fun j : ℕ => g j)) :
    |∑' j : ℕ, g j - ∫ t in Set.Ioi (0 : ℝ), g t| ≤ 2 * g t0 := by
  have hle_max : ∀ t ≥ 0, g t ≤ g t0 := by
    intro t ht
    by_cases h : t ≤ t0
    · exact hmono ⟨ht, h⟩ ⟨ht0, le_rfl⟩ h
    · exact hanti (le_refl t0) (le_of_not_ge h) (le_of_not_ge h)
  let K : ℕ := Nat.floor t0
  have hK_le : (K : ℝ) ≤ t0 := Nat.floor_le ht0
  have hlt_K1 : t0 < (K : ℝ) + 1 := Nat.lt_floor_add_one t0
  have h_int_nonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 ≤ ∫ t in a..b, g t := by
    intro a b ha hab
    exact intervalIntegral.integral_nonneg hab (fun t ht => hnonneg t (le_trans ha ht.1))
  have h_int_le : ∀ j : ℕ, j < K → g j ≤ ∫ t in (j : ℝ)..((j : ℝ) + 1), g t ∧
      ∫ t in (j : ℝ)..((j : ℝ) + 1), g t ≤ g ((j : ℝ) + 1) := by
    intro j hj
    have hj1 : (j : ℝ) + 1 ≤ t0 := le_trans (by exact_mod_cast hj) hK_le
    have hci : IntervalIntegrable g volume (j : ℝ) ((j : ℝ) + 1) :=
      (hcont.mono (fun t ht => by
        simp only [Set.uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1), Set.mem_Icc] at ht
        exact le_trans (Nat.cast_nonneg j) ht.1)).intervalIntegrable
    constructor
    · calc g j = ∫ _ in (j : ℝ)..((j : ℝ) + 1), g j := by simp
        _ ≤ ∫ t in (j : ℝ)..((j : ℝ) + 1), g t := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hci ?_
            intro t ht
            exact hmono ⟨Nat.cast_nonneg j, by linarith⟩
              ⟨le_trans (Nat.cast_nonneg j) ht.1, le_trans ht.2 hj1⟩ ht.1
    · calc ∫ t in (j : ℝ)..((j : ℝ) + 1), g t
          ≤ ∫ _ in (j : ℝ)..((j : ℝ) + 1), g ((j : ℝ) + 1) := by
            refine intervalIntegral.integral_mono_on (by linarith) hci intervalIntegrable_const ?_
            intro t ht
            exact hmono ⟨le_trans (Nat.cast_nonneg j) ht.1, le_trans ht.2 hj1⟩
              ⟨by positivity, hj1⟩ ht.2
        _ = g ((j : ℝ) + 1) := by simp
  have h_int_ge : ∀ j : ℕ, K + 1 ≤ j → g ((j : ℝ) + 1) ≤ ∫ t in (j : ℝ)..((j : ℝ) + 1), g t ∧
      ∫ t in (j : ℝ)..((j : ℝ) + 1), g t ≤ g j := by
    intro j hj
    have hj0 : t0 ≤ (j : ℝ) := le_trans (le_of_lt hlt_K1) (by exact_mod_cast hj)
    have hci : IntervalIntegrable g volume (j : ℝ) ((j : ℝ) + 1) :=
      (hcont.mono (fun t ht => by
        simp only [Set.uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1), Set.mem_Icc] at ht
        exact le_trans (Nat.cast_nonneg j) ht.1)).intervalIntegrable
    constructor
    · calc g ((j : ℝ) + 1) = ∫ _ in (j : ℝ)..((j : ℝ) + 1), g ((j : ℝ) + 1) := by simp
        _ ≤ ∫ t in (j : ℝ)..((j : ℝ) + 1), g t := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hci ?_
            intro t ht
            exact hanti (le_trans hj0 ht.1) (le_trans hj0 (by linarith)) ht.2
    · calc ∫ t in (j : ℝ)..((j : ℝ) + 1), g t
          ≤ ∫ _ in (j : ℝ)..((j : ℝ) + 1), g j := by
            refine intervalIntegral.integral_mono_on (by linarith) hci intervalIntegrable_const ?_
            intro t ht
            exact hanti hj0 (le_trans hj0 ht.1) ht.1
        _ = g j := by simp
  have h_int_K : ∫ t in (K : ℝ)..((K : ℝ) + 1), g t ≤ g t0 := by
    have hci : IntervalIntegrable g volume (K : ℝ) ((K : ℝ) + 1) :=
      (hcont.mono (fun t ht => by
        simp only [Set.uIcc_of_le (by linarith : (K : ℝ) ≤ (K : ℝ) + 1), Set.mem_Icc] at ht
        exact le_trans (Nat.cast_nonneg K) ht.1)).intervalIntegrable
    calc ∫ t in (K : ℝ)..((K : ℝ) + 1), g t
        ≤ ∫ _ in (K : ℝ)..((K : ℝ) + 1), g t0 := by
          refine intervalIntegral.integral_mono_on (by linarith) hci intervalIntegrable_const ?_
          intro t ht
          exact hle_max t (le_trans (Nat.cast_nonneg K) ht.1)
      _ = g t0 := by simp
  have h_sum_int : ∀ N : ℕ, ∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t =
      ∫ t in (0 : ℝ)..(N : ℝ), g t := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      have hci1 : IntervalIntegrable g volume (0 : ℝ) (N : ℝ) :=
        (hcont.mono (fun t ht => by
          simp only [Set.uIcc_of_le (Nat.cast_nonneg N), Set.mem_Icc] at ht; exact ht.1)).intervalIntegrable
      have hci2 : IntervalIntegrable g volume (N : ℝ) ((N : ℝ) + 1) :=
        (hcont.mono (fun t ht => by
          simp only [Set.uIcc_of_le (by linarith : (N : ℝ) ≤ (N : ℝ) + 1), Set.mem_Icc] at ht
          exact le_trans (Nat.cast_nonneg N) ht.1)).intervalIntegrable
      exact intervalIntegral.integral_add_adjacent_intervals hci1 hci2
  -- Finite upper and lower bounds for N ≥ K + 2
  have hupper : ∀ N : ℕ, K + 2 ≤ N →
      ∑ j ∈ Finset.range N, g j ≤ (∫ t in (0 : ℝ)..(N : ℝ), g t) + 2 * g t0 := by
    intro N hN
    rw [← h_sum_int N]
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range N, f j =
        (∑ j ∈ Finset.range K, f j) + f K + f (K + 1) +
        ∑ j ∈ Finset.Ico (K + 2) N, f j := by
      intro f
      have h1 : Finset.range N = Finset.range (K + 2) ∪ Finset.Ico (K + 2) N := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (by rw [Finset.disjoint_left]; intro j hj; simp at hj ⊢; omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hsplit (fun j => g j)]
    have h1 : ∑ j ∈ Finset.range K, g j ≤
        ∑ j ∈ Finset.range K, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t :=
      Finset.sum_le_sum (fun j hj => (h_int_le j (Finset.mem_range.mp hj)).1)
    have h2 : ∑ j ∈ Finset.Ico (K + 2) N, g j ≤
        ∑ j ∈ Finset.Ico (K + 1) (N - 1), ∫ t in (j : ℝ)..((j : ℝ) + 1), g t := by
      have hre : ∑ j ∈ Finset.Ico (K + 2) N, g j =
          ∑ j ∈ Finset.Ico (K + 1) (N - 1), g ((j : ℝ) + 1) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          congr 1; norm_cast; omega
      rw [hre]
      exact Finset.sum_le_sum (fun j hj => (h_int_ge j (Finset.mem_Ico.mp hj).1).1)
    have hsub_int : (∑ j ∈ Finset.range K, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t) +
        (∑ j ∈ Finset.Ico (K + 1) (N - 1), ∫ t in (j : ℝ)..((j : ℝ) + 1), g t) ≤
        ∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t := by
      rw [← Finset.sum_union (by rw [Finset.disjoint_left]; intro j hj; simp at hj ⊢; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro j _ _; exact h_int_nonneg j ((j : ℝ) + 1) (Nat.cast_nonneg j) (by linarith)
    have hK0 : g K ≤ g t0 := hle_max K (Nat.cast_nonneg K)
    have hK1 : g ((K + 1 : ℕ) : ℝ) ≤ g t0 := hle_max ((K + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    linarith
  have hlower : ∀ N : ℕ, K + 2 ≤ N →
      ∫ t in (0 : ℝ)..(N : ℝ), g t ≤ ∑ j ∈ Finset.range (N + 1), g j + g t0 := by
    intro N hN
    rw [← h_sum_int N]
    have hsplit : ∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t =
        (∑ j ∈ Finset.range K, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t) +
        (∫ t in (K : ℝ)..((K : ℝ) + 1), g t) +
        (∑ j ∈ Finset.Ico (K + 1) N, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t) := by
      have h1 : Finset.range N = Finset.range (K + 1) ∪ Finset.Ico (K + 1) N := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (by rw [Finset.disjoint_left]; intro j hj; simp at hj ⊢; omega)]
      rw [Finset.sum_range_succ]
    rw [hsplit]
    have h1 : ∑ j ∈ Finset.range K, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t ≤
        ∑ j ∈ Finset.Ico 1 (K + 1), g j := by
      have hre : ∑ j ∈ Finset.Ico 1 (K + 1), g j =
          ∑ j ∈ Finset.range K, g ((j : ℝ) + 1) := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨j + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          congr 1; norm_cast; omega
      rw [hre]
      exact Finset.sum_le_sum (fun j hj => (h_int_le j (Finset.mem_range.mp hj)).2)
    have h2 : ∑ j ∈ Finset.Ico (K + 1) N, ∫ t in (j : ℝ)..((j : ℝ) + 1), g t ≤
        ∑ j ∈ Finset.Ico (K + 1) N, g j :=
      Finset.sum_le_sum (fun j hj => (h_int_ge j (Finset.mem_Ico.mp hj).1).2)
    have hsub_sum : (∑ j ∈ Finset.Ico 1 (K + 1), g j) +
        (∑ j ∈ Finset.Ico (K + 1) N, g j) ≤ ∑ j ∈ Finset.range (N + 1), g j := by
      rw [← Finset.sum_union (by rw [Finset.disjoint_left]; intro j hj; simp at hj ⊢; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
      · intro j _ _; exact hnonneg j (Nat.cast_nonneg j)
    linarith
  -- Pass to the limit N → ∞
  have hlim_sum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, g j) atTop (nhds (∑' j : ℕ, g j)) :=
    hsum.hasSum.tendsto_sum_nat
  have hlim_sum1 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1), g j) atTop
      (nhds (∑' j : ℕ, g j)) :=
    hlim_sum.comp (tendsto_add_atTop_nat 1)
  have hlim_int : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..(N : ℝ), g t) atTop
      (nhds (∫ t in Set.Ioi (0 : ℝ), g t)) := by
    have h := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint
      tendsto_natCast_atTop_atTop
    exact h
  have h_le1 : ∑' j : ℕ, g j ≤ (∫ t in Set.Ioi (0 : ℝ), g t) + 2 * g t0 :=
    le_of_tendsto_of_tendsto hlim_sum (hlim_int.add_const _)
      (eventually_atTop.mpr ⟨K + 2, hupper⟩)
  have h_le2 : ∫ t in Set.Ioi (0 : ℝ), g t ≤ ∑' j : ℕ, g j + g t0 :=
    le_of_tendsto_of_tendsto hlim_int (hlim_sum1.add_const _)
      (eventually_atTop.mpr ⟨K + 2, hlower⟩)
  have hgt0 : 0 ≤ g t0 := hnonneg t0 ht0
  rw [abs_le]
  constructor <;> linarith

/-- Elementary Stirling lower bound: `r! ≥ (r / e)^r * √r` for all `r ≥ 1`. -/
lemma factorial_ge_pow_div_exp_mul_sqrt (r : ℕ) (hr : 1 ≤ r) :
    ((r : ℝ) / Real.exp 1) ^ r * Real.sqrt r ≤ (r.factorial : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  -- Prove by taking logs: ∑_{k=1}^r log k ≥ ∫_{1/2}^{r+1/2} log t dt
  have hlog_step : ∀ k : ℕ, 1 ≤ k →
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), Real.log t ≤ Real.log k := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hci : IntervalIntegrable Real.log volume ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine Real.continuousOn_log.mono (fun t ht => ?_)
      simp only [Set.uIcc_of_le (by linarith : (k : ℝ) - 1 / 2 ≤ (k : ℝ) + 1 / 2),
        Set.mem_Icc] at ht
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact ne_of_gt (by linarith)
    have hci_lin : IntervalIntegrable (fun t : ℝ => Real.log k + (t - k) / k) volume
        ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    calc ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), Real.log t
        ≤ ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), (Real.log k + (t - k) / k) := by
          refine intervalIntegral.integral_mono_on (by linarith) hci hci_lin (fun t ht => ?_)
          have htpos : 0 < t := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith [ht.1]
          have hle := Real.log_le_sub_one_of_pos (div_pos htpos hkpos)
          rw [Real.log_div (ne_of_gt htpos) (ne_of_gt hkpos)] at hle
          have hdiv : t / (k : ℝ) - 1 = (t - k) / k := by field_simp
          linarith
      _ = Real.log k := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
          simp only [intervalIntegral.integral_const, smul_eq_mul]
          have hlin : ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), (t - (k : ℝ)) / (k : ℝ) = 0 := by
            rw [intervalIntegral.integral_div]
            have hid : IntervalIntegrable (fun t : ℝ => t) volume
                ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) :=
              (by fun_prop : Continuous (fun t : ℝ => t)).intervalIntegrable _ _
            have : ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), (t - (k : ℝ)) = 0 := by
              rw [intervalIntegral.integral_sub hid intervalIntegrable_const]
              simp [integral_id]
              ring
            rw [this, zero_div]
          rw [hlin]
          ring
  have hsum_int : ∫ t in (1 / 2 : ℝ)..((r : ℝ) + 1 / 2), Real.log t ≤
      ∑ k ∈ Finset.Icc 1 r, Real.log k := by
    have htele : ∫ t in (1 / 2 : ℝ)..((r : ℝ) + 1 / 2), Real.log t =
        ∑ k ∈ Finset.Icc 1 r, ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), Real.log t := by
      clear hlog_step hr hrpos
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), add_comm, ← ih]
        have hci1 : IntervalIntegrable Real.log volume (1 / 2 : ℝ) ((r : ℝ) + 1 / 2) := by
          refine ContinuousOn.intervalIntegrable (Real.continuousOn_log.mono (fun t ht => ?_))
          simp only [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) r] :
            (1 / 2 : ℝ) ≤ (r : ℝ) + 1 / 2), Set.mem_Icc] at ht
          exact ne_of_gt (by linarith)
        have hci2 : IntervalIntegrable Real.log volume ((r : ℝ) + 1 / 2) (((r + 1 : ℕ) : ℝ) + 1 / 2) := by
          refine ContinuousOn.intervalIntegrable (Real.continuousOn_log.mono (fun t ht => ?_))
          simp only [Nat.cast_succ] at ht
          simp only [Set.uIcc_of_le (by linarith : (r : ℝ) + 1 / 2 ≤ (r : ℝ) + 1 + 1 / 2),
            Set.mem_Icc] at ht
          exact ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) r])
        have heq : ((r + 1 : ℕ) : ℝ) - 1 / 2 = (r : ℝ) + 1 / 2 := by push_cast; ring
        rw [heq]
        have h12 := intervalIntegral.integral_add_adjacent_intervals hci1 hci2
        rw [add_comm (1 / 2 : ℝ) ((r + 1 : ℕ) : ℝ)]
        linarith
    rw [htele]
    exact Finset.sum_le_sum (fun k hk => hlog_step k (Finset.mem_Icc.mp hk).1)
  have hint_eval : ∫ t in (1 / 2 : ℝ)..((r : ℝ) + 1 / 2), Real.log t =
      ((r : ℝ) + 1 / 2) * Real.log ((r : ℝ) + 1 / 2) - (r : ℝ) + (1 / 2) * Real.log 2 := by
    rw [integral_log]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hlog_fac : ∑ k ∈ Finset.Icc 1 r, Real.log k = Real.log (r.factorial : ℝ) := by
    clear hsum_int hlog_step hint_eval hr hrpos
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
  have hlog_ge : ((r : ℝ) + 1 / 2) * Real.log r - (r : ℝ) ≤ Real.log (r.factorial : ℝ) := by
    rw [← hlog_fac]
    have h1 : Real.log r ≤ Real.log ((r : ℝ) + 1 / 2) :=
      Real.log_le_log hrpos (by linarith)
    have h2 : (0 : ℝ) ≤ (1 / 2) * Real.log 2 := by
      have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have h3 : ((r : ℝ) + 1 / 2) * Real.log r ≤ ((r : ℝ) + 1 / 2) * Real.log ((r : ℝ) + 1 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [hsum_int, hint_eval]
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log (by positivity)] at hexp
  have hlhs : Real.exp (((r : ℝ) + 1 / 2) * Real.log r - (r : ℝ)) =
      ((r : ℝ) / Real.exp 1) ^ r * Real.sqrt r := by
    rw [Real.exp_sub, add_mul, Real.exp_add, mul_comm (r : ℝ) (Real.log r),
      mul_comm (1 / 2 : ℝ) (Real.log r), ← Real.rpow_def_of_pos hrpos,
      ← Real.rpow_def_of_pos hrpos, Real.rpow_natCast, Real.sqrt_eq_rpow, div_pow,
      ← Real.exp_nat_mul, mul_one]
    ring
  rw [← hlhs]
  exact hexp

/-- Quantitative asymptotics for `T1(n)`: `|T1 n - (n-1)! / (log 2)^n| ≤ 2 * (n-1)! / ((log 2)^n * √(n-1))`
for `n ≥ 2`. -/
lemma abs_T1_sub_asymp_le (n : ℕ) (hn : 2 ≤ n) :
    |T1 n - ((n - 1).factorial : ℝ) / (Real.log 2) ^ n| ≤
      2 * ((n - 1).factorial : ℝ) / ((Real.log 2) ^ (n - 1) * Real.sqrt (n - 1)) := by
  set r := n - 1 with hr_def
  have hr : 1 ≤ r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let g : ℝ → ℝ := fun t => t ^ r * Real.exp (-t * Real.log 2)
  have hg_nat : ∀ j : ℕ, g j = (j : ℝ) ^ r / (2 : ℝ) ^ j := by
    intro j
    dsimp [g]
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      div_eq_mul_inv]
  have hT1 : T1 n = ∑' j : ℕ, g j := by
    rw [T1_eq_tsum n hn]
    congr 1; ext j; exact (hg_nat j).symm
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), g t = (r.factorial : ℝ) / (Real.log 2) ^ n := by
    rw [show n = r + 1 by omega]
    exact integral_pow_mul_exp_neg_log2 r
  set t0 : ℝ := (r : ℝ) / Real.log 2
  have ht0 : 0 ≤ t0 := by positivity
  have hcont : ContinuousOn g (Set.Ici 0) := (by fun_prop : Continuous g).continuousOn
  have hnonneg : ∀ t ≥ 0, 0 ≤ g t := fun t ht => by dsimp [g]; positivity
  have hderiv : ∀ t : ℝ, HasDerivAt g
      (t ^ (r - 1) * Real.exp (-t * Real.log 2) * ((r : ℝ) - t * Real.log 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ r) ((r : ℝ) * t ^ (r - 1)) t := by
      simpa using hasDerivAt_pow r t
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x * Real.log 2))
        (Real.exp (-t * Real.log 2) * (-Real.log 2)) t := by
      have := (hasDerivAt_id t).neg.mul_const (Real.log 2)
      simpa using this.exp
    refine (h1.mul h2).congr_deriv ?_
    have hpow : t ^ r = t ^ (r - 1) * t := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hpow]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 t0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
      (hcont.mono (fun t ht => ht.1))
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have h1 : 0 ≤ (r : ℝ) - t * Real.log 2 := by
      have : t ≤ (r : ℝ) / Real.log 2 := le_of_lt ht.2
      have := (le_div_iff₀ hlog2).mp this
      linarith
    have h2 : 0 ≤ t ^ (r - 1) := pow_nonneg (le_of_lt ht.1) _
    positivity
  have hanti : AntitoneOn g (Set.Ici t0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t0)
      (hcont.mono (fun t ht => le_trans ht0 ht))
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have h1 : (r : ℝ) - t * Real.log 2 ≤ 0 := by
      have : (r : ℝ) / Real.log 2 ≤ t := le_of_lt ht
      have := (div_le_iff₀ hlog2).mp this
      linarith
    have h2 : 0 ≤ t ^ (r - 1) * Real.exp (-t * Real.log 2) := by
      have ht0' : 0 ≤ t := le_trans ht0 (le_of_lt ht)
      positivity
    exact mul_nonpos_of_nonneg_of_nonpos h2 h1
  have hint : IntegrableOn g (Set.Ioi 0) := by
    have hG := Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (r : ℝ) + 1)
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ ((r : ℝ) + 1 - 1)) 0 hlog2).mpr (by simpa using hG)
    have hscaled : IntegrableOn
        (fun t : ℝ => ((Real.log 2) ^ r)⁻¹ * (Real.exp (-(Real.log 2 * t)) *
          (Real.log 2 * t) ^ ((r : ℝ) + 1 - 1))) (Set.Ioi 0) := hcomp.const_mul _
    refine hscaled.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [g]
    rw [show ((r : ℝ) + 1) - 1 = (r : ℝ) by ring, Real.rpow_natCast, mul_pow,
      mul_comm (Real.log 2) t, neg_mul]
    field_simp
  have hsum : Summable (fun j : ℕ => g j) := by
    have h1 : Summable (fun j : ℕ => (j : ℝ) ^ r * (1 / 2 : ℝ) ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one r (by norm_num)
    refine h1.congr (fun j => ?_)
    rw [hg_nat, one_div, inv_pow, div_eq_mul_inv]
  have hbound := abs_tsum_sub_integral_le_of_unimodal ht0 hcont hnonneg hmono hanti hint hsum
  rw [← hT1, hint_eq] at hbound
  refine le_trans hbound ?_
  have hgt0 : g t0 = ((r : ℝ) / Real.exp 1) ^ r / (Real.log 2) ^ r := by
    dsimp [g, t0]
    rw [div_pow, div_pow, ← Real.exp_nat_mul, mul_one,
      show -((r : ℝ) / Real.log 2) * Real.log 2 = -(r : ℝ) by field_simp, Real.exp_neg]
    ring
  rw [hgt0]
  have hfac := factorial_ge_pow_div_exp_mul_sqrt r hr
  have hsqrt : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have h1 : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) / Real.sqrt r := by
    rw [le_div_iff₀ hsqrt]
    exact hfac
  have h2 : 2 * (((r : ℝ) / Real.exp 1) ^ r / (Real.log 2) ^ r) ≤
      2 * ((r.factorial : ℝ) / Real.sqrt r / (Real.log 2) ^ r) := by
    gcongr
  refine le_trans h2 ?_
  rw [show (r : ℝ) = ((n - 1 : ℕ) : ℝ) from rfl]
  have heq : 2 * ((r.factorial : ℝ) / Real.sqrt r / (Real.log 2) ^ r) =
      2 * (r.factorial : ℝ) / ((Real.log 2) ^ r * Real.sqrt r) := by ring
  rw [heq]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ n)
  rw [← hcast]

/-! ### Part 3: Log-concavity of `c(n, d)` and peak bound `O(T1(n) / √n)` -/

lemma stirling2_pos {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) : 0 < stirling2 n d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [stirling2]
      by_cases h : d = 0
      · subst h
        change 0 < 1 * stirling2 n 1 + stirling2 n 0
        by_cases hn0 : n = 0
        · subst hn0; decide
        · have hpos := ih (by omega : 1 ≤ 1) (by omega : 1 ≤ n)
          omega
      · have hpos := ih (by omega : 1 ≤ d) (by omega : d ≤ n)
        omega

lemma c_pos {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) : 0 < c n d :=
  Nat.mul_pos (Nat.factorial_pos _) (stirling2_pos hd1 hdn)

lemma c_eq_zero_of_lt {n d : ℕ} (h : n < d) : c n d = 0 := by
  simp [c, stirling2_eq_zero_of_lt h]

lemma c_zero {n : ℕ} (hn : 1 ≤ n) : c n 0 = 0 := by
  cases n with
  | zero => omega
  | succ m => rfl

lemma c_succ_recurrence (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    c (n + 1) d = d * c n d + (d - 1) * c n (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [c, Nat.add_sub_cancel, stirling2]
  cases k with
  | zero =>
    have : stirling2 n 0 = 0 := by cases n with | zero => omega | succ m => rfl
    simp [this]
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]
    ring

/-- Log-concavity of `c(n, d)` in `d`: `c(n, d-1) * c(n, d+1) ≤ c(n, d)^2`. -/
lemma c_log_concave (n : ℕ) (hn : 1 ≤ n) :
    ∀ d : ℕ, 1 ≤ d → c n (d - 1) * c n (d + 1) ≤ c n d ^ 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro d hd
    by_cases hn0 : n = 0
    · subst hn0
      cases d with
      | zero => omega
      | succ d =>
        cases d with
        | zero => simp [c, stirling2]
        | succ d =>
          have h0 : c 1 (d + 1 + 1 + 1) = 0 := c_eq_zero_of_lt (by omega)
          simp [h0]
    · have hn1 : 1 ≤ n := by omega
      have ih1 := ih hn1
      by_cases hd1 : d = 1
      · subst hd1
        simp [c_zero (by omega : 1 ≤ n + 1)]
      · have hd2 : 2 ≤ d := by omega
        -- Work in ℤ for clean algebra
        suffices h : ((c (n + 1) d : ℤ) ^ 2 -
            (c (n + 1) (d - 1) : ℤ) * (c (n + 1) (d + 1) : ℤ)) ≥ 0 by
          have : (c (n + 1) (d - 1) : ℤ) * (c (n + 1) (d + 1) : ℤ) ≤ (c (n + 1) d : ℤ) ^ 2 :=
            by linarith
          exact_mod_cast this
        have hr0 : (c (n + 1) d : ℤ) = (d : ℤ) * c n d + ((d : ℤ) - 1) * c n (d - 1) := by
          have := c_succ_recurrence n d hn1 hd
          have hsub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
          zify at this; rw [hsub] at this; exact this
        have hr_minus : (c (n + 1) (d - 1) : ℤ) =
            ((d : ℤ) - 1) * c n (d - 1) + ((d : ℤ) - 2) * c n (d - 2) := by
          have := c_succ_recurrence n (d - 1) hn1 (by omega)
          have hsub1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
          have hsub2 : ((d - 1 - 1 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
          have hsub3 : d - 1 - 1 = d - 2 := by omega
          zify at this; rw [hsub3] at this; rw [hsub1, show ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 by omega] at this
          exact this
        have hr_plus : (c (n + 1) (d + 1) : ℤ) =
            ((d : ℤ) + 1) * c n (d + 1) + (d : ℤ) * c n d := by
          have := c_succ_recurrence n (d + 1) hn1 (by omega)
          zify at this; exact this
        rw [hr0, hr_minus, hr_plus]
        have hlc1 : (c n (d - 1) : ℤ) * (c n (d + 1) : ℤ) ≤ (c n d : ℤ) ^ 2 := by
          exact_mod_cast ih1 d hd
        have hlc2 : (c n (d - 2) : ℤ) * (c n d : ℤ) ≤ (c n (d - 1) : ℤ) ^ 2 := by
          have := ih1 (d - 1) (by omega)
          rw [show d - 1 - 1 = d - 2 by omega, show d - 1 + 1 = d by omega] at this
          exact_mod_cast this
        have hlc3 : (c n (d - 2) : ℤ) * (c n (d + 1) : ℤ) ≤ (c n d : ℤ) * (c n (d - 1) : ℤ) := by
          by_cases h0 : c n (d - 2) = 0 ∨ c n (d + 1) = 0
          · rcases h0 with h0 | h0
            · simp [h0]; positivity
            · simp [h0]; positivity
          · have h01 : c n (d - 2) ≠ 0 := fun h => h0 (Or.inl h)
            have h02 : c n (d + 1) ≠ 0 := fun h => h0 (Or.inr h)
            have hlt1 : d + 1 ≤ n := by
              by_contra hgt
              exact h02 (c_eq_zero_of_lt (by omega))
            have hpos_d : 0 < (c n d : ℤ) := by exact_mod_cast c_pos (by omega) (by omega)
            have hpos_dm1 : 0 < (c n (d - 1) : ℤ) := by exact_mod_cast c_pos (by omega) (by omega)
            have hmul : ((c n d : ℤ) * (c n (d - 1) : ℤ)) *
                ((c n (d - 2) : ℤ) * (c n (d + 1) : ℤ)) ≤
                ((c n d : ℤ) * (c n (d - 1) : ℤ)) *
                ((c n d : ℤ) * (c n (d - 1) : ℤ)) := by
              have h1 := mul_le_mul hlc1 hlc2 (by positivity) (by positivity)
              linarith
            exact le_of_mul_le_mul_left hmul (mul_pos hpos_d hpos_dm1)
        have hd_ge2 : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd2
        have h_b1 : 0 ≤ (d : ℤ) ^ 2 * (c n d : ℤ) ^ 2 -
            ((d : ℤ) ^ 2 - 1) * ((c n (d - 1) : ℤ) * (c n (d + 1) : ℤ)) := by
          nlinarith [sq_nonneg (c n d : ℤ)]
        have h_b2 : 0 ≤ ((d : ℤ) - 1) ^ 2 * (c n (d - 1) : ℤ) ^ 2 -
            (d : ℤ) * ((d : ℤ) - 2) * ((c n (d - 2) : ℤ) * (c n d : ℤ)) := by
          nlinarith [sq_nonneg (c n (d - 1) : ℤ)]
        have h_b3 : 0 ≤ (d : ℤ) * ((d : ℤ) - 1) * ((c n d : ℤ) * (c n (d - 1) : ℤ)) -
            ((d : ℤ) - 2) * ((d : ℤ) + 1) * ((c n (d - 2) : ℤ) * (c n (d + 1) : ℤ)) := by
          have hpos_prod : 0 ≤ (c n d : ℤ) * (c n (d - 1) : ℤ) := by positivity
          have hpos_coeff : 0 ≤ ((d : ℤ) - 2) * ((d : ℤ) + 1) := by nlinarith
          nlinarith
        linarith

lemma sum_Icc_sub_succ (g : ℕ → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ d ∈ Finset.Icc a (b - 1), (g (d + 1) - g d) = g b - g a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero =>
    have hempty : Finset.Icc a (a - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hempty]
  | succ m ih =>
    have hset : Finset.Icc a (a + (m + 1) - 1) = insert (a + m) (Finset.Icc a (a + m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp; omega), ih (by omega)]
    ring

/-- Total variation bound for log-concave `c(n, d)`: bounded by `2 * max_d c(n, d)`. -/
lemma total_variation_c_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ d0 ∈ Finset.Icc 1 n, (∀ d ∈ Finset.Icc 1 n, c n d ≤ c n d0) ∧
      (c n n : ℝ) + ∑ d ∈ Finset.Icc 1 (n - 1), |(c n d : ℝ) - (c n (d + 1) : ℝ)| ≤
        2 * (c n d0 : ℝ) := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨d0, hd0_mem, hd0_max⟩ := Finset.exists_max_image (Finset.Icc 1 n) (c n) hne
  have hd0_1 : 1 ≤ d0 := (Finset.mem_Icc.mp hd0_mem).1
  have hd0_n : d0 ≤ n := (Finset.mem_Icc.mp hd0_mem).2
  have hdec_right : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ n → c n (a + 1) < c n a →
      c n b < c n a := by
    intro a b ha hab hbn hlt
    have hstep : ∀ k : ℕ, a ≤ k → k < n → c n (k + 1) < c n k := by
      intro k hak hkn
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hka : a = k + 1
        · subst hka; exact hlt
        · have hklt := ih (by omega) (by omega)
          have hlc := c_log_concave n hn (k + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hlc
          have hpos : 0 < c n (k + 1) := c_pos (by omega) (by omega)
          nlinarith
    have hstrict : ∀ k : ℕ, a < k → k ≤ n → c n k < c n a := by
      intro k hak hkn
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hka : a = k
        · subst hka; exact hlt
        · exact lt_trans (hstep k (by omega) (by omega)) (ih (by omega) (by omega))
    exact hstrict b hab hbn
  have hmono_left : ∀ d : ℕ, 1 ≤ d → d < d0 → c n d ≤ c n (d + 1) := by
    intro d hd1 hdd0
    by_contra hgt
    have hlt : c n (d + 1) < c n d := by omega
    have hlt_d0 : c n d0 < c n d := hdec_right d d0 hd1 hdd0 hd0_n hlt
    have hle := hd0_max d (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)
    omega
  have hanti_right : ∀ d : ℕ, d0 ≤ d → d < n → c n (d + 1) ≤ c n d := by
    intro d hd0d hdn
    by_contra hgt
    have hlt : c n d < c n (d + 1) := by omega
    have hstep_left : ∀ k : ℕ, 1 ≤ k → k ≤ d → c n k < c n (k + 1) := by
      intro k hk1 hkd
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkd
      induction j generalizing k with
      | zero =>
        have : k = d := by omega
        subst this; exact hlt
      | succ j ih =>
        have hk1_lt := ih (k + 1) (by omega) (by omega) (by omega)
        have hlc := c_log_concave n hn (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hlc
        have hpos : 0 < c n (k + 1) := c_pos (by omega) (by omega)
        nlinarith
    have hstrict_left : ∀ k : ℕ, 1 ≤ k → k ≤ d → c n k < c n (d + 1) := by
      intro k hk1 hkd
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkd
      induction j generalizing k with
      | zero =>
        have : k = d := by omega
        subst this; exact hlt
      | succ j ih =>
        exact lt_trans (hstep_left k hk1 hkd) (ih (k + 1) (by omega) (by omega) (by omega))
    have hlt_d0 : c n d0 < c n (d + 1) := hstrict_left d0 hd0_1 hd0d
    have hle := hd0_max (d + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    omega
  refine ⟨d0, hd0_mem, hd0_max, ?_⟩
  have hsplit : Finset.Icc 1 (n - 1) = Finset.Icc 1 (d0 - 1) ∪ Finset.Icc d0 (n - 1) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro d hd; simp at hd ⊢; omega)]
  have hs1 : ∑ d ∈ Finset.Icc 1 (d0 - 1), |(c n d : ℝ) - (c n (d + 1) : ℝ)| =
      (c n d0 : ℝ) - (c n 1 : ℝ) := by
    have hcongr : ∑ d ∈ Finset.Icc 1 (d0 - 1), |(c n d : ℝ) - (c n (d + 1) : ℝ)| =
        ∑ d ∈ Finset.Icc 1 (d0 - 1), ((c n (d + 1) : ℝ) - (c n d : ℝ)) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_Icc] at hd
      have hle : (c n d : ℝ) ≤ (c n (d + 1) : ℝ) := by exact_mod_cast hmono_left d hd.1 (by omega)
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [hcongr]
    exact sum_Icc_sub_succ (fun d => (c n d : ℝ)) 1 d0 le_rfl hd0_1
  have hs2 : ∑ d ∈ Finset.Icc d0 (n - 1), |(c n d : ℝ) - (c n (d + 1) : ℝ)| =
      (c n d0 : ℝ) - (c n n : ℝ) := by
    have hcongr : ∑ d ∈ Finset.Icc d0 (n - 1), |(c n d : ℝ) - (c n (d + 1) : ℝ)| =
        -(∑ d ∈ Finset.Icc d0 (n - 1), ((c n (d + 1) : ℝ) - (c n d : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_Icc] at hd
      have hle : (c n (d + 1) : ℝ) ≤ (c n d : ℝ) := by exact_mod_cast hanti_right d hd.1 (by omega)
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [hcongr, sum_Icc_sub_succ (fun d => (c n d : ℝ)) d0 n hd0_1 hd0_n]
    ring
  rw [hs1, hs2]
  have hc1 : (0 : ℝ) ≤ (c n 1 : ℝ) := Nat.cast_nonneg _
  linarith

/-- One-sided tail moment bound for a log-concave nonincreasing sequence `q : ℕ → ℝ`
supported on `range (N + 1)` with `q 0 = M > 0` and `∑ q ≤ 1`. -/
lemma log_concave_one_sided_moment {q : ℕ → ℝ} {N : ℕ} {M : ℝ}
    (hM : 0 < M) (hq0 : q 0 = M)
    (hq_nonneg : ∀ k, 0 ≤ q k)
    (hq_supp : ∀ k, N < k → q k = 0)
    (hq_anti : ∀ k, q (k + 1) ≤ q k)
    (hq_lc : ∀ k, 1 ≤ k → q (k - 1) * q (k + 1) ≤ q k ^ 2)
    (hq_sum : ∑ k ∈ Finset.range (N + 1), q k ≤ 1) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * q k ≤ 96 / M ^ 2 := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ q m ≤ M / 2 :=
    ⟨N + 1, by omega, by rw [hq_supp (N + 1) (Nat.lt_succ_self N)]; linarith⟩
  classical
  let m : ℕ := Nat.find hex
  have hm_spec : 1 ≤ m ∧ q m ≤ M / 2 := Nat.find_spec hex
  have hm1 : 1 ≤ m := hm_spec.1
  have hqm : q m ≤ M / 2 := hm_spec.2
  have hm_min : ∀ k : ℕ, k < m → M / 2 < q k := by
    intro k hk
    cases k with
    | zero => rw [hq0]; linarith
    | succ k =>
      have hnot := Nat.find_min hex hk
      by_contra hle
      exact hnot ⟨by omega, le_of_not_gt hle⟩
  have hm_le_N1 : m ≤ N + 1 := Nat.find_min' hex ⟨by omega, by rw [hq_supp (N + 1) (Nat.lt_succ_self N)]; linarith⟩
  -- Lower bound on ∑_{k < m} q k gives m ≤ 2 / M
  have hm_le_div : (m : ℝ) ≤ 2 / M := by
    have hsub : ∑ k ∈ Finset.range m, q k ≤ ∑ k ∈ Finset.range (N + 1), q k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le_N1) (fun k _ _ => hq_nonneg k)
    have hlow : (m : ℝ) * (M / 2) ≤ ∑ k ∈ Finset.range m, q k := by
      calc (m : ℝ) * (M / 2) = ∑ _ ∈ Finset.range m, (M / 2) := by simp
        _ ≤ ∑ k ∈ Finset.range m, q k :=
          Finset.sum_le_sum (fun k hk => le_of_lt (hm_min k (Finset.mem_range.mp hk)))
    have h1 : (m : ℝ) * (M / 2) ≤ 1 := le_trans hlow (le_trans hsub hq_sum)
    rw [le_div_iff₀ hM]
    linarith
  -- Key log-concavity consequence: q (a + 1) * q b ≤ q a * q (b + 1) for b ≤ a
  have hratio : ∀ a b : ℕ, b ≤ a → q (a + 1) * q b ≤ q a * q (b + 1) := by
    intro a b hba
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    induction d with
    | zero => simp [mul_comm]
    | succ d ih =>
      by_cases h0 : q (b + d + 1) = 0
      · have h0' : q (b + d + 2) = 0 := le_antisymm (by rw [← h0]; exact hq_anti _) (hq_nonneg _)
        rw [show b + (d + 1) + 1 = b + d + 2 by omega, h0', zero_mul]
        exact mul_nonneg (hq_nonneg _) (hq_nonneg _)
      · have hpos : 0 < q (b + d + 1) := lt_of_le_of_ne (hq_nonneg _) (Ne.symm h0)
        have hlc1 := hq_lc (b + d + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hlc1
        have hmul : q (b + d + 1) * (q (b + (d + 1) + 1) * q b) ≤
            q (b + d + 1) * (q (b + (d + 1)) * q (b + 1)) := by
          have h1 : q (b + d) * q (b + d + 2) ≤ q (b + d + 1) ^ 2 := hlc1
          have h2 : q (b + d + 1) * q b ≤ q (b + d) * q (b + 1) := ih (by omega)
          have h3 : (q (b + d) * q (b + d + 2)) * q b ≤ q (b + d + 1) ^ 2 * q b :=
            mul_le_mul_of_nonneg_right h1 (hq_nonneg b)
          have h4 : q (b + d + 1) * (q (b + d + 2) * q b) ≤ q (b + d + 1) * (q (b + d + 1) * q (b + 1)) := by
            by_cases hbd0 : q (b + d) = 0
            · have : q (b + d + 1) = 0 := le_antisymm (by rw [← hbd0]; exact hq_anti _) (hq_nonneg _)
              linarith
            · have hbd_pos : 0 < q (b + d) := lt_of_le_of_ne (hq_nonneg _) (Ne.symm hbd0)
              have h5 : q (b + d) * (q (b + d + 1) * (q (b + d + 2) * q b)) ≤
                  q (b + d) * (q (b + d + 1) * (q (b + d + 1) * q (b + 1))) := by
                calc q (b + d) * (q (b + d + 1) * (q (b + d + 2) * q b))
                    = (q (b + d) * q (b + d + 2)) * (q (b + d + 1) * q b) := by ring
                  _ ≤ (q (b + d + 1) ^ 2) * (q (b + d) * q (b + 1)) :=
                      mul_le_mul h1 h2 (mul_nonneg (hq_nonneg _) (hq_nonneg _)) (sq_nonneg _)
                  _ = q (b + d) * (q (b + d + 1) * (q (b + d + 1) * q (b + 1))) := by ring
              exact le_of_mul_le_mul_left h5 hbd_pos
          simpa [show b + (d + 1) = b + d + 1 by omega, show b + (d + 1) + 1 = b + d + 2 by omega] using h4
        exact le_of_mul_le_mul_left hmul hpos
  -- Submultiplicativity: q (a + k) * q 0 ≤ q a * q k
  have hsubmul : ∀ a k : ℕ, q (a + k) * q 0 ≤ q a * q k := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases h0 : q (a + k) = 0
      · have h0' : q (a + k + 1) = 0 := le_antisymm (by rw [← h0]; exact hq_anti _) (hq_nonneg _)
        rw [show a + (k + 1) = a + k + 1 by omega, h0', zero_mul]
        exact mul_nonneg (hq_nonneg _) (hq_nonneg _)
      · have hpos : 0 < q (a + k) := lt_of_le_of_ne (hq_nonneg _) (Ne.symm h0)
        have hr := hratio (a + k) k (by omega)
        by_cases hk0 : q k = 0
        · have : q (a + k) * q 0 = 0 := le_antisymm (by rw [hk0, mul_zero] at ih; exact ih)
            (mul_nonneg (hq_nonneg _) (hq_nonneg _))
          rw [hq0] at this
          have : q (a + k) = 0 := (mul_eq_zero.mp this).resolve_right (ne_of_gt hM)
          exact absurd this h0
        · have hkpos : 0 < q k := lt_of_le_of_ne (hq_nonneg _) (Ne.symm hk0)
          have hmul : (q (a + k) * q k) * (q (a + (k + 1)) * q 0) ≤
              (q (a + k) * q k) * (q a * q (k + 1)) := by
            calc (q (a + k) * q k) * (q (a + (k + 1)) * q 0)
                = (q (a + k + 1) * q k) * (q (a + k) * q 0) := by
                    rw [show a + (k + 1) = a + k + 1 by omega]; ring
              _ ≤ (q (a + k) * q (k + 1)) * (q a * q k) :=
                  mul_le_mul hr ih (mul_nonneg (hq_nonneg _) (hq_nonneg _))
                    (mul_nonneg (hq_nonneg _) (hq_nonneg _))
              _ = (q (a + k) * q k) * (q a * q (k + 1)) := by ring
          exact le_of_mul_le_mul_left hmul (mul_pos hpos hkpos)
  -- Step halving: q (a + m) ≤ q a / 2
  have hhalf : ∀ a : ℕ, q (a + m) ≤ q a / 2 := by
    intro a
    have h1 := hsubmul a m
    rw [hq0] at h1
    have h2 : q (a + m) * M ≤ q a * (M / 2) := le_trans h1 (mul_le_mul_of_nonneg_left hqm (hq_nonneg a))
    nlinarith
  have hgeo : ∀ j : ℕ, q (j * m) ≤ M / (2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp [hq0]
    | succ j ih =>
      rw [show (j + 1) * m = j * m + m by ring]
      calc q (j * m + m) ≤ q (j * m) / 2 := hhalf (j * m)
        _ ≤ (M / (2 : ℝ) ^ j) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = M / (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hanti_le : ∀ a b : ℕ, a ≤ b → q b ≤ q a := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih => exact le_trans (hq_anti (a + d)) (ih (by omega))
  -- Bound the moment by grouping into blocks of size m
  have hblock : ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * q k ≤
      ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range m, ((j * m + r : ℕ) : ℝ) ^ 2 * q (j * m + r) := by
    have h1 : ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * q k ≤
        ∑ k ∈ Finset.range ((N + 1) * m), (k : ℝ) ^ 2 * q k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_mul_of_pos_right (N + 1) hm1))
        (fun k _ _ => mul_nonneg (sq_nonneg _) (hq_nonneg k))
    refine le_trans h1 (le_of_eq ?_)
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun k _ => (k / m, k % m)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk), Nat.mod_lt k hm1⟩
    · intro k1 _ k2 _ h
      simp only [Prod.mk.injEq] at h
      have h1 := Nat.div_add_mod k1 m
      have h2 := Nat.div_add_mod k2 m
      rw [h.1, h.2] at h1
      omega
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      refine ⟨p.1 * m + p.2, ?_, ?_⟩
      · simp only [Finset.mem_range]
        calc p.1 * m + p.2 < p.1 * m + m := Nat.add_lt_add_left hp.2 _
          _ = (p.1 + 1) * m := by ring
          _ ≤ (N + 1) * m := Nat.mul_le_mul_right m hp.1
      · exact Prod.ext
          (by dsimp; rw [add_comm, Nat.add_mul_div_right _ _ hm1, Nat.div_eq_of_lt hp.2, zero_add])
          (by dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2])
    · intro k _
      have hdm : k / m * m + k % m = k := by rw [mul_comm]; exact Nat.div_add_mod k m
      rw [hdm]
  have hinner : ∀ j : ℕ, ∑ r ∈ Finset.range m, ((j * m + r : ℕ) : ℝ) ^ 2 * q (j * m + r) ≤
      (m : ℝ) ^ 3 * M * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := by
    intro j
    calc ∑ r ∈ Finset.range m, ((j * m + r : ℕ) : ℝ) ^ 2 * q (j * m + r)
        ≤ ∑ _ ∈ Finset.range m, (((j : ℝ) + 1) * (m : ℝ)) ^ 2 * (M / (2 : ℝ) ^ j) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          have hrm : r < m := Finset.mem_range.mp hr
          have h1 : ((j * m + r : ℕ) : ℝ) ≤ ((j : ℝ) + 1) * (m : ℝ) := by
            push_cast
            have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hrm
            nlinarith
          have h2 : q (j * m + r) ≤ M / (2 : ℝ) ^ j :=
            le_trans (hanti_le (j * m) (j * m + r) (Nat.le_add_right _ _)) (hgeo j)
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2) h2 (hq_nonneg _) (sq_nonneg _)
      _ = (m : ℝ) ^ 3 * M * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hsum12 : ∑ j ∈ Finset.range (N + 1), (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) ≤ 12 := by
    have hs2 : Summable (fun j : ℕ => (j : ℝ) ^ 2 / (2 : ℝ) ^ j) := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2) (by norm_num)
    have hs1 : Summable (fun j : ℕ => (j : ℝ) / (2 : ℝ) ^ j) := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2) (by norm_num)
    have hs0 : Summable (fun j : ℕ => (1 : ℝ) / (2 : ℝ) ^ j) := by
      simpa [one_div, inv_pow] using
        summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hsum_all : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := by
      have h := (hs2.add (hs1.mul_left 2)).add hs0
      refine h.congr (fun j => by ring)
    have htsum_eq : ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j = 12 := by
      have hdecomp : (fun j : ℕ => ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) =
          (fun j : ℕ => ((j : ℝ) ^ 2 / (2 : ℝ) ^ j + 2 * ((j : ℝ) / (2 : ℝ) ^ j)) +
            (1 : ℝ) / (2 : ℝ) ^ j) := by ext j; ring
      rw [hdecomp, (hs2.add (hs1.mul_left 2)).tsum_add hs0, hs2.tsum_add (hs1.mul_left 2), tsum_mul_left]
      have ht2 : ∑' j : ℕ, (j : ℝ) ^ 2 / (2 : ℝ) ^ j = 6 := by
        have h := T1_eq_tsum 3 (by omega)
        simp only [show 3 - 1 = 2 by rfl] at h
        rw [← h]; unfold T1
        have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
        rw [hset]
        norm_num [c, stirling2]
      have ht1 : ∑' j : ℕ, (j : ℝ) / (2 : ℝ) ^ j = 2 := by
        have h := T1_eq_tsum 2 (by omega)
        simp only [show 2 - 1 = 1 by rfl, pow_one] at h
        rw [← h]; unfold T1
        have hset : Finset.Icc 1 2 = {1, 2} := by decide
        rw [hset]
        norm_num [c, stirling2]
      have ht0 : ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ j = 2 := by
        simpa [Nat.choose_zero_right] using tsum_choose_div_two_pow 0
      rw [ht2, ht1, ht0]; norm_num
    rw [← htsum_eq]
    exact hsum_all.sum_le_tsum (Finset.range (N + 1)) (fun j _ => by positivity)
  calc ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * q k
      ≤ ∑ j ∈ Finset.range (N + 1), (m : ℝ) ^ 3 * M * (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) :=
        le_trans hblock (Finset.sum_le_sum (fun j _ => hinner j))
    _ = (m : ℝ) ^ 3 * M * ∑ j ∈ Finset.range (N + 1), (((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j) := by
        rw [← Finset.mul_sum]
    _ ≤ (m : ℝ) ^ 3 * M * 12 := mul_le_mul_of_nonneg_left hsum12 (by positivity)
    _ ≤ (2 / M) ^ 3 * M * 12 := by
        have hm3 : (m : ℝ) ^ 3 ≤ (2 / M) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_div 3
        nlinarith
    _ = 96 / M ^ 2 := by field_simp; ring

/-- Two-sided variance bound for the normalized distribution `p(d) = c(n, d) / T1(n)`. -/
lemma variance_c_le_div_max_sq (n d0 : ℕ) (hn : 1 ≤ n)
    (hd0_mem : d0 ∈ Finset.Icc 1 n) (hd0_max : ∀ d ∈ Finset.Icc 1 n, c n d ≤ c n d0) :
    let p : ℕ → ℝ := fun d => (c n d : ℝ) / T1 n
    let M : ℝ := p d0
    let μ : ℝ := ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * p d
    ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - μ) ^ 2 * p d ≤ 192 / M ^ 2 := by
  intro p M μ
  have hd0_1 : 1 ≤ d0 := (Finset.mem_Icc.mp hd0_mem).1
  have hd0_n : d0 ≤ n := (Finset.mem_Icc.mp hd0_mem).2
  have hT1_pos : 0 < T1 n := by
    unfold T1
    have h1 : (0 : ℝ) < (c n 1 : ℝ) := by exact_mod_cast c_pos le_rfl hn
    have hle : (c n 1 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 n, (c n d : ℝ) :=
      Finset.single_le_sum (fun d _ => Nat.cast_nonneg (c n d)) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
    linarith
  have hM_pos : 0 < M := div_pos (by exact_mod_cast c_pos hd0_1 hd0_n) hT1_pos
  have hp_nonneg : ∀ d, 0 ≤ p d := fun d => div_nonneg (Nat.cast_nonneg _) (le_of_lt hT1_pos)
  have hp_sum : ∑ d ∈ Finset.Icc 1 n, p d = 1 := by
    simp only [p, ← Finset.sum_div]
    change T1 n / T1 n = 1
    exact div_self (ne_of_gt hT1_pos)
  -- E[(D - μ)^2] ≤ E[(D - d0)^2]
  have hvar_le : ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - μ) ^ 2 * p d ≤
      ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - (d0 : ℝ)) ^ 2 * p d := by
    have hdiff : (∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - (d0 : ℝ)) ^ 2 * p d) -
        (∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - μ) ^ 2 * p d) = (μ - (d0 : ℝ)) ^ 2 := by
      have hexp : ∀ d : ℕ, ((d : ℝ) - (d0 : ℝ)) ^ 2 * p d - ((d : ℝ) - μ) ^ 2 * p d =
          2 * (μ - (d0 : ℝ)) * ((d : ℝ) * p d) + ((d0 : ℝ) ^ 2 - μ ^ 2) * p d := by
        intro d; ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun d _ => hexp d),
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
      change 2 * (μ - (d0 : ℝ)) * μ + ((d0 : ℝ) ^ 2 - μ ^ 2) * 1 = (μ - (d0 : ℝ)) ^ 2
      ring
    linarith [sq_nonneg (μ - (d0 : ℝ))]
  refine le_trans hvar_le ?_
  -- Monotonicity on left and right of d0 (re-using log-concavity)
  have hmono_left : ∀ d : ℕ, 1 ≤ d → d < d0 → c n d ≤ c n (d + 1) := by
    intro d hd1 hdd0
    by_contra hgt
    have hlt : c n (d + 1) < c n d := by omega
    have hstep : ∀ k : ℕ, d ≤ k → k < n → c n (k + 1) < c n k := by
      intro k hdk hkn
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hkd : d = k + 1
        · subst hkd; exact hlt
        · have hklt := ih (by omega) (by omega)
          have hlc := c_log_concave n hn (k + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hlc
          have hpos : 0 < c n (k + 1) := c_pos (by omega) (by omega)
          nlinarith
    have hstrict : ∀ k : ℕ, d < k → k ≤ n → c n k < c n d := by
      intro k hdk hkn
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hkd : d = k
        · subst hkd; exact hlt
        · exact lt_trans (hstep k (by omega) (by omega)) (ih (by omega) (by omega))
    have hlt_d0 := hstrict d0 hdd0 hd0_n
    have hle := hd0_max d (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)
    omega
  have hanti_right : ∀ d : ℕ, d0 ≤ d → d < n → c n (d + 1) ≤ c n d := by
    intro d hd0d hdn
    by_contra hgt
    have hlt : c n d < c n (d + 1) := by omega
    have hstep_left : ∀ k : ℕ, 1 ≤ k → k ≤ d → c n k < c n (k + 1) := by
      intro k hk1 hkd
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkd
      induction j generalizing k with
      | zero =>
        have : k = d := by omega
        subst this; exact hlt
      | succ j ih =>
        have hk1_lt := ih (k + 1) (by omega) (by omega) (by omega)
        have hlc := c_log_concave n hn (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hlc
        have hpos : 0 < c n (k + 1) := c_pos (by omega) (by omega)
        nlinarith
    have hstrict_left : ∀ k : ℕ, 1 ≤ k → k ≤ d → c n k < c n (d + 1) := by
      intro k hk1 hkd
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hkd
      induction j generalizing k with
      | zero =>
        have : k = d := by omega
        subst this; exact hlt
      | succ j ih =>
        exact lt_trans (hstep_left k hk1 hkd) (ih (k + 1) (by omega) (by omega) (by omega))
    have hlt_d0 := hstrict_left d0 hd0_1 hd0d
    have hle := hd0_max (d + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    omega
  -- Right side: qR k = p (d0 + k)
  let qR : ℕ → ℝ := fun k => p (d0 + k)
  have hR : ∑ k ∈ Finset.range (n - d0 + 1), (k : ℝ) ^ 2 * qR k ≤ 96 / M ^ 2 := by
    refine log_concave_one_sided_moment hM_pos (by simp [qR, M]) (fun k => hp_nonneg _) ?_ ?_ ?_ ?_
    · intro k hk; simp only [qR, p, c_eq_zero_of_lt (by omega : n < d0 + k), Nat.cast_zero, zero_div]
    · intro k
      by_cases hkn : d0 + k < n
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hanti_right (d0 + k) (by omega) hkn) (le_of_lt hT1_pos)
      · simp only [qR, p, c_eq_zero_of_lt (by omega : n < d0 + (k + 1)), Nat.cast_zero, zero_div]
        exact hp_nonneg _
    · intro k hk
      simp only [qR, p]
      have hlc : (c n (d0 + k - 1) : ℝ) * (c n (d0 + k + 1) : ℝ) ≤ (c n (d0 + k) : ℝ) ^ 2 := by
        exact_mod_cast c_log_concave n hn (d0 + k) (by omega)
      rw [show d0 + (k - 1) = d0 + k - 1 by omega, show d0 + (k + 1) = d0 + k + 1 by omega]
      rw [div_mul_div_comm, div_pow, ← sq]
      exact div_le_div_of_nonneg_right hlc (sq_nonneg _)
    · rw [← hp_sum]
      have hre : ∑ k ∈ Finset.range (n - d0 + 1), qR k = ∑ d ∈ Finset.Icc d0 n, p d := by
        refine Finset.sum_bij (fun k _ => d0 + k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro d hd; simp only [Finset.mem_Icc] at hd
          exact ⟨d - d0, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro k _; rfl
      rw [hre]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd => by simp only [Finset.mem_Icc] at hd ⊢; omega) (fun d _ _ => hp_nonneg d)
  -- Left side: qL k = if k < d0 then p (d0 - k) else 0
  let qL : ℕ → ℝ := fun k => if k < d0 then p (d0 - k) else 0
  have hL : ∑ k ∈ Finset.range d0, (k : ℝ) ^ 2 * qL k ≤ 96 / M ^ 2 := by
    have hrange : d0 = (d0 - 1) + 1 := by omega
    rw [hrange]
    refine log_concave_one_sided_moment hM_pos (by simp [qL, M, show 0 < d0 by omega]) ?_ ?_ ?_ ?_ ?_
    · intro k; dsimp [qL]; split_ifs; exact hp_nonneg _; rfl
    · intro k hk; dsimp [qL]; rw [if_neg (by omega)]
    · intro k
      dsimp [qL]
      split_ifs with h1 h2
      · have hle := hmono_left (d0 - (k + 1)) (by omega) (by omega)
        rw [show d0 - (k + 1) + 1 = d0 - k by omega] at hle
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hT1_pos)
      · omega
      · exact hp_nonneg _
      · rfl
    · intro k hk
      dsimp [qL]
      split_ifs with h1 h2 h3
      · simp only [p]
        have hlc : (c n (d0 - k - 1) : ℝ) * (c n (d0 - k + 1) : ℝ) ≤ (c n (d0 - k) : ℝ) ^ 2 := by
          exact_mod_cast c_log_concave n hn (d0 - k) (by omega)
        rw [show d0 - (k - 1) = d0 - k + 1 by omega, show d0 - (k + 1) = d0 - k - 1 by omega]
        rw [div_mul_div_comm, div_pow, ← sq, mul_comm (c n (d0 - k + 1) : ℝ)]
        exact div_le_div_of_nonneg_right hlc (sq_nonneg _)
      · omega
      · simp [sq_nonneg]
      · simp
      · simp [sq_nonneg]
      · simp
      · simp [sq_nonneg]
      · simp
    · rw [← hp_sum]
      have hre : ∑ k ∈ Finset.range ((d0 - 1) + 1), qL k = ∑ d ∈ Finset.Icc 1 d0, p d := by
        refine Finset.sum_bij (fun k _ => d0 - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_range] at hk1 hk2; omega
        · intro d hd; simp only [Finset.mem_Icc] at hd
          exact ⟨d0 - d, by simp only [Finset.mem_range]; omega, by omega⟩
        · intro k hk; simp only [Finset.mem_range] at hk
          simp only [qL, if_pos (by omega : k < d0)]
      rw [hre]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd => by simp only [Finset.mem_Icc] at hd ⊢; omega) (fun d _ _ => hp_nonneg d)
  -- Split ∑_{d=1}^n (d - d0)^2 p d into left (1..d0) and right (d0..n)
  have hsplit_sum : ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - (d0 : ℝ)) ^ 2 * p d ≤
      (∑ k ∈ Finset.range d0, (k : ℝ) ^ 2 * qL k) +
      (∑ k ∈ Finset.range (n - d0 + 1), (k : ℝ) ^ 2 * qR k) := by
    have hIcc : Finset.Icc 1 n = Finset.Icc 1 (d0 - 1) ∪ Finset.Icc d0 n := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hIcc, Finset.sum_union (by rw [Finset.disjoint_left]; intro d hd; simp at hd ⊢; omega)]
    have hL_eq : ∑ d ∈ Finset.Icc 1 (d0 - 1), ((d : ℝ) - (d0 : ℝ)) ^ 2 * p d ≤
        ∑ k ∈ Finset.range d0, (k : ℝ) ^ 2 * qL k := by
      have hre : ∑ d ∈ Finset.Icc 1 (d0 - 1), ((d : ℝ) - (d0 : ℝ)) ^ 2 * p d =
          ∑ k ∈ Finset.Ico 1 d0, (k : ℝ) ^ 2 * qL k := by
        refine Finset.sum_bij (fun d _ => d0 - d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_Icc, Finset.mem_Ico] at hd ⊢; omega
        · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_Icc] at hd1 hd2; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨d0 - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro d hd; simp only [Finset.mem_Icc] at hd
          simp only [qL, if_pos (by omega : d0 - d < d0), show d0 - (d0 - d) = d by omega]
          have hsub : ((d0 - d : ℕ) : ℝ) = (d0 : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
          rw [hsub]; ring
      rw [hre]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
        (fun k _ _ => mul_nonneg (sq_nonneg _) (by dsimp [qL]; split_ifs; exact hp_nonneg _; rfl))
    have hR_eq : ∑ d ∈ Finset.Icc d0 n, ((d : ℝ) - (d0 : ℝ)) ^ 2 * p d =
        ∑ k ∈ Finset.range (n - d0 + 1), (k : ℝ) ^ 2 * qR k := by
      symm
      refine Finset.sum_bij (fun k _ => d0 + k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro k1 _ k2 _ h; omega
      · intro d hd; simp only [Finset.mem_Icc] at hd
        exact ⟨d - d0, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro k _; simp only [qR, Nat.cast_add]; ring
    linarith
  have h192 : 96 / M ^ 2 + 96 / M ^ 2 = 192 / M ^ 2 := by ring
  linarith

/-- C^1 sum-integral error bound on `[0, ∞)`: `|∑' j, h j - ∫_0^∞ h| ≤ ∫_0^∞ |h'|`. -/
lemma abs_tsum_sub_integral_le_integral_abs_deriv {h h' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t)
    (hcont' : Continuous h')
    (hint : IntegrableOn h (Set.Ioi 0))
    (hint' : IntegrableOn (fun t => |h' t|) (Set.Ioi 0))
    (hsum : Summable (fun j : ℕ => h j)) :
    |∑' j : ℕ, h j - ∫ t in Set.Ioi (0 : ℝ), h t| ≤
      ∫ t in Set.Ioi (0 : ℝ), |h' t| := by
  have hcont : Continuous h := continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  have hstep : ∀ j : ℕ,
      |h j - ∫ t in (j : ℝ)..((j : ℝ) + 1), h t| ≤
        ∫ s in (j : ℝ)..((j : ℝ) + 1), |h' s| := by
    intro j
    have hci_h : IntervalIntegrable h volume (j : ℝ) ((j : ℝ) + 1) := hcont.intervalIntegrable _ _
    have hci_h' : IntervalIntegrable (fun s => |h' s|) volume (j : ℝ) ((j : ℝ) + 1) :=
      hcont'.abs.intervalIntegrable _ _
    have hdiff_eq : h j - ∫ t in (j : ℝ)..((j : ℝ) + 1), h t =
        ∫ t in (j : ℝ)..((j : ℝ) + 1), (h j - h t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hci_h]
      simp
    rw [hdiff_eq]
    calc |∫ t in (j : ℝ)..((j : ℝ) + 1), (h j - h t)|
        ≤ ∫ t in (j : ℝ)..((j : ℝ) + 1), |h j - h t| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _ in (j : ℝ)..((j : ℝ) + 1), ∫ s in (j : ℝ)..((j : ℝ) + 1), |h' s| := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((continuous_const.sub hcont).abs.intervalIntegrable _ _) intervalIntegrable_const ?_
          intro t ht
          have hftc : h t - h j = ∫ s in (j : ℝ)..t, h' s :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
              (hcont'.intervalIntegrable _ _)).symm
          rw [abs_sub_comm, hftc]
          calc |∫ s in (j : ℝ)..t, h' s|
              ≤ ∫ s in (j : ℝ)..t, |h' s| :=
                intervalIntegral.abs_integral_le_integral_abs ht.1
            _ ≤ ∫ s in (j : ℝ)..((j : ℝ) + 1), |h' s| := by
                have hadd := intervalIntegral.integral_add_adjacent_intervals
                  (hcont'.abs.intervalIntegrable (μ := volume) (j : ℝ) t)
                  (hcont'.abs.intervalIntegrable (μ := volume) t ((j : ℝ) + 1))
                have hnonneg : 0 ≤ ∫ s in t..((j : ℝ) + 1), |h' s| :=
                  intervalIntegral.integral_nonneg ht.2 (fun s _ => abs_nonneg _)
                linarith
      _ = ∫ s in (j : ℝ)..((j : ℝ) + 1), |h' s| := by simp
  have hsum_int : ∀ (f : ℝ → ℝ), Continuous f → ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ∫ t in (j : ℝ)..((j : ℝ) + 1), f t =
        ∫ t in (0 : ℝ)..(N : ℝ), f t := by
    intro f hf N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hfin : ∀ N : ℕ,
      |(∑ j ∈ Finset.range N, h j) - ∫ t in (0 : ℝ)..(N : ℝ), h t| ≤
        ∫ t in (0 : ℝ)..(N : ℝ), |h' t| := by
    intro N
    rw [← hsum_int h hcont N, ← hsum_int (fun t => |h' t|) hcont'.abs N,
      ← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun j _ => hstep j))
  have hlim_lhs : Tendsto (fun N : ℕ => |(∑ j ∈ Finset.range N, h j) - ∫ t in (0 : ℝ)..(N : ℝ), h t|)
      atTop (nhds |∑' j : ℕ, h j - ∫ t in Set.Ioi (0 : ℝ), h t|) :=
    ((hsum.hasSum.tendsto_sum_nat).sub
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint
        tendsto_natCast_atTop_atTop)).abs
  have hlim_rhs : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..(N : ℝ), |h' t|)
      atTop (nhds (∫ t in Set.Ioi (0 : ℝ), |h' t|)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint'
      tendsto_natCast_atTop_atTop
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hfin)

/-- First and second moments of `c(n, d)` in terms of `T1`. -/
lemma sum_d_mul_c (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * (c n d : ℝ) = T1 (n + 1) / 2 := by
  rw [T1_eq_two_mul_bell n hn]
  have hterm : ∀ d ∈ Finset.Icc 1 n, (d : ℝ) * (c n d : ℝ) = (d.factorial * stirling2 n d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd1
    simp only [c, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm]; ring

lemma sum_d_sq_mul_c (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2 * (c n d : ℝ) = (T1 (n + 2) - T1 (n + 1)) / 4 := by
  have hB : T1 (n + 2) / 2 =
      2 * (∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2 * (c n d : ℝ)) + T1 (n + 1) / 2 := by
    rw [T1_eq_two_mul_bell (n + 1) (by omega), T1_eq_two_mul_bell n hn]
    have hmul2 : ∀ x : ℝ, 2 * x / 2 = x := fun x => by ring
    rw [hmul2, hmul2]
    -- B_{n+1} = ∑_{d=1}^{n+1} d! S(n+1, d) = ∑_{d=1}^{n+1} d! (d S(n, d) + S(n, d-1))
    have hterm : ∀ d ∈ Finset.Icc 1 (n + 1),
        (d.factorial * stirling2 (n + 1) d : ℝ) =
        (d : ℝ) * (d.factorial * stirling2 n d : ℝ) +
          (d.factorial * stirling2 n (d - 1) : ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd1
      simp only [Nat.add_sub_cancel, stirling2]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hs1 : ∑ d ∈ Finset.Icc 1 (n + 1), (d : ℝ) * (d.factorial * stirling2 n d : ℝ) =
        ∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2 * (c n d : ℝ) := by
      have : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp), stirling2_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd1
      simp only [c, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast; ring
    have hs2 : ∑ d ∈ Finset.Icc 1 (n + 1), (d.factorial * stirling2 n (d - 1) : ℝ) =
        (∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2 * (c n d : ℝ)) +
          ∑ d ∈ Finset.Icc 1 n, (d.factorial * stirling2 n d : ℝ) := by
      have : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
      have hs0 : stirling2 n 0 = 0 := by cases n with | zero => omega | succ m => rfl
      simp only [Nat.sub_self, hs0, Nat.cast_zero, mul_zero, zero_add]
      have hre : ∑ d ∈ Finset.Icc 2 (n + 1), (d.factorial * stirling2 n (d - 1) : ℝ) =
          ∑ d ∈ Finset.Icc 1 n, (((d + 1).factorial : ℝ) * (stirling2 n d : ℝ)) := by
        refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
        · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_Icc] at hd1 hd2; omega
        · intro d hd; simp only [Finset.mem_Icc] at hd
          exact ⟨d + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro d hd; simp only [Finset.mem_Icc] at hd
          rw [Nat.sub_add_cancel (by omega)]
      rw [hre, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd1
      simp only [c, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast; ring
    rw [hs1, hs2]; ring
  linarith

lemma integrableOn_pow_mul_exp_neg_log2 (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t * Real.log 2)) (Set.Ioi 0) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hG := Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (k : ℝ) + 1)
  have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => Real.exp (-u) * u ^ ((k : ℝ) + 1 - 1)) 0 hlog2).mpr (by simpa using hG)
  have hscaled : IntegrableOn
      (fun t : ℝ => (Real.log 2 ^ k)⁻¹ * (Real.exp (-(Real.log 2 * t)) *
        (Real.log 2 * t) ^ ((k : ℝ) + 1 - 1))) (Set.Ioi 0) := hcomp.const_mul _
  refine hscaled.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  rw [show ((k : ℝ) + 1) - 1 = (k : ℝ) by ring, Real.rpow_natCast, mul_pow,
    mul_comm (Real.log 2) t, neg_mul]
  field_simp

lemma integral_dom1_le (r : ℕ) (hr : 999999 ≤ r) (c0 : ℝ)
    (hc0 : |Real.log 2 * c0 - (r : ℝ)| ≤ 4 * Real.sqrt r) :
    let L := Real.log 2
    let s := Real.sqrt r
    let In := (r.factorial : ℝ) / L ^ (r + 1)
    ∫ t in Set.Ioi (0 : ℝ), ((t - c0) ^ 2 / s + s) * t ^ r * Real.exp (-t * L) ≤
      45 * s * In := by
  intro L s In
  have hlog2_pos : (0 : ℝ) < L := Real.log_pos (by norm_num)
  have hlog2_gt : 0.69 < L := by have := Real.log_two_gt_d9; linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hs_pos : 0 < s := by positivity
  have hIn_pos : 0 < In := by positivity
  have hs_ge : (999 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (998001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 998001 ≤ r)
    linarith
  have hdecomp : ∫ t in Set.Ioi (0 : ℝ), ((t - c0) ^ 2 / s + s) * t ^ r * Real.exp (-t * L) =
      (c0 ^ 2 / s + s) * (∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-t * L)) +
      (-2 * c0 / s) * (∫ t in Set.Ioi (0 : ℝ), t ^ (r + 1) * Real.exp (-t * L)) +
      (1 / s) * (∫ t in Set.Ioi (0 : ℝ), t ^ (r + 2) * Real.exp (-t * L)) := by
    have f0 := (integrableOn_pow_mul_exp_neg_log2 r).const_mul (c0 ^ 2 / s + s)
    have f1 := (integrableOn_pow_mul_exp_neg_log2 (r + 1)).const_mul (-2 * c0 / s)
    have f2 := (integrableOn_pow_mul_exp_neg_log2 (r + 2)).const_mul (1 / s)
    have ha := MeasureTheory.integral_add (f0.add f1) f2
    have hb := MeasureTheory.integral_add f0 f1
    simp only [Pi.add_apply, MeasureTheory.integral_const_mul] at ha hb
    rw [hb] at ha
    rw [← ha]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [hdecomp, integral_pow_mul_exp_neg_log2 r, integral_pow_mul_exp_neg_log2 (r + 1),
    integral_pow_mul_exp_neg_log2 (r + 2)]
  have hfac1 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((r + 2).factorial : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hfac1, hfac2]
  have hpow2 : L ^ (r + 2) = L ^ (r + 1) * L := pow_succ L (r + 1)
  have hpow3 : L ^ (r + 3) = L ^ (r + 1) * L ^ 2 := by rw [pow_succ, pow_succ]; ring
  rw [hpow2, hpow3]
  set d : ℝ := L * c0 - (r : ℝ)
  have hval : (c0 ^ 2 / s + s) * ((r.factorial : ℝ) / L ^ (r + 1)) +
      (-2 * c0 / s) * (((r : ℝ) + 1) * (r.factorial : ℝ) / (L ^ (r + 1) * L)) +
      (1 / s) * (((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) / (L ^ (r + 1) * L ^ 2)) =
      (((r : ℝ) + 1 + (d - 1) ^ 2) / (L ^ 2 * s) + s) * In := by
    simp only [In, d]; field_simp; ring
  rw [hval]
  have hs2 : s ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
  have hd_sq : d ^ 2 ≤ 16 * (r : ℝ) := by
    have h1 : |d| ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hc0 2
    rw [sq_abs] at h1
    have h2 : (4 * s) ^ 2 = 16 * (r : ℝ) := by rw [mul_pow, hs2]; ring
    linarith
  have hd1 : -(4 * s) ≤ d := (abs_le.mp hc0).1
  have hnum : (r : ℝ) + 1 + (d - 1) ^ 2 ≤ 18 * (r : ℝ) := by
    have hdm1 : (d - 1) ^ 2 ≤ 16 * (r : ℝ) + 8 * s + 1 := by
      have : (d - 1) ^ 2 = d ^ 2 - 2 * d + 1 := by ring
      linarith
    have h8s : 8 * s + 2 ≤ (r : ℝ) := by
      have : 999 * s ≤ s * s := mul_le_mul_of_nonneg_right hs_ge (le_of_lt hs_pos)
      have hss : s * s = (r : ℝ) := Real.mul_self_sqrt (by positivity)
      linarith
    linarith
  have hL2 : 0.47 ≤ L ^ 2 := by
    have : (0.69 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt hlog2_gt) 2
    linarith
  have hdiv : ((r : ℝ) + 1 + (d - 1) ^ 2) / (L ^ 2 * s) ≤ 44 * s := by
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hlog2_pos) hs_pos)]
    have h1 : 18 * (r : ℝ) ≤ 44 * (0.47 * (r : ℝ)) := by linarith
    have h2 : 44 * (0.47 * (r : ℝ)) ≤ 44 * (L ^ 2 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2 (le_of_lt hrpos)) (by norm_num)
    have h3 : 44 * s * (L ^ 2 * s) = 44 * (L ^ 2 * (r : ℝ)) := by
      have : s * s = (r : ℝ) := Real.mul_self_sqrt (by positivity)
      calc 44 * s * (L ^ 2 * s) = 44 * (L ^ 2 * (s * s)) := by ring
        _ = 44 * (L ^ 2 * (r : ℝ)) := by rw [this]
    linarith
  have h45 : (((r : ℝ) + 1 + (d - 1) ^ 2) / (L ^ 2 * s) + s) ≤ 45 * s := by linarith
  exact mul_le_mul_of_nonneg_right h45 (le_of_lt hIn_pos)

lemma integral_dom2_le (r : ℕ) (hr : 999999 ≤ r) (c0 : ℝ)
    (hc0 : |Real.log 2 * c0 - (r : ℝ)| ≤ 4 * Real.sqrt r) :
    let L := Real.log 2
    let s := Real.sqrt r
    let In := (r.factorial : ℝ) / L ^ (r + 1)
    ∫ t in Set.Ioi (0 : ℝ),
      (t - c0) ^ 2 * (((r : ℝ) - t * L) ^ 2 / (2 * s) + s / 2) * t ^ (r - 1) * Real.exp (-t * L) ≤
      55 * s * In := by
  intro L s In
  have hlog2_pos : (0 : ℝ) < L := Real.log_pos (by norm_num)
  have hlog2_gt : 0.69 < L := by have := Real.log_two_gt_d9; linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hs_pos : 0 < s := by positivity
  have hIn_pos : 0 < In := by positivity
  have hs_ge : (999 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (998001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 998001 ≤ r)
    linarith
  set k := r - 1
  have hkr : k + 1 = r := by omega
  have hdecomp : ∫ t in Set.Ioi (0 : ℝ),
      (t - c0) ^ 2 * (((r : ℝ) - t * L) ^ 2 / (2 * s) + s / 2) * t ^ k * Real.exp (-t * L) =
      (c0 ^ 2 * ((r : ℝ) ^ 2 / (2 * s) + s / 2)) * (∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-t * L)) +
      (-2 * c0 * ((r : ℝ) ^ 2 / (2 * s) + s / 2) - c0 ^ 2 * (r : ℝ) * L / s) *
        (∫ t in Set.Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-t * L)) +
      (((r : ℝ) ^ 2 / (2 * s) + s / 2) + 2 * c0 * (r : ℝ) * L / s + c0 ^ 2 * L ^ 2 / (2 * s)) *
        (∫ t in Set.Ioi (0 : ℝ), t ^ (k + 2) * Real.exp (-t * L)) +
      (-(r : ℝ) * L / s - 2 * c0 * L ^ 2 / (2 * s)) *
        (∫ t in Set.Ioi (0 : ℝ), t ^ (k + 3) * Real.exp (-t * L)) +
      (L ^ 2 / (2 * s)) * (∫ t in Set.Ioi (0 : ℝ), t ^ (k + 4) * Real.exp (-t * L)) := by
    have f0 := (integrableOn_pow_mul_exp_neg_log2 k).const_mul (c0 ^ 2 * ((r : ℝ) ^ 2 / (2 * s) + s / 2))
    have f1 := (integrableOn_pow_mul_exp_neg_log2 (k + 1)).const_mul
      (-2 * c0 * ((r : ℝ) ^ 2 / (2 * s) + s / 2) - c0 ^ 2 * (r : ℝ) * L / s)
    have f2 := (integrableOn_pow_mul_exp_neg_log2 (k + 2)).const_mul
      (((r : ℝ) ^ 2 / (2 * s) + s / 2) + 2 * c0 * (r : ℝ) * L / s + c0 ^ 2 * L ^ 2 / (2 * s))
    have f3 := (integrableOn_pow_mul_exp_neg_log2 (k + 3)).const_mul
      (-(r : ℝ) * L / s - 2 * c0 * L ^ 2 / (2 * s))
    have f4 := (integrableOn_pow_mul_exp_neg_log2 (k + 4)).const_mul (L ^ 2 / (2 * s))
    have ha := MeasureTheory.integral_add (((f0.add f1).add f2).add f3) f4
    have hb := MeasureTheory.integral_add ((f0.add f1).add f2) f3
    have hc := MeasureTheory.integral_add (f0.add f1) f2
    have hd' := MeasureTheory.integral_add f0 f1
    simp only [Pi.add_apply, MeasureTheory.integral_const_mul] at ha hb hc hd'
    rw [hd'] at hc; rw [hc] at hb; rw [hb] at ha
    rw [← ha]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [hdecomp, integral_pow_mul_exp_neg_log2 k, integral_pow_mul_exp_neg_log2 (k + 1),
    integral_pow_mul_exp_neg_log2 (k + 2), integral_pow_mul_exp_neg_log2 (k + 3),
    integral_pow_mul_exp_neg_log2 (k + 4)]
  set Ik : ℝ := (k.factorial : ℝ) / L ^ (k + 1)
  have hIk_eq : Ik = (L / (r : ℝ)) * In := by
    simp only [Ik, In]
    have hfac : (r.factorial : ℝ) = (r : ℝ) * (k.factorial : ℝ) := by
      conv_lhs => rw [← hkr, Nat.factorial_succ]
      push_cast; rw [show (k : ℝ) + 1 = (r : ℝ) by exact_mod_cast hkr]
    have hpow : L ^ (r + 1) = L ^ (k + 1) * L := by rw [hkr, pow_succ]
    rw [hfac, hpow]; field_simp
  have hk_eq : (k : ℝ) = (r : ℝ) - 1 := by
    have : (k : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hkr
    linarith
  have hf1 : ((k + 1).factorial : ℝ) = (r : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rw [hk_eq]; ring
  have hf2 : ((k + 2).factorial : ℝ) = ((r : ℝ) + 1) * (r : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [hk_eq]; ring
  have hf3 : ((k + 3).factorial : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [hk_eq]; ring
  have hf4 : ((k + 4).factorial : ℝ) = ((r : ℝ) + 3) * ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [hk_eq]; ring
  rw [hf1, hf2, hf3, hf4]
  have hp1 : L ^ (k + 1 + 1) = L ^ (k + 1) * L := pow_succ L (k + 1)
  have hp2 : L ^ (k + 2 + 1) = L ^ (k + 1) * L ^ 2 := by rw [show k + 2 + 1 = (k + 1) + 2 by omega, pow_add]
  have hp3 : L ^ (k + 3 + 1) = L ^ (k + 1) * L ^ 3 := by rw [show k + 3 + 1 = (k + 1) + 3 by omega, pow_add]
  have hp4 : L ^ (k + 4 + 1) = L ^ (k + 1) * L ^ 4 := by rw [show k + 4 + 1 = (k + 1) + 4 by omega, pow_add]
  rw [hp1, hp2, hp3, hp4]
  set d : ℝ := L * c0 - (r : ℝ)
  have hval :
      (c0 ^ 2 * ((r : ℝ) ^ 2 / (2 * s) + s / 2)) * ((k.factorial : ℝ) / L ^ (k + 1)) +
      (-2 * c0 * ((r : ℝ) ^ 2 / (2 * s) + s / 2) - c0 ^ 2 * (r : ℝ) * L / s) *
        ((r : ℝ) * (k.factorial : ℝ) / (L ^ (k + 1) * L)) +
      (((r : ℝ) ^ 2 / (2 * s) + s / 2) + 2 * c0 * (r : ℝ) * L / s + c0 ^ 2 * L ^ 2 / (2 * s)) *
        (((r : ℝ) + 1) * (r : ℝ) * (k.factorial : ℝ) / (L ^ (k + 1) * L ^ 2)) +
      (-(r : ℝ) * L / s - 2 * c0 * L ^ 2 / (2 * s)) *
        (((r : ℝ) + 2) * ((r : ℝ) + 1) * (r : ℝ) * (k.factorial : ℝ) / (L ^ (k + 1) * L ^ 3)) +
      (L ^ 2 / (2 * s)) *
        (((r : ℝ) + 3) * ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r : ℝ) * (k.factorial : ℝ) / (L ^ (k + 1) * L ^ 4)) =
      ((3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ)) / (2 * L ^ 2 * s) +
        ((r : ℝ) + d ^ 2) * s / (2 * L ^ 2)) * Ik := by
    simp only [Ik, d]; field_simp; ring
  rw [hval, hIk_eq]
  have hs2 : s ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
  have hd_sq : d ^ 2 ≤ 16 * (r : ℝ) := by
    have h1 : |d| ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hc0 2
    rw [sq_abs] at h1
    have h2 : (4 * s) ^ 2 = 16 * (r : ℝ) := by rw [mul_pow, hs2]; ring
    linarith
  have hd1 : -(4 * s) ≤ d := (abs_le.mp hc0).1
  have hterm1 : (3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ)) ≤
      20 * (r : ℝ) ^ 2 := by
    have h1 : -4 * d ≤ 16 * s := by linarith
    have h2 : 6 + 16 * s ≤ (r : ℝ) := by
      have : 999 * s ≤ s * s := mul_le_mul_of_nonneg_right hs_ge (le_of_lt hs_pos)
      have hss : s * s = (r : ℝ) := Real.mul_self_sqrt (by positivity)
      linarith
    have h3 : (6 - 4 * d + d ^ 2) ≤ 17 * (r : ℝ) := by linarith
    have h4 : (6 - 4 * d + d ^ 2) * (r : ℝ) ≤ 17 * (r : ℝ) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right h3 (le_of_lt hrpos)
    have h5 : 3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ) =
        3 * (r : ℝ) ^ 2 + (6 - 4 * d + d ^ 2) * (r : ℝ) := by ring
    have h6 : 17 * (r : ℝ) * (r : ℝ) = 17 * (r : ℝ) ^ 2 := by ring
    linarith
  have hterm2 : (r : ℝ) + d ^ 2 ≤ 17 * (r : ℝ) := by linarith
  have h1 : (3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ)) / (2 * L ^ 2 * s) ≤
      10 * (r : ℝ) * s / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul1 : (3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ)) * L ^ 2 ≤
        20 * (r : ℝ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hterm1 (sq_nonneg L)
    have heq : 20 * (r : ℝ) ^ 2 * L ^ 2 = 10 * (r : ℝ) * s * (2 * L ^ 2 * s) := by
      have hss : s * s = (r : ℝ) := Real.mul_self_sqrt (by positivity)
      calc 20 * (r : ℝ) ^ 2 * L ^ 2 = 20 * (r : ℝ) * (s * s) * L ^ 2 := by rw [hss]; ring
        _ = 10 * (r : ℝ) * s * (2 * L ^ 2 * s) := by ring
    linarith
  have h2 : ((r : ℝ) + d ^ 2) * s / (2 * L ^ 2) ≤ 9 * (r : ℝ) * s / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul2 : ((r : ℝ) + d ^ 2) * s * L ^ 2 ≤ 17 * (r : ℝ) * s * L ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hterm2 (le_of_lt hs_pos)) (sq_nonneg L)
    have h17 : 17 * (r : ℝ) * s * L ^ 2 ≤ 9 * (r : ℝ) * s * (2 * L ^ 2) := by
      have : 0 ≤ (r : ℝ) * s * L ^ 2 := by positivity
      linarith
    linarith
  have h3 : (10 * (r : ℝ) * s / L ^ 2 + 9 * (r : ℝ) * s / L ^ 2) * (L / (r : ℝ)) =
      19 * s / L := by field_simp; ring
  have h4 : 19 * s / L ≤ 55 * s := by
    rw [div_le_iff₀ hlog2_pos]
    have : 55 * s * 0.69 ≤ 55 * s * L := mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt) (by positivity)
    linarith
  have h5 : ((3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ)) / (2 * L ^ 2 * s) +
      ((r : ℝ) + d ^ 2) * s / (2 * L ^ 2)) * (L / (r : ℝ)) ≤
      (10 * (r : ℝ) * s / L ^ 2 + 9 * (r : ℝ) * s / L ^ 2) * (L / (r : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h55 : ((3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ)) / (2 * L ^ 2 * s) +
      ((r : ℝ) + d ^ 2) * s / (2 * L ^ 2)) * (L / (r : ℝ)) ≤ 55 * s := by linarith
  have hmul : ((3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ)) / (2 * L ^ 2 * s) +
      ((r : ℝ) + d ^ 2) * s / (2 * L ^ 2)) * ((L / (r : ℝ)) * In) =
      (((3 * (r : ℝ) ^ 2 + 6 * (r : ℝ) - 4 * d * (r : ℝ) + d ^ 2 * (r : ℝ)) / (2 * L ^ 2 * s) +
      ((r : ℝ) + d ^ 2) * s / (2 * L ^ 2)) * (L / (r : ℝ))) * In := by ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_right h55 (le_of_lt hIn_pos)

lemma tsum_quad_sub_ge (n : ℕ) (hn : 1000000 ≤ n) (c0 : ℝ)
    (hc0 : |Real.log 2 * c0 - ((n - 1 : ℕ) : ℝ)| ≤ 4 * Real.sqrt ((n - 1 : ℕ) : ℝ)) :
    let r := n - 1
    let L := Real.log 2
    let In := (r.factorial : ℝ) / L ^ n
    ((n : ℝ) / L ^ 2 - 100 * Real.sqrt r) * In ≤
      T1 (n + 2) - 2 * c0 * T1 (n + 1) + c0 ^ 2 * T1 n := by
  intro r L In
  have hr : 999999 ≤ r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < L := Real.log_pos (by norm_num)
  have hIn_pos : 0 < In := by positivity
  set s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := by positivity
  let h : ℝ → ℝ := fun t => (t - c0) ^ 2 * t ^ r * Real.exp (-t * L)
  let h' : ℝ → ℝ := fun t =>
    (2 * (t - c0) * t ^ r + (t - c0) ^ 2 * ((r : ℝ) - t * L) * t ^ (r - 1)) * Real.exp (-t * L)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => (x - c0) ^ 2) (2 * (t - c0)) t := by
      have ha := (hasDerivAt_id t).sub_const c0
      have hm := ha.mul ha
      have hfn : (fun x : ℝ => (x - c0) ^ 2) = (fun x : ℝ => (x - c0) * (x - c0)) := by
        ext x; ring
      rw [hfn]
      exact hm.congr_deriv (by dsimp [id]; ring)
    have h2 : HasDerivAt (fun x : ℝ => x ^ r) ((r : ℝ) * t ^ (r - 1)) t := by
      simpa using hasDerivAt_pow r t
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x * L)) (Real.exp (-t * L) * (-L)) t := by
      have := ((hasDerivAt_id t).neg.mul_const L).exp
      simpa using this
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    have hpow : t ^ r = t ^ (r - 1) * t := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    dsimp [h']; rw [hpow]; ring
  have hh_cont' : Continuous h' := by dsimp [h']; fun_prop
  have hint_h : IntegrableOn h (Set.Ioi 0) := by
    have h1 := (integrableOn_pow_mul_exp_neg_log2 (r + 2)).sub
      ((integrableOn_pow_mul_exp_neg_log2 (r + 1)).const_mul (2 * c0))
    have h2 := h1.add ((integrableOn_pow_mul_exp_neg_log2 r).const_mul (c0 ^ 2))
    refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [h]; rw [pow_succ, pow_succ]; ring
  let dom1 : ℝ → ℝ := fun t => ((t - c0) ^ 2 / s + s) * t ^ r * Real.exp (-t * L)
  let dom2 : ℝ → ℝ := fun t =>
    (t - c0) ^ 2 * (((r : ℝ) - t * L) ^ 2 / (2 * s) + s / 2) * t ^ (r - 1) * Real.exp (-t * L)
  have hint1 : IntegrableOn dom1 (Set.Ioi 0) := by
    have f0 := (integrableOn_pow_mul_exp_neg_log2 r).const_mul (c0 ^ 2 / s + s)
    have f1 := (integrableOn_pow_mul_exp_neg_log2 (r + 1)).const_mul (-2 * c0 / s)
    have f2 := (integrableOn_pow_mul_exp_neg_log2 (r + 2)).const_mul (1 / s)
    have hall : IntegrableOn (fun t : ℝ =>
        ((c0 ^ 2 / s + s) * (t ^ r * Real.exp (-t * Real.log 2)) +
          (-2 * c0 / s) * (t ^ (r + 1) * Real.exp (-t * Real.log 2))) +
        (1 / s) * (t ^ (r + 2) * Real.exp (-t * Real.log 2))) (Set.Ioi 0) :=
      (f0.add f1).add f2
    refine hall.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [dom1]; ring
  have hint2 : IntegrableOn dom2 (Set.Ioi 0) := by
    set k := r - 1
    have f0 := (integrableOn_pow_mul_exp_neg_log2 k).const_mul (c0 ^ 2 * ((r : ℝ) ^ 2 / (2 * s) + s / 2))
    have f1 := (integrableOn_pow_mul_exp_neg_log2 (k + 1)).const_mul
      (-2 * c0 * ((r : ℝ) ^ 2 / (2 * s) + s / 2) - c0 ^ 2 * (r : ℝ) * L / s)
    have f2 := (integrableOn_pow_mul_exp_neg_log2 (k + 2)).const_mul
      (((r : ℝ) ^ 2 / (2 * s) + s / 2) + 2 * c0 * (r : ℝ) * L / s + c0 ^ 2 * L ^ 2 / (2 * s))
    have f3 := (integrableOn_pow_mul_exp_neg_log2 (k + 3)).const_mul
      (-(r : ℝ) * L / s - 2 * c0 * L ^ 2 / (2 * s))
    have f4 := (integrableOn_pow_mul_exp_neg_log2 (k + 4)).const_mul (L ^ 2 / (2 * s))
    have hall : IntegrableOn (fun t : ℝ =>
        ((((c0 ^ 2 * ((r : ℝ) ^ 2 / (2 * s) + s / 2)) * (t ^ k * Real.exp (-t * Real.log 2)) +
          (-2 * c0 * ((r : ℝ) ^ 2 / (2 * s) + s / 2) - c0 ^ 2 * (r : ℝ) * L / s) *
            (t ^ (k + 1) * Real.exp (-t * Real.log 2))) +
          (((r : ℝ) ^ 2 / (2 * s) + s / 2) + 2 * c0 * (r : ℝ) * L / s + c0 ^ 2 * L ^ 2 / (2 * s)) *
            (t ^ (k + 2) * Real.exp (-t * Real.log 2))) +
          (-(r : ℝ) * L / s - 2 * c0 * L ^ 2 / (2 * s)) *
            (t ^ (k + 3) * Real.exp (-t * Real.log 2))) +
          (L ^ 2 / (2 * s)) * (t ^ (k + 4) * Real.exp (-t * Real.log 2))) (Set.Ioi 0) :=
      (((f0.add f1).add f2).add f3).add f4
    refine hall.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [dom2]; ring
  have hdom_ge : ∀ t : ℝ, 0 ≤ t → |h' t| ≤ dom1 t + dom2 t := by
    intro t ht
    dsimp [h', dom1, dom2]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hfactor : ((t - c0) ^ 2 / s + s) * t ^ r * Real.exp (-t * L) +
        (t - c0) ^ 2 * (((r : ℝ) - t * L) ^ 2 / (2 * s) + s / 2) * t ^ (r - 1) * Real.exp (-t * L) =
        (((t - c0) ^ 2 / s + s) * t ^ r +
          (t - c0) ^ 2 * (((r : ℝ) - t * L) ^ 2 / (2 * s) + s / 2) * t ^ (r - 1)) * Real.exp (-t * L) := by
      ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_right (le_trans (abs_add_le _ _) ?_) (le_of_lt (Real.exp_pos _))
    have hA : |2 * (t - c0) * t ^ r| ≤ ((t - c0) ^ 2 / s + s) * t ^ r := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (pow_nonneg ht r)]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht r)
      have hsq : 0 ≤ (|t - c0| - s) ^ 2 := sq_nonneg _
      have : 2 * |t - c0| * s ≤ (t - c0) ^ 2 + s ^ 2 := by rw [← sq_abs (t - c0)]; linarith
      have hdiv := div_le_div_of_nonneg_right this (le_of_lt hs_pos)
      have hl : 2 * |t - c0| * s / s = 2 * |t - c0| := by field_simp
      have hr' : ((t - c0) ^ 2 + s ^ 2) / s = (t - c0) ^ 2 / s + s := by field_simp
      linarith
    have hB : |(t - c0) ^ 2 * ((r : ℝ) - t * L) * t ^ (r - 1)| ≤
        (t - c0) ^ 2 * (((r : ℝ) - t * L) ^ 2 / (2 * s) + s / 2) * t ^ (r - 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (pow_nonneg ht _)]
      have h1 : |(r : ℝ) - t * L| ≤ ((r : ℝ) - t * L) ^ 2 / (2 * s) + s / 2 := by
        have hsq : 0 ≤ (|(r : ℝ) - t * L| - s) ^ 2 := sq_nonneg _
        have : 2 * |(r : ℝ) - t * L| * s ≤ ((r : ℝ) - t * L) ^ 2 + s ^ 2 := by
          rw [← sq_abs ((r : ℝ) - t * L)]; linarith
        have hdiv := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * s)
        have hl : 2 * |(r : ℝ) - t * L| * s / (2 * s) = |(r : ℝ) - t * L| := by field_simp
        have hr' : (((r : ℝ) - t * L) ^ 2 + s ^ 2) / (2 * s) =
            ((r : ℝ) - t * L) ^ 2 / (2 * s) + s / 2 := by field_simp
        linarith
      have hnonneg : 0 ≤ (t - c0) ^ 2 * t ^ (r - 1) := mul_nonneg (sq_nonneg _) (pow_nonneg ht _)
      nlinarith
    linarith
  have hint_h' : IntegrableOn (fun t => |h' t|) (Set.Ioi 0) := by
    refine (hint1.add hint2).mono' hh_cont'.abs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_abs]
    exact hdom_ge t (le_of_lt ht)
  have hint_h_ge : ((n : ℝ) / L ^ 2) * In ≤ ∫ t in Set.Ioi (0 : ℝ), h t := by
    have hdecomp : ∫ t in Set.Ioi (0 : ℝ), h t =
        (∫ t in Set.Ioi (0 : ℝ), t ^ (r + 2) * Real.exp (-t * L)) -
        2 * c0 * (∫ t in Set.Ioi (0 : ℝ), t ^ (r + 1) * Real.exp (-t * L)) +
        c0 ^ 2 * (∫ t in Set.Ioi (0 : ℝ), t ^ r * Real.exp (-t * L)) := by
      have h1 := MeasureTheory.integral_add
        ((integrableOn_pow_mul_exp_neg_log2 (r + 2)).sub
          ((integrableOn_pow_mul_exp_neg_log2 (r + 1)).const_mul (2 * c0)))
        ((integrableOn_pow_mul_exp_neg_log2 r).const_mul (c0 ^ 2))
      have h2 := MeasureTheory.integral_sub (integrableOn_pow_mul_exp_neg_log2 (r + 2))
        ((integrableOn_pow_mul_exp_neg_log2 (r + 1)).const_mul (2 * c0))
      simp only [Pi.sub_apply, MeasureTheory.integral_const_mul] at h1 h2
      rw [h2] at h1
      rw [← h1]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      dsimp [h]; rw [pow_succ, pow_succ]; ring
    rw [hdecomp, integral_pow_mul_exp_neg_log2 (r + 2), integral_pow_mul_exp_neg_log2 (r + 1),
      integral_pow_mul_exp_neg_log2 r]
    have hfac1 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((r + 2).factorial : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2]
    have hnr : (n : ℝ) = (r : ℝ) + 1 := by exact_mod_cast (by omega : n = r + 1)
    have hpow1 : L ^ (r + 1) = L ^ n := by rw [show r + 1 = n by omega]
    have hpow2 : L ^ (r + 2) = L ^ n * L := by rw [show r + 2 = n + 1 by omega, pow_succ]
    have hpow3 : L ^ (r + 3) = L ^ n * L ^ 2 := by rw [show r + 3 = n + 2 by omega, pow_succ, pow_succ]; ring
    rw [hpow1, hpow2, hpow3]
    have hsq : 0 ≤ (c0 * L - (n : ℝ)) ^ 2 := sq_nonneg _
    have hident : (((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) / (L ^ n * L ^ 2) -
        2 * c0 * (((r : ℝ) + 1) * (r.factorial : ℝ) / (L ^ n * L)) +
        c0 ^ 2 * ((r.factorial : ℝ) / L ^ n)) - (n : ℝ) / L ^ 2 * In =
        (c0 * L - (n : ℝ)) ^ 2 / L ^ 2 * In := by
      simp only [In]; rw [hnr]; field_simp; ring
    nlinarith [mul_nonneg (div_nonneg hsq (sq_nonneg L)) (le_of_lt hIn_pos)]
  have hsum_h : Summable (fun j : ℕ => h j) := by
    have hs2 : Summable (fun j : ℕ => (j : ℝ) ^ (r + 2) * (1 / 2 : ℝ) ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one (r + 2) (by norm_num)
    have hs1 : Summable (fun j : ℕ => (j : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one (r + 1) (by norm_num)
    have hs0 : Summable (fun j : ℕ => (j : ℝ) ^ r * (1 / 2 : ℝ) ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one r (by norm_num)
    have hall := (hs2.sub (hs1.mul_left (2 * c0))).add (hs0.mul_left (c0 ^ 2))
    refine hall.congr (fun j => ?_)
    dsimp [h, L]
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      one_div, inv_pow, pow_succ, pow_succ]
    ring
  have htsum_h_eq : ∑' j : ℕ, h j = T1 (n + 2) - 2 * c0 * T1 (n + 1) + c0 ^ 2 * T1 n := by
    have hT2 := T1_eq_tsum (n + 2) (by omega)
    have hT1' := T1_eq_tsum (n + 1) (by omega)
    have hT0 := T1_eq_tsum n (by omega)
    simp only [show n + 2 - 1 = r + 2 by omega, show n + 1 - 1 = r + 1 by omega,
      show n - 1 = r by omega] at hT2 hT1' hT0
    rw [hT2, hT1', hT0]
    have hs2 : Summable (fun j : ℕ => (j : ℝ) ^ (r + 2) / (2 : ℝ) ^ j) := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r + 2) (r := 1 / 2) (by norm_num)
    have hs1 : Summable (fun j : ℕ => (j : ℝ) ^ (r + 1) / (2 : ℝ) ^ j) := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r + 1) (r := 1 / 2) (by norm_num)
    have hs0 : Summable (fun j : ℕ => (j : ℝ) ^ r / (2 : ℝ) ^ j) := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r (r := 1 / 2) (by norm_num)
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs2.tsum_sub (hs1.mul_left _),
      ← (hs2.sub (hs1.mul_left _)).tsum_add (hs0.mul_left _)]
    congr 1; ext j
    dsimp [h, L]
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, pow_succ, pow_succ]
    ring
  have htsum_err := abs_tsum_sub_integral_le_integral_abs_deriv hh_deriv hh_cont' hint_h hint_h' hsum_h
  have hint_h'_le : ∫ t in Set.Ioi (0 : ℝ), |h' t| ≤
      (∫ t in Set.Ioi (0 : ℝ), dom1 t) + (∫ t in Set.Ioi (0 : ℝ), dom2 t) := by
    rw [← MeasureTheory.integral_add hint1 hint2]
    exact MeasureTheory.setIntegral_mono_on hint_h' (hint1.add hint2) measurableSet_Ioi
      (fun t ht => hdom_ge t (le_of_lt ht))
  have hI1 := integral_dom1_le r hr c0 (by simpa [r] using hc0)
  have hI2 := integral_dom2_le r hr c0 (by simpa [r] using hc0)
  rw [show r + 1 = n by omega] at hI1 hI2
  have h1 := (abs_le.mp htsum_err).1
  rw [← htsum_h_eq]
  linarith

/-- Quantitative bounds on `T1(n)` and `T1(n+1)/T1(n)` for `n ≥ 1000000`. -/
lemma T1_ratio_bounds (n : ℕ) (hn : 1000000 ≤ n) :
    let r := n - 1
    let L := Real.log 2
    let In := (r.factorial : ℝ) / L ^ n
    0.99 * In ≤ T1 n ∧ T1 n ≤ 1.01 * In ∧
      T1 (n + 1) / T1 n ≤ 1.03 * ((n : ℝ) / L) ∧
      |L * (T1 (n + 1) / T1 n) - (r : ℝ)| ≤ 4 * Real.sqrt r := by
  intro r L In
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hr : 999999 ≤ r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < L := Real.log_pos (by norm_num)
  have hlog2_lt : L < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hIn_pos : 0 < In := by positivity
  have hsqrt_r : (999 : ℝ) ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (998001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 998001 ≤ r)
    linarith
  have hsqrt_n : (999 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (998001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 998001 ≤ n)
    linarith
  have hT1_n_err : |T1 n - In| ≤ 2 * L / Real.sqrt r * In := by
    have h := abs_T1_sub_asymp_le n hn2
    refine le_trans h (le_of_eq ?_)
    have hpow : L ^ n = L ^ r * L := by
      conv_lhs => rw [show n = r + 1 by omega, pow_succ]
    have hsub : (n : ℝ) - 1 = (r : ℝ) := by
      have := Nat.cast_sub (R := ℝ) hn1; simp only [Nat.cast_one] at this; exact this.symm
    change 2 * (r.factorial : ℝ) / (L ^ r * Real.sqrt ((n : ℝ) - 1)) =
      2 * L / Real.sqrt r * ((r.factorial : ℝ) / L ^ n)
    rw [hpow, hsub]; field_simp
  have hT1_n_low : 0.99 * In ≤ T1 n := by
    have h1 := (abs_le.mp hT1_n_err).1
    have h2 : 2 * L / Real.sqrt r ≤ 0.01 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 2 * L / Real.sqrt r * In ≤ 0.01 * In := mul_le_mul_of_nonneg_right h2 (le_of_lt hIn_pos)
    linarith
  have hT1_n_up : T1 n ≤ 1.01 * In := by
    have h1 := (abs_le.mp hT1_n_err).2
    have h2 : 2 * L / Real.sqrt r ≤ 0.01 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 2 * L / Real.sqrt r * In ≤ 0.01 * In := mul_le_mul_of_nonneg_right h2 (le_of_lt hIn_pos)
    linarith
  have hT1_pos : 0 < T1 n := by linarith
  set In1 : ℝ := (n.factorial : ℝ) / L ^ (n + 1)
  have hIn1_eq : In1 = (n : ℝ) / L * In := by
    simp only [In1, In, show n = r + 1 by omega, Nat.factorial_succ, pow_succ]
    push_cast; field_simp
  have hIn1_pos : 0 < In1 := by rw [hIn1_eq]; exact mul_pos (div_pos hn_pos hlog2_pos) hIn_pos
  have hT1_n1_err : |T1 (n + 1) - In1| ≤ 2 * L / Real.sqrt n * In1 := by
    have h := abs_T1_sub_asymp_le (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    refine le_trans h (le_of_eq ?_)
    have hpow : L ^ (n + 1) = L ^ n * L := pow_succ L n
    have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    change 2 * (n.factorial : ℝ) / (L ^ n * Real.sqrt (((n + 1 : ℕ) : ℝ) - 1)) =
      2 * L / Real.sqrt n * ((n.factorial : ℝ) / L ^ (n + 1))
    rw [hpow, hsub]; field_simp
  have hT1_n1_up : T1 (n + 1) ≤ 1.01 * In1 := by
    have h1 := (abs_le.mp hT1_n1_err).2
    have h2 : 2 * L / Real.sqrt n ≤ 0.01 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 2 * L / Real.sqrt n * In1 ≤ 0.01 * In1 := mul_le_mul_of_nonneg_right h2 (le_of_lt hIn1_pos)
    linarith
  have hratio_up : T1 (n + 1) / T1 n ≤ 1.03 * ((n : ℝ) / L) := by
    have hstep1 : T1 (n + 1) / T1 n ≤ (1.01 * In1) / (0.99 * In) :=
      div_le_div₀ (mul_nonneg (by norm_num) (le_of_lt hIn1_pos)) hT1_n1_up
        (mul_pos (by norm_num) hIn_pos) hT1_n_low
    have hstep2 : (1.01 * In1) / (0.99 * In) = (1.01 / 0.99) * ((n : ℝ) / L) := by
      rw [hIn1_eq]
      have h1' : 1.01 * ((n : ℝ) / L * In) = (1.01 * ((n : ℝ) / L)) * In := by ring
      rw [h1', mul_div_mul_right _ _ (ne_of_gt hIn_pos)]; ring
    have hstep3 : (1.01 / 0.99) * ((n : ℝ) / L) ≤ 1.03 * ((n : ℝ) / L) :=
      mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (le_of_lt hn_pos) (le_of_lt hlog2_pos))
    exact le_trans hstep1 (hstep2.symm ▸ hstep3)
  have hratio_err : |L * (T1 (n + 1) / T1 n) - (r : ℝ)| ≤ 4 * Real.sqrt r := by
    have h1 : |T1 (n + 1) - In1| ≤ 2 * L / Real.sqrt r * In1 := by
      refine le_trans hT1_n1_err ?_
      have hsr : Real.sqrt r ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : r ≤ n))
      gcongr
    have hnum : L * T1 (n + 1) - (n : ℝ) * T1 n =
        L * (T1 (n + 1) - In1) - (n : ℝ) * (T1 n - In) := by
      rw [hIn1_eq]; field_simp; ring
    have habs_n : |L * (T1 (n + 1) / T1 n) - (n : ℝ)| ≤ (4 * L / (0.99 * Real.sqrt r)) * (n : ℝ) := by
      have heq : L * (T1 (n + 1) / T1 n) - (n : ℝ) = (L * T1 (n + 1) - (n : ℝ) * T1 n) / T1 n := by
        field_simp
      rw [heq, abs_div, abs_of_pos hT1_pos, hnum]
      calc |L * (T1 (n + 1) - In1) - (n : ℝ) * (T1 n - In)| / T1 n
          ≤ (|L * (T1 (n + 1) - In1)| + |(n : ℝ) * (T1 n - In)|) / T1 n :=
            div_le_div_of_nonneg_right (abs_sub _ _) (le_of_lt hT1_pos)
        _ = (L * |T1 (n + 1) - In1| + (n : ℝ) * |T1 n - In|) / T1 n := by
            rw [abs_mul, abs_mul, abs_of_pos hlog2_pos, abs_of_pos hn_pos]
        _ ≤ (L * (2 * L / Real.sqrt r * In1) + (n : ℝ) * (2 * L / Real.sqrt r * In)) / (0.99 * In) := by
            refine div_le_div₀ (by positivity) ?_ (mul_pos (by norm_num) hIn_pos) hT1_n_low
            have hA := mul_le_mul_of_nonneg_left h1 (le_of_lt hlog2_pos)
            have hB := mul_le_mul_of_nonneg_left hT1_n_err (Nat.cast_nonneg n)
            linarith
        _ = (4 * L / (0.99 * Real.sqrt r)) * (n : ℝ) := by
            rw [hIn1_eq]; field_simp; ring
    have hnr : (n : ℝ) = (r : ℝ) + 1 := by exact_mod_cast (by omega : n = r + 1)
    have hdiff : |L * (T1 (n + 1) / T1 n) - (r : ℝ)| ≤ |L * (T1 (n + 1) / T1 n) - (n : ℝ)| + 1 := by
      have : L * (T1 (n + 1) / T1 n) - (r : ℝ) = (L * (T1 (n + 1) / T1 n) - (n : ℝ)) + 1 := by linarith
      rw [this]; exact le_trans (abs_add_le _ _) (by norm_num)
    have hsr_sq : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt (by positivity)
    have hbound1 : (4 * L / (0.99 * Real.sqrt r)) * (n : ℝ) ≤ 3 * Real.sqrt r := by
      rw [hnr, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h1' : 4 * L * ((r : ℝ) + 1) ≤ 2.8 * ((r : ℝ) + 1) := by nlinarith [hlog2_lt, hrpos]
      have h2' : 3 * Real.sqrt r * (0.99 * Real.sqrt r) = 2.97 * (r : ℝ) := by
        calc 3 * Real.sqrt r * (0.99 * Real.sqrt r) = 2.97 * (Real.sqrt r * Real.sqrt r) := by ring
          _ = 2.97 * (r : ℝ) := by rw [hsr_sq]
      have hr_ge : (999999 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith only [h1', h2', hr_ge]
    linarith
  exact ⟨hT1_n_low, hT1_n_up, hratio_up, hratio_err⟩

/-- Lower bound `Var(D) ≥ 0.1 * n` for all sufficiently large `n`, hence `max_d c(n, d) ≤ 50 * T1 n / √n`. -/
lemma peak_c_le_const_div_sqrt :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∀ d ∈ Finset.Icc 1 n, (c n d : ℝ) ≤ 50 * T1 n / Real.sqrt n := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hlog2_gt : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  refine ⟨1000000, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨d0, hd0_mem, hd0_max, _⟩ := total_variation_c_le n hn1
  have hT1_pos : 0 < T1 n := by
    unfold T1
    have h1 : (0 : ℝ) < (c n 1 : ℝ) := by exact_mod_cast c_pos le_rfl hn1
    have hle : (c n 1 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 n, (c n d : ℝ) :=
      Finset.single_le_sum (fun d _ => Nat.cast_nonneg (c n d)) (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
    linarith
  set p : ℕ → ℝ := fun d => (c n d : ℝ) / T1 n
  set M : ℝ := p d0
  set μ : ℝ := ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * p d
  have hM_pos : 0 < M :=
    div_pos (by exact_mod_cast c_pos (Finset.mem_Icc.mp hd0_mem).1 (Finset.mem_Icc.mp hd0_mem).2) hT1_pos
  have hvar_upper : ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - μ) ^ 2 * p d ≤ 192 / M ^ 2 :=
    variance_c_le_div_max_sq n d0 hn1 hd0_mem hd0_max
  have hμ_eq : μ = T1 (n + 1) / (2 * T1 n) := by
    have h1 : ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * ((c n d : ℝ) / T1 n) =
        (∑ d ∈ Finset.Icc 1 n, (d : ℝ) * (c n d : ℝ)) / T1 n := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    change ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * ((c n d : ℝ) / T1 n) = T1 (n + 1) / (2 * T1 n)
    rw [h1, sum_d_mul_c n hn1]; ring
  have hp_sum : ∑ d ∈ Finset.Icc 1 n, p d = 1 := by
    simp only [p, ← Finset.sum_div]
    change T1 n / T1 n = 1
    exact div_self (ne_of_gt hT1_pos)
  have hvar_eq : ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - μ) ^ 2 * p d =
      (T1 (n + 2) - T1 (n + 1)) / (4 * T1 n) - μ ^ 2 := by
    have hexp : ∀ d : ℕ, ((d : ℝ) - μ) ^ 2 * p d =
        (d : ℝ) ^ 2 * p d - 2 * μ * ((d : ℝ) * p d) + μ ^ 2 * p d := by intro d; ring
    rw [Finset.sum_congr rfl (fun d _ => hexp d), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
    have h2 : ∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2 * p d = (T1 (n + 2) - T1 (n + 1)) / (4 * T1 n) := by
      have h1 : ∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2 * ((c n d : ℝ) / T1 n) =
          (∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2 * (c n d : ℝ)) / T1 n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun d _ => by ring)
      change ∑ d ∈ Finset.Icc 1 n, (d : ℝ) ^ 2 * ((c n d : ℝ) / T1 n) = _
      rw [h1, sum_d_sq_mul_c n hn1]; ring
    rw [h2]
    change (T1 (n + 2) - T1 (n + 1)) / (4 * T1 n) - 2 * μ * μ + μ ^ 2 * 1 =
      (T1 (n + 2) - T1 (n + 1)) / (4 * T1 n) - μ ^ 2
    ring
  set r : ℕ := n - 1
  set L : ℝ := Real.log 2
  set c0 : ℝ := T1 (n + 1) / T1 n
  set In : ℝ := (r.factorial : ℝ) / L ^ n
  have hIn_pos : 0 < In := by positivity
  obtain ⟨_, hT1_n_up, hc0_up, hc0_err⟩ := T1_ratio_bounds n hn
  have htsum_ge := tsum_quad_sub_ge n hn c0 hc0_err
  have hvar_from_h : ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - μ) ^ 2 * p d =
      ((T1 (n + 2) - 2 * c0 * T1 (n + 1) + c0 ^ 2 * T1 n) / T1 n - c0) / 4 := by
    rw [hvar_eq]
    simp only [c0, hμ_eq]; field_simp; ring
  have hvar_ge : 0.1 * (n : ℝ) ≤ ∑ d ∈ Finset.Icc 1 n, ((d : ℝ) - μ) ^ 2 * p d := by
    rw [hvar_from_h]
    set s := Real.sqrt r
    have hsqrt_r : (999 : ℝ) ≤ s := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (998001 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 998001 ≤ r)
      linarith
    have hL2_inv : 2.04 * (n : ℝ) ≤ (n : ℝ) / L ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlog2_pos)]
      have hL2 : L ^ 2 ≤ 0.49 := by
        have := pow_le_pow_left₀ (le_of_lt hlog2_pos) (le_of_lt hlog2_lt) 2
        linarith
      have : 2.04 * (n : ℝ) * L ^ 2 ≤ 2.04 * (n : ℝ) * 0.49 :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
      linarith
    have h100s : 100 * s ≤ 0.11 * (n : ℝ) := by
      have hs2 : s ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
      have hnr : (n : ℝ) = (r : ℝ) + 1 := by exact_mod_cast (by omega : n = r + 1)
      have h999 : 999 * s ≤ s ^ 2 := by
        have := mul_le_mul_of_nonneg_right hsqrt_r (by positivity : 0 ≤ s)
        linarith [sq s]
      linarith
    have hnum_pos : 0 ≤ (n : ℝ) / L ^ 2 - 100 * s := by linarith only [hL2_inv, h100s, Nat.cast_nonneg (α := ℝ) n]
    have h1 : ((n : ℝ) / L ^ 2 - 100 * s) / 1.01 ≤
        (T1 (n + 2) - 2 * c0 * T1 (n + 1) + c0 ^ 2 * T1 n) / T1 n := by
      have hmul_eq : ((n : ℝ) / L ^ 2 - 100 * s) / 1.01 =
          ((n : ℝ) / L ^ 2 - 100 * s) * In / (1.01 * In) :=
        (mul_div_mul_right _ _ (ne_of_gt hIn_pos)).symm
      rw [hmul_eq]
      exact div_le_div₀ (le_trans (mul_nonneg hnum_pos (le_of_lt hIn_pos)) htsum_ge) htsum_ge hT1_pos hT1_n_up
    have hL_inv : 1.03 * ((n : ℝ) / L) ≤ 1.5 * (n : ℝ) := by
      have hdiv : (n : ℝ) / L ≤ (n : ℝ) / 0.69 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) (le_of_lt hlog2_gt)
      have hmul : 1.03 * ((n : ℝ) / L) ≤ 1.03 * ((n : ℝ) / 0.69) :=
        mul_le_mul_of_nonneg_left hdiv (by norm_num)
      have hrat : 1.03 * ((n : ℝ) / 0.69) = (103 / 69 : ℝ) * (n : ℝ) := by ring
      have hle : (103 / 69 : ℝ) * (n : ℝ) ≤ 1.5 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
      linarith only [hmul, hrat, hle]
    have hc0_up' : c0 ≤ 1.03 * ((n : ℝ) / L) := hc0_up
    have h2 : (1.93 / 1.01 : ℝ) * (n : ℝ) ≤ ((n : ℝ) / L ^ 2 - 100 * s) / 1.01 := by
      have hsub : 1.93 * (n : ℝ) ≤ (n : ℝ) / L ^ 2 - 100 * s := by linarith only [hL2_inv, h100s]
      have hdiv := div_le_div_of_nonneg_right hsub (by norm_num : (0 : ℝ) ≤ 1.01)
      have heq : 1.93 * (n : ℝ) / 1.01 = (1.93 / 1.01 : ℝ) * (n : ℝ) := by ring
      linarith only [hdiv, heq]
    have h3 : (1.93 / 1.01 : ℝ) * (n : ℝ) ≥ 1.9 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
    linarith only [h1, h2, h3, hc0_up', hL_inv]
  intro d hd
  have hM_sq : M ^ 2 ≤ 192 / (0.1 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (sq_pos_of_pos hM_pos)).mp (le_trans hvar_ge hvar_upper)
    linarith only [this]
  have hM_le : M ≤ 50 / Real.sqrt n := by
    have hsq : M ^ 2 ≤ (50 / Real.sqrt n) ^ 2 := by
      have hrhs : (50 / Real.sqrt n) ^ 2 = 2500 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
      rw [hrhs]
      have h192 : 192 / (0.1 * (n : ℝ)) = 1920 / (n : ℝ) := by ring
      rw [h192] at hM_sq
      have h25 : (1920 : ℝ) / (n : ℝ) ≤ 2500 / (n : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
      linarith only [hM_sq, h25]
    exact le_of_sq_le_sq hsq (by positivity)
  have hcd_le : (c n d : ℝ) / T1 n ≤ M :=
    div_le_div_of_nonneg_right (by exact_mod_cast hd0_max d hd) (le_of_lt hT1_pos)
  have h1 : (c n d : ℝ) / T1 n ≤ 50 / Real.sqrt n := le_trans hcd_le hM_le
  rw [div_le_iff₀ hT1_pos] at h1
  calc (c n d : ℝ) ≤ 50 / Real.sqrt n * T1 n := h1
    _ = 50 * T1 n / Real.sqrt n := by ring

/-! ### Part 4: Elementary bound `|Fsum(x)| = o(√x)` -/

/-- Divisor summatory function `D(x) = ∑_{d=1}^x τ(d)`. -/
def Dsum (x : ℕ) : ℕ := ∑ d ∈ Finset.Icc 1 x, d.divisors.card

lemma sum_fDiv_eq_Dsum (x : ℕ) :
    ∑ d ∈ Finset.Icc 1 x, fDiv d = (Dsum x : ℤ) - 2 * (Dsum (x / 2) : ℤ) := by
  have h1 : ∀ d : ℕ, fDiv d =
      (d.divisors.card : ℤ) - 2 * ((d.divisors.filter Even).card : ℤ) := by
    intro d
    unfold fDiv
    have hterm : ∀ m ∈ d.divisors, (-1 : ℤ) ^ (m + 1) = if Even m then -1 else 1 := by
      intro m _
      by_cases hm : Even m
      · rw [if_pos hm]
        obtain ⟨k, rfl⟩ := hm
        rw [show k + k + 1 = 2 * k + 1 by ring, pow_add, pow_mul]
        norm_num
      · rw [if_neg hm]
        rw [Nat.not_even_iff_odd] at hm
        obtain ⟨k, rfl⟩ := hm
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
        norm_num
    rw [Finset.sum_congr rfl hterm]
    have hpart := (Finset.sum_filter_add_sum_filter_not d.divisors Even
      (fun m => if Even m then (-1 : ℤ) else 1)).symm
    rw [hpart]
    have hA : ∑ m ∈ d.divisors.filter Even, (if Even m then (-1 : ℤ) else 1) =
        -((d.divisors.filter Even).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_filter.mp hm).2)]
      simp
    have hB : ∑ m ∈ d.divisors.filter (fun m => ¬ Even m), (if Even m then (-1 : ℤ) else 1) =
        ((d.divisors.filter (fun m => ¬ Even m)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun m hm => if_neg (Finset.mem_filter.mp hm).2)]
      simp
    have hcard : (d.divisors.filter Even).card + (d.divisors.filter (fun m => ¬ Even m)).card =
        d.divisors.card := by
      have hdisj : Disjoint (d.divisors.filter Even) (d.divisors.filter (fun m => ¬ Even m)) :=
        Finset.disjoint_left.mpr (fun m hm1 hm2 =>
          (Finset.mem_filter.mp hm2).2 (Finset.mem_filter.mp hm1).2)
      have hunion : d.divisors.filter Even ∪ d.divisors.filter (fun m => ¬ Even m) = d.divisors := by
        ext m; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hA, hB]
    omega
  rw [Finset.sum_congr rfl (fun d _ => h1 d), Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hD : ∑ d ∈ Finset.Icc 1 x, (d.divisors.card : ℤ) = (Dsum x : ℤ) := by
    unfold Dsum; push_cast; rfl
  rw [hD]
  congr 2
  suffices heven : ∑ d ∈ Finset.Icc 1 x, (d.divisors.filter Even).card = Dsum (x / 2) by
    exact_mod_cast heven
  unfold Dsum
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1 / 2, p.2 / 2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hd1, hdx⟩, ⟨⟨k, hk⟩, hd0⟩, ⟨m, hm⟩⟩ := hp
    have hd_even : p.1 = 2 * (m * k) := by rw [hk, hm]; ring
    have hp1_div : p.1 / 2 = m * k := by omega
    have hp2_div : p.2 / 2 = m := by omega
    refine ⟨⟨by omega, by omega⟩, ⟨k, by rw [hp1_div, hp2_div]⟩, by omega⟩
  · intro p1 hp1 p2 hp2 h
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨⟨_, _⟩, ⟨⟨k1, hk1⟩, _⟩, ⟨m1, hm1⟩⟩ := hp1
    obtain ⟨⟨_, _⟩, ⟨⟨k2, hk2⟩, _⟩, ⟨m2, hm2⟩⟩ := hp2
    have h1e : p1.1 = 2 * (m1 * k1) := by rw [hk1, hm1]; ring
    have h2e : p2.1 = 2 * (m2 * k2) := by rw [hk2, hm2]; ring
    have h1 : p1.1 = p2.1 := by omega
    have h2 : p1.2 = p2.2 := by omega
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    obtain ⟨⟨hq1, hqx⟩, ⟨k, hk⟩, hq0⟩ := hq
    refine ⟨⟨2 * q.1, 2 * q.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨by omega, by omega⟩, ⟨⟨k, by rw [hk]; ring⟩, by omega⟩, ⟨q.2, by ring⟩⟩
    · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))

/-- Dirichlet's hyperbola identity: `D(x) + ⌊√x⌋^2 = 2 ∑_{m=1}^{⌊√x⌋} ⌊x / m⌋`. -/
lemma Dsum_hyperbola (x : ℕ) :
    Dsum x + (Nat.sqrt x) ^ 2 = 2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt x), x / m := by
  set R := Nat.sqrt x
  have hR_sq : R * R ≤ x := Nat.sqrt_le x
  have hR_lt : x < (R + 1) * (R + 1) := Nat.lt_succ_sqrt x
  let S := (Finset.Icc 1 x ×ˢ Finset.Icc 1 x).filter (fun p => p.1 * p.2 ≤ x)
  have hD_card : Dsum x = S.card := by
    unfold Dsum
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩, ⟨p.2, rfl⟩,
        Nat.ne_of_gt (Nat.mul_pos hp.1.1.1 hp.1.2.1)⟩
    · intro p1 hp1 p2 hp2 h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
      have hprod : p2.1 * p1.2 = p2.1 * p2.2 := by have h1 := h.1; rw [h.2] at h1; exact h1
      have h2 : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp2.1.1.1 hprod
      exact Prod.ext h.2 h2
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
      obtain ⟨⟨hq1, hqx⟩, ⟨k, hk⟩, hq0⟩ := hq
      have hq2_pos : 1 ≤ q.2 := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
      have hq2_le : q.2 ≤ x := le_trans (Nat.le_mul_of_pos_right q.2 hk_pos) (by rw [← hk]; exact hqx)
      have hk_le : k ≤ x := le_trans (Nat.le_mul_of_pos_left k hq2_pos) (by rw [← hk]; exact hqx)
      refine ⟨(q.2, k), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hq2_pos, hq2_le⟩, ⟨hk_pos, hk_le⟩⟩, by rw [← hk]; exact hqx⟩
      · exact Sigma.ext hk.symm (heq_of_eq rfl)
  let A := S.filter (fun p => p.1 ≤ R)
  let B := S.filter (fun p => p.2 ≤ R)
  have hS_union : S = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hp' := hp
      simp only [S, Finset.mem_filter] at hp'
      by_cases h1 : p.1 ≤ R
      · exact Or.inl ⟨hp, h1⟩
      · by_cases h2 : p.2 ≤ R
        · exact Or.inr ⟨hp, h2⟩
        · exfalso
          have : (R + 1) * (R + 1) ≤ p.1 * p.2 := Nat.mul_le_mul (by omega) (by omega)
          omega
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hAB_inter : A ∩ B = Finset.Icc 1 R ×ˢ Finset.Icc 1 R := by
    ext p
    simp only [A, B, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro ⟨⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, h1R⟩, ⟨_, h2R⟩⟩
      exact ⟨⟨h1, h1R⟩, ⟨h2, h2R⟩⟩
    · intro ⟨⟨h1, h1R⟩, ⟨h2, h2R⟩⟩
      have hRx : R ≤ x := Nat.sqrt_le_self x
      have hprod : p.1 * p.2 ≤ x := le_trans (Nat.mul_le_mul h1R h2R) hR_sq
      exact ⟨⟨⟨⟨⟨h1, le_trans h1R hRx⟩, ⟨h2, le_trans h2R hRx⟩⟩, hprod⟩, h1R⟩,
        ⟨⟨⟨⟨h1, le_trans h1R hRx⟩, ⟨h2, le_trans h2R hRx⟩⟩, hprod⟩, h2R⟩⟩
  have hA_card : A.card = ∑ m ∈ Finset.Icc 1 R, x / m := by
    have hcard_eq : ∑ m ∈ Finset.Icc 1 R, x / m =
        ∑ m ∈ Finset.Icc 1 R, (Finset.Icc 1 (x / m)).card := by
      refine Finset.sum_congr rfl (fun m _ => by simp)
    rw [hcard_eq, ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1, (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr
        (by rw [mul_comm]; exact hp.1.2)⟩⟩
    · intro p1 _ p2 _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      have hRx : R ≤ x := Nat.sqrt_le_self x
      have hprod : q.1 * q.2 ≤ x := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
      refine ⟨(q.1, q.2), ?_, rfl⟩
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hq.1.1, le_trans hq.1.2 hRx⟩, ⟨hq.2.1, le_trans hq.2.2 (Nat.div_le_self x q.1)⟩⟩,
        hprod⟩, hq.1.2⟩
  have hB_card : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
    · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
  have hinc := Finset.card_union_add_card_inter A B
  rw [← hS_union, ← hD_card, hAB_inter, Finset.card_product, Nat.card_Icc,
    show R + 1 - 1 = R by omega, ← sq, hB_card, hA_card] at hinc
  linarith

/-- Centered sawtooth function `ψ(t) = {t} - 1/2`. -/
noncomputable def psi (t : ℝ) : ℝ := Int.fract t - 1 / 2

lemma abs_psi_le (t : ℝ) : |psi t| ≤ 1 / 2 := by
  unfold psi
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  rw [abs_le]; constructor <;> linarith

lemma nat_div_cast_eq_sub_psi (x m : ℕ) (hm : 1 ≤ m) :
    ((x / m : ℕ) : ℝ) = (x : ℝ) / (m : ℝ) - 1 / 2 - psi ((x : ℝ) / (m : ℝ)) := by
  unfold psi Int.fract
  have hfl : ⌊(x : ℝ) / (m : ℝ)⌋ = ((x / m : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
      exact_mod_cast Nat.div_mul_le_self x m
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
      have : x < (x / m + 1) * m := by
        have h1 := Nat.div_add_mod x m
        have h2 := Nat.mod_lt x (by omega : 0 < m)
        nlinarith
      exact_mod_cast this
  rw [hfl]
  simp only [Int.cast_natCast]
  ring

/-- Midpoint harmonic-logarithm comparison: `|∑_{m=a+1}^b 1/m - (log(b+1/2) - log(a+1/2))| ≤ b / (2 a^3)`. -/
lemma harmonic_sub_log_midpoint (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ m ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (m : ℝ)) -
      (Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) + 1 / 2))| ≤
      (b : ℝ) / (2 * (a : ℝ) ^ 3) := by
  have hstep : ∀ m : ℕ, 2 ≤ m →
      |((1 : ℝ) / (m : ℝ)) - (Real.log ((m : ℝ) + 1 / 2) - Real.log ((m : ℝ) - 1 / 2))| ≤
        1 / (2 * (m : ℝ) ^ 3) := by
    intro m hm
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hlog_int : Real.log ((m : ℝ) + 1 / 2) - Real.log ((m : ℝ) - 1 / 2) =
        ∫ t in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), (1 : ℝ) / t := by
      have h := integral_inv_of_pos (a := (m : ℝ) - 1 / 2) (b := (m : ℝ) + 1 / 2)
        (by linarith) (by linarith)
      rw [Real.log_div (by linarith) (by linarith)] at h
      simpa [one_div] using h.symm
    rw [hlog_int]
    have hci_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_const.div continuousOn_id (fun t ht => ?_))
      simp only [Set.uIcc_of_le (by linarith : (m : ℝ) - 1 / 2 ≤ (m : ℝ) + 1 / 2), Set.mem_Icc] at ht
      linarith
    have h1_int : (1 : ℝ) / (m : ℝ) =
        ∫ t in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), ((1 : ℝ) / (m : ℝ) - (t - (m : ℝ)) / (m : ℝ) ^ 2) := by
      have hid : IntervalIntegrable (fun t : ℝ => (t - (m : ℝ)) / (m : ℝ) ^ 2) volume
          ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
        (by fun_prop : Continuous (fun t : ℝ => (t - (m : ℝ)) / (m : ℝ) ^ 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const hid]
      have hzero : ∫ t in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), (t - (m : ℝ)) / (m : ℝ) ^ 2 = 0 := by
        rw [intervalIntegral.integral_div]
        have h1 : IntervalIntegrable (fun t : ℝ => t) volume ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
          (by fun_prop : Continuous (fun t : ℝ => t)).intervalIntegrable _ _
        have hz : ∫ t in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), (t - (m : ℝ)) = 0 := by
          rw [intervalIntegral.integral_sub h1 intervalIntegrable_const]
          simp [integral_id]; ring
        rw [hz, zero_div]
      rw [hzero, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [h1_int, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun t : ℝ => (1 : ℝ) / (m : ℝ) - (t - (m : ℝ)) / (m : ℝ) ^ 2)).intervalIntegrable _ _)
      hci_inv]
    have hbound : ∀ t ∈ Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2),
        |((1 : ℝ) / (m : ℝ) - (t - (m : ℝ)) / (m : ℝ) ^ 2) - (1 : ℝ) / t| ≤ 1 / (2 * (m : ℝ) ^ 3) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have ht_ge : (m : ℝ) / 2 ≤ t := by linarith [ht.1]
      have hdiff : ((1 : ℝ) / (m : ℝ) - (t - (m : ℝ)) / (m : ℝ) ^ 2) - (1 : ℝ) / t =
          -((t - (m : ℝ)) ^ 2 / ((m : ℝ) ^ 2 * t)) := by
        field_simp; ring
      rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
      have hsq : (t - (m : ℝ)) ^ 2 ≤ 1 / 4 := by
        have h1 : |t - (m : ℝ)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at this
        linarith
      calc (t - (m : ℝ)) ^ 2 / ((m : ℝ) ^ 2 * t)
          ≤ (1 / 4) / ((m : ℝ) ^ 2 * ((m : ℝ) / 2)) :=
            div_le_div₀ (by norm_num) hsq (by positivity)
              (mul_le_mul_of_nonneg_left ht_ge (sq_nonneg _))
        _ = 1 / (2 * (m : ℝ) ^ 3) := by ring
    calc |∫ t in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2),
            (((1 : ℝ) / (m : ℝ) - (t - (m : ℝ)) / (m : ℝ) ^ 2) - (1 : ℝ) / t)|
        ≤ ∫ t in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2),
            |((1 : ℝ) / (m : ℝ) - (t - (m : ℝ)) / (m : ℝ) ^ 2) - (1 : ℝ) / t| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _ in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), (1 / (2 * (m : ℝ) ^ 3)) := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const hbound
          exact ((by fun_prop : Continuous (fun t : ℝ => (1 : ℝ) / (m : ℝ) - (t - (m : ℝ)) / (m : ℝ) ^ 2)).intervalIntegrable _ _ |>.sub hci_inv).abs
      _ = 1 / (2 * (m : ℝ) ^ 3) := by simp; left; norm_num
  have htele : Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) + 1 / 2) =
      ∑ m ∈ Finset.Icc (a + 1) b, (Real.log ((m : ℝ) + 1 / 2) - Real.log ((m : ℝ) - 1 / 2)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero =>
      simp only [add_zero]
      have hempty : Finset.Icc (a + 1) a = ∅ := by ext m; simp
      rw [hempty]; simp
    | succ k ih =>
      have hset : Finset.Icc (a + 1) (a + (k + 1)) = insert (a + k + 1) (Finset.Icc (a + 1) (a + k)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), ← ih (by omega)]
      have heq1 : ((a + k + 1 : ℕ) : ℝ) - 1 / 2 = ((a + k : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
      have heq2 : ((a + (k + 1) : ℕ) : ℝ) = ((a + k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [heq1, heq2]; ring
  rw [htele, ← Finset.sum_sub_distrib]
  calc |∑ m ∈ Finset.Icc (a + 1) b,
          ((1 : ℝ) / (m : ℝ) - (Real.log ((m : ℝ) + 1 / 2) - Real.log ((m : ℝ) - 1 / 2)))|
      ≤ ∑ m ∈ Finset.Icc (a + 1) b,
          |(1 : ℝ) / (m : ℝ) - (Real.log ((m : ℝ) + 1 / 2) - Real.log ((m : ℝ) - 1 / 2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc (a + 1) b, (1 / (2 * (a : ℝ) ^ 3)) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm_ge : a + 1 ≤ m := (Finset.mem_Icc.mp hm).1
        refine le_trans (hstep m (by omega)) ?_
        have ha_le : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : a ≤ m)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 3) (by norm_num))
    _ ≤ (b : ℝ) / (2 * (a : ℝ) ^ 3) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : ((b + 1 - (a + 1) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : b + 1 - (a + 1) ≤ b)
        calc ((b + 1 - (a + 1) : ℕ) : ℝ) * (1 / (2 * (a : ℝ) ^ 3))
            ≤ (b : ℝ) * (1 / (2 * (a : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (b : ℝ) / (2 * (a : ℝ) ^ 3) := by ring

lemma abs_log_one_add_sub_le {u : ℝ} (hu : -1 / 2 ≤ u) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos h1u
    linarith
  have hlow : u - Real.log (1 + u) ≤ 2 * u ^ 2 := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at hinv
    have h1 : u - Real.log (1 + u) ≤ u + ((1 + u)⁻¹ - 1) := by linarith
    have h2 : u + ((1 + u)⁻¹ - 1) = u ^ 2 / (1 + u) := by field_simp; ring
    have h3 : u ^ 2 / (1 + u) ≤ u ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)
    linarith
  rw [abs_le]; constructor <;> linarith

lemma abs_midpoint_sqrt_log_le (z : ℕ) (hz : 8 ≤ z) :
    let R := Nat.sqrt z
    |2 * (z : ℝ) * Real.log ((R : ℝ) + 1 / 2) - (R : ℝ) - (R : ℝ) ^ 2 -
      ((z : ℝ) * Real.log z - (z : ℝ))| ≤ 2 := by
  intro R
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hsz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
  have hsz_ge2 : (2 : ℝ) ≤ Real.sqrt z := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (by omega : 4 ≤ z)
  set δ : ℝ := (R : ℝ) + 1 / 2 - Real.sqrt z
  have hR_le : (R : ℝ) ≤ Real.sqrt z := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le z
  have hR_gt : Real.sqrt z - 1 < (R : ℝ) := by
    have h1 : z < (R + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt z
    have h2 : Real.sqrt z < (R : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact_mod_cast h1
    linarith
  have hδ_abs : |δ| ≤ 1 / 2 := by simp only [δ]; rw [abs_le]; constructor <;> linarith
  have hu_ge : -1 / 2 ≤ δ / Real.sqrt z := by
    rw [le_div_iff₀ hsz_pos]
    have h1 := (abs_le.mp hδ_abs).1
    linarith
  have hlog_split : Real.log ((R : ℝ) + 1 / 2) =
      (1 / 2) * Real.log z + Real.log (1 + δ / Real.sqrt z) := by
    have h1 : (R : ℝ) + 1 / 2 = Real.sqrt z * (1 + δ / Real.sqrt z) := by
      simp only [δ]; field_simp; ring
    rw [h1, Real.log_mul (ne_of_gt hsz_pos) (by linarith [hu_ge]), Real.log_sqrt (le_of_lt hz_pos)]
    ring
  have hR_sq : (R : ℝ) + (R : ℝ) ^ 2 = (z : ℝ) + 2 * δ * Real.sqrt z + δ ^ 2 - 1 / 4 := by
    have h1 : (R : ℝ) + 1 / 2 = Real.sqrt z + δ := by simp only [δ]; ring
    have h2 : ((R : ℝ) + 1 / 2) ^ 2 = (R : ℝ) ^ 2 + (R : ℝ) + 1 / 4 := by ring
    have h3 : (Real.sqrt z + δ) ^ 2 = (z : ℝ) + 2 * δ * Real.sqrt z + δ ^ 2 := by
      have hsq := Real.sq_sqrt (le_of_lt hz_pos)
      calc (Real.sqrt z + δ) ^ 2 = (Real.sqrt z) ^ 2 + 2 * δ * Real.sqrt z + δ ^ 2 := by ring
        _ = (z : ℝ) + 2 * δ * Real.sqrt z + δ ^ 2 := by rw [hsq]
    have h4 : ((R : ℝ) + 1 / 2) ^ 2 = (Real.sqrt z + δ) ^ 2 := by rw [h1]
    linarith
  have hident : 2 * (z : ℝ) * Real.log ((R : ℝ) + 1 / 2) - (R : ℝ) - (R : ℝ) ^ 2 -
      ((z : ℝ) * Real.log z - (z : ℝ)) =
      2 * (z : ℝ) * (Real.log (1 + δ / Real.sqrt z) - δ / Real.sqrt z) - δ ^ 2 + 1 / 4 := by
    rw [hlog_split]
    have hsz2 : (z : ℝ) / Real.sqrt z = Real.sqrt z := by
      rw [div_eq_iff (ne_of_gt hsz_pos)]
      exact (Real.mul_self_sqrt (le_of_lt hz_pos)).symm
    have hmul : 2 * (z : ℝ) * (δ / Real.sqrt z) = 2 * δ * Real.sqrt z := by
      calc 2 * (z : ℝ) * (δ / Real.sqrt z) = 2 * δ * ((z : ℝ) / Real.sqrt z) := by ring
        _ = 2 * δ * Real.sqrt z := by rw [hsz2]
    linarith [hR_sq, hmul]
  rw [hident]
  have hlog_err := abs_log_one_add_sub_le hu_ge
  have h1 : |2 * (z : ℝ) * (Real.log (1 + δ / Real.sqrt z) - δ / Real.sqrt z)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (z : ℝ))]
    calc 2 * (z : ℝ) * |Real.log (1 + δ / Real.sqrt z) - δ / Real.sqrt z|
        ≤ 2 * (z : ℝ) * (2 * (δ / Real.sqrt z) ^ 2) := mul_le_mul_of_nonneg_left hlog_err (by positivity)
      _ = 4 * δ ^ 2 := by
          rw [div_pow, Real.sq_sqrt (le_of_lt hz_pos)]
          field_simp; ring
      _ ≤ 1 := by
          have : δ ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2
          linarith
  have h2 : |-(δ ^ 2) + 1 / 4| ≤ 1 / 4 := by
    have : δ ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2
      rw [sq_abs] at this; linarith
    rw [abs_le]; constructor <;> linarith [sq_nonneg δ]
  have h3 := abs_add_le (2 * (z : ℝ) * (Real.log (1 + δ / Real.sqrt z) - δ / Real.sqrt z)) (-(δ ^ 2) + 1 / 4)
  have h4 : 2 * (z : ℝ) * (Real.log (1 + δ / Real.sqrt z) - δ / Real.sqrt z) - δ ^ 2 + 1 / 4 =
      2 * (z : ℝ) * (Real.log (1 + δ / Real.sqrt z) - δ / Real.sqrt z) + (-(δ ^ 2) + 1 / 4) := by ring
  rw [h4]
  linarith

/-- Reduction of `Fsum(x)` to two sawtooth sums `∑ ψ(x/m)` and `∑ ψ(⌊x/2⌋/m)` plus `O(log x)`. -/
lemma abs_Fsum_le_psi_sums (x : ℕ) (hx : 16 ≤ x) :
    |Fsum x| ≤ 2 * |∑ m ∈ Finset.Icc 1 (Nat.sqrt x), psi ((x : ℝ) / (m : ℝ))| +
      4 * |∑ m ∈ Finset.Icc 1 (Nat.sqrt (x / 2)), psi (((x / 2 : ℕ) : ℝ) / (m : ℝ))| +
      20 * Real.log x + 50 := by
  set y := x / 2
  set R1 := Nat.sqrt x
  set R2 := Nat.sqrt y
  have hy_ge : 8 ≤ y := by omega
  have hR2_ge2 : 2 ≤ R2 := by
    rw [Nat.le_sqrt]; omega
  have hR2_le_R1 : R2 ≤ R1 := Nat.sqrt_le_sqrt (Nat.div_le_self x 2)
  have hD_real : ∀ z : ℕ,
      (Dsum z : ℝ) = 2 * (z : ℝ) * (∑ m ∈ Finset.Icc 1 (Nat.sqrt z), (1 : ℝ) / (m : ℝ)) -
        (Nat.sqrt z : ℝ) - (Nat.sqrt z : ℝ) ^ 2 -
        2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt z), psi ((z : ℝ) / (m : ℝ)) := by
    intro z
    have hhyp : (Dsum z : ℝ) + (Nat.sqrt z : ℝ) ^ 2 =
        2 * ∑ m ∈ Finset.Icc 1 (Nat.sqrt z), ((z / m : ℕ) : ℝ) := by
      exact_mod_cast Dsum_hyperbola z
    have hsum : ∑ m ∈ Finset.Icc 1 (Nat.sqrt z), ((z / m : ℕ) : ℝ) =
        (z : ℝ) * (∑ m ∈ Finset.Icc 1 (Nat.sqrt z), (1 : ℝ) / (m : ℝ)) -
          (Nat.sqrt z : ℝ) / 2 - ∑ m ∈ Finset.Icc 1 (Nat.sqrt z), psi ((z : ℝ) / (m : ℝ)) := by
      rw [Finset.sum_congr rfl (fun m hm => nat_div_cast_eq_sub_psi z m (Finset.mem_Icc.mp hm).1)]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ m ∈ Finset.Icc 1 (Nat.sqrt z), (z : ℝ) / (m : ℝ) =
          (z : ℝ) * ∑ m ∈ Finset.Icc 1 (Nat.sqrt z), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
      have h2 : ∑ _ ∈ Finset.Icc 1 (Nat.sqrt z), (1 / 2 : ℝ) = (Nat.sqrt z : ℝ) / 2 := by
        simp [Nat.card_Icc]; ring
      rw [h1, h2]
    linarith
  -- Express Fsum x using hD_real for x and y
  have hF_eq : Fsum x = (Dsum x : ℝ) - 2 * (Dsum y : ℝ) - (x : ℝ) * Real.log 2 := by
    unfold Fsum
    have h := sum_fDiv_eq_Dsum x
    have h' : ∑ d ∈ Finset.Icc 1 x, (fDiv d : ℝ) = (Dsum x : ℝ) - 2 * (Dsum y : ℝ) := by
      exact_mod_cast h
    rw [h']
  rw [hF_eq, hD_real x, hD_real y]
  -- Split off the two psi sums
  set S1 := ∑ m ∈ Finset.Icc 1 R1, psi ((x : ℝ) / (m : ℝ))
  set S2 := ∑ m ∈ Finset.Icc 1 R2, psi ((y : ℝ) / (m : ℝ))
  set H1 := ∑ m ∈ Finset.Icc 1 R1, (1 : ℝ) / (m : ℝ)
  set H2 := ∑ m ∈ Finset.Icc 1 R2, (1 : ℝ) / (m : ℝ)
  set rem : ℝ := (2 * (x : ℝ) * H1 - (R1 : ℝ) - (R1 : ℝ) ^ 2) -
      2 * (2 * (y : ℝ) * H2 - (R2 : ℝ) - (R2 : ℝ) ^ 2) - (x : ℝ) * Real.log 2
  have hsplit_psi : (2 * (x : ℝ) * H1 - (R1 : ℝ) - (R1 : ℝ) ^ 2 - 2 * S1) -
      2 * (2 * (y : ℝ) * H2 - (R2 : ℝ) - (R2 : ℝ) ^ 2 - 2 * S2) - (x : ℝ) * Real.log 2 =
      rem - 2 * S1 + 4 * S2 := by ring
  rw [hsplit_psi]
  have htri : |rem - 2 * S1 + 4 * S2| ≤ |rem| + 2 * |S1| + 4 * |S2| := by
    have h1 := abs_add_le (rem - 2 * S1) (4 * S2)
    have h2 := abs_sub rem (2 * S1)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    linarith
  suffices hrem : |rem| ≤ 20 * Real.log x + 50 by linarith
  -- Bound |rem|!
  have hH_diff : H1 - H2 = ∑ m ∈ Finset.Icc (R2 + 1) R1, (1 : ℝ) / (m : ℝ) := by
    have hIcc : Finset.Icc 1 R1 = Finset.Icc 1 R2 ∪ Finset.Icc (R2 + 1) R1 := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    simp only [H1, H2]
    rw [hIcc, Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp at hm ⊢; omega)]
    ring
  have hx_eq : (x : ℝ) = 2 * (y : ℝ) + ((x % 2 : ℕ) : ℝ) := by
    have := Nat.div_add_mod x 2
    exact_mod_cast this.symm
  have hmod_le : ((x % 2 : ℕ) : ℝ) ≤ 1 := by
    have : x % 2 ≤ 1 := by omega
    exact_mod_cast this
  -- Rewrite rem = 2 * x * (H1 - H2 - (log(R1+1/2) - log(R2+1/2)))
  --             + 2 * (x % 2) * H2
  --             + (2 * x * log(R1+1/2) - R1 - R1^2 - (x log x - x))
  --             - (2 * x * log(R2+1/2) - 2 R2 - 2 R2^2 - (x log(x/2) - x))
  have hpart1 : |2 * (x : ℝ) * (H1 - H2 - (Real.log ((R1 : ℝ) + 1 / 2) - Real.log ((R2 : ℝ) + 1 / 2)))| ≤ 27 := by
    rw [hH_diff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (x : ℝ))]
    have hhm := harmonic_sub_log_midpoint R2 R1 hR2_ge2 hR2_le_R1
    have hR2_sq : (x : ℝ) / 9 ≤ (R2 : ℝ) ^ 2 := by
      have h1 : (R2 + 1) * (R2 + 1) > y := Nat.lt_succ_sqrt y
      have h2 : 2 * R2 ≥ R2 + 1 := by omega
      have h3 : 4 * R2 ^ 2 ≥ y := by nlinarith
      have h4 : (y : ℝ) ≥ ((x : ℝ) - 1) / 2 := by linarith
      have h5 : (4 : ℝ) * (R2 : ℝ) ^ 2 ≥ (y : ℝ) := by exact_mod_cast h3
      have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have hR2_ge_R1 : (R1 : ℝ) ≤ 3 * (R2 : ℝ) := by
      have h1 : (R1 : ℝ) ^ 2 ≤ (x : ℝ) := by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le x : R1 ^ 2 ≤ x)
      have h2 : (R1 : ℝ) ^ 2 ≤ (3 * (R2 : ℝ)) ^ 2 := by nlinarith
      exact le_of_sq_le_sq h2 (by positivity)
    calc 2 * (x : ℝ) * |∑ m ∈ Finset.Icc (R2 + 1) R1, (1 : ℝ) / (m : ℝ) -
            (Real.log ((R1 : ℝ) + 1 / 2) - Real.log ((R2 : ℝ) + 1 / 2))|
        ≤ 2 * (x : ℝ) * ((R1 : ℝ) / (2 * (R2 : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hhm (by positivity)
      _ = (x : ℝ) / (R2 : ℝ) ^ 2 * ((R1 : ℝ) / (R2 : ℝ)) := by ring
      _ ≤ 9 * 3 := by
          have hA : (x : ℝ) / (R2 : ℝ) ^ 2 ≤ 9 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have hB : (R1 : ℝ) / (R2 : ℝ) ≤ 3 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          exact mul_le_mul hA hB (by positivity) (by norm_num)
      _ = 27 := by norm_num
  -- Bound H2 ≤ Real.log x + 2
  have hH2_le : H2 ≤ Real.log x + 2 := by
    have h1 : H2 ≤ 1 + Real.log R2 := by
      have hsplit : Finset.Icc 1 R2 = insert 1 (Finset.Icc 2 R2) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      simp only [H2]
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : ∀ m : ℕ, 2 ≤ m → (1 : ℝ) / (m : ℝ) ≤ Real.log m - Real.log ((m : ℝ) - 1) := by
        intro m hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hpos : (0 : ℝ) < ((m : ℝ) - 1) / (m : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by linarith) (by linarith)] at hlog
        have heq : ((m : ℝ) - 1) / (m : ℝ) - 1 = -(1 / (m : ℝ)) := by field_simp; ring
        linarith
      have hsum_le : ∑ m ∈ Finset.Icc 2 R2, (1 : ℝ) / (m : ℝ) ≤
          ∑ m ∈ Finset.Icc 2 R2, (Real.log m - Real.log ((m : ℝ) - 1)) :=
        Finset.sum_le_sum (fun m hm => hstep m (Finset.mem_Icc.mp hm).1)
      have htele : ∑ m ∈ Finset.Icc 2 R2, (Real.log m - Real.log ((m : ℝ) - 1)) = Real.log R2 := by
        have hre : ∑ m ∈ Finset.Icc 2 R2, (Real.log m - Real.log ((m : ℝ) - 1)) =
            ∑ m ∈ Finset.Icc 1 (R2 - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
          refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
          · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
          · intro m hm; simp only [Finset.mem_Icc] at hm
            exact ⟨m + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro m hm; simp only [Finset.mem_Icc] at hm
            rw [Nat.sub_add_cancel (by omega)]
            have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ m)
            rw [this]
        rw [hre, sum_Icc_sub_succ (fun m => Real.log (m : ℝ)) 1 R2 le_rfl (by omega)]
        simp
      linarith
    have hlog_le : Real.log R2 ≤ Real.log x :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_trans (Nat.sqrt_le_self y) (Nat.div_le_self x 2))
    linarith
  have hH2_nonneg : 0 ≤ H2 := Finset.sum_nonneg (fun m _ => by positivity)
  have hmid_x := abs_midpoint_sqrt_log_le x (by omega)
  have hmid_y := abs_midpoint_sqrt_log_le y hy_ge
  -- Compare 2 * y * log y - 2 * y with x * log(x / 2) - x
  have hlog_xy : |2 * ((y : ℝ) * Real.log y - (y : ℝ)) - ((x : ℝ) * Real.log ((x : ℝ) / 2) - (x : ℝ))| ≤
      2 * Real.log x + 3 := by
    have hdiff : 2 * ((y : ℝ) * Real.log y - (y : ℝ)) - ((x : ℝ) * Real.log ((x : ℝ) / 2) - (x : ℝ)) =
        2 * (y : ℝ) * (Real.log y - Real.log ((x : ℝ) / 2)) -
        ((x % 2 : ℕ) : ℝ) * Real.log ((x : ℝ) / 2) + ((x % 2 : ℕ) : ℝ) := by
      rw [hx_eq]; ring
    rw [hdiff]
    have hy_eq : (y : ℝ) = ((x : ℝ) / 2) * (1 - ((x % 2 : ℕ) : ℝ) / (x : ℝ)) := by
      rw [hx_eq]; field_simp; ring
    have hlog_ratio : |2 * (y : ℝ) * (Real.log y - Real.log ((x : ℝ) / 2))| ≤ 2 := by
      have hu : -1 / 2 ≤ -(((x % 2 : ℕ) : ℝ) / (x : ℝ)) := by
        have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        have : ((x % 2 : ℕ) : ℝ) / (x : ℝ) ≤ 1 / 16 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hratio : Real.log y - Real.log ((x : ℝ) / 2) =
          Real.log (1 + (-(((x % 2 : ℕ) : ℝ) / (x : ℝ)))) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        rw [hy_eq]; field_simp; ring
      rw [hratio, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (y : ℝ))]
      have h1 := abs_log_one_add_sub_le hu
      have h2 : |Real.log (1 + (-(((x % 2 : ℕ) : ℝ) / (x : ℝ))))| ≤
          ((x % 2 : ℕ) : ℝ) / (x : ℝ) + 2 * (((x % 2 : ℕ) : ℝ) / (x : ℝ)) ^ 2 := by
        have h1a := (abs_le.mp h1).1
        have h1b := (abs_le.mp h1).2
        have hsq : (-(((x % 2 : ℕ) : ℝ) / (x : ℝ))) ^ 2 = (((x % 2 : ℕ) : ℝ) / (x : ℝ)) ^ 2 := by ring
        rw [hsq] at h1a h1b
        rw [abs_le]
        have hnn : 0 ≤ ((x % 2 : ℕ) : ℝ) / (x : ℝ) := by positivity
        constructor <;> linarith
      have h3 : ((x % 2 : ℕ) : ℝ) / (x : ℝ) ≤ 1 / (x : ℝ) :=
        div_le_div_of_nonneg_right hmod_le (by positivity)
      have h4 : 2 * (((x % 2 : ℕ) : ℝ) / (x : ℝ)) ^ 2 ≤ 1 / (x : ℝ) := by
        have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        have hsq : (((x % 2 : ℕ) : ℝ) / (x : ℝ)) ^ 2 ≤ (1 / (x : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h3 2
        have h2x : 2 * (1 / (x : ℝ)) ^ 2 ≤ 1 / (x : ℝ) := by
          rw [div_pow, one_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have : 2 * (x : ℝ) ≤ (x : ℝ) * (x : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg x)
          linarith [sq (x : ℝ)]
        linarith
      have h5 : 2 * (y : ℝ) ≤ (x : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (x % 2)]
      have h2div : |Real.log (1 + (-(((x % 2 : ℕ) : ℝ) / (x : ℝ))))| ≤ 2 / (x : ℝ) := by
        have : 1 / (x : ℝ) + 1 / (x : ℝ) = 2 / (x : ℝ) := by ring
        linarith
      calc 2 * (y : ℝ) * |Real.log (1 + (-(((x % 2 : ℕ) : ℝ) / (x : ℝ))))|
          ≤ (x : ℝ) * (2 / (x : ℝ)) := mul_le_mul h5 h2div (abs_nonneg _) (by positivity)
        _ = 2 := by field_simp
    have hlog_x2_pos : 0 ≤ Real.log ((x : ℝ) / 2) := Real.log_nonneg (by
      have : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith)
    have hlog_x2_le : Real.log ((x : ℝ) / 2) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by linarith [show (16 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx])
    have hterm2 : |((x % 2 : ℕ) : ℝ) * Real.log ((x : ℝ) / 2)| ≤ Real.log x := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_x2_pos)]
      calc ((x % 2 : ℕ) : ℝ) * Real.log ((x : ℝ) / 2) ≤ 1 * Real.log x :=
            mul_le_mul hmod_le hlog_x2_le hlog_x2_pos (by norm_num)
        _ = Real.log x := one_mul _
    have hterm3 : |((x % 2 : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hmod_le
    have hlog_x_nonneg : 0 ≤ Real.log x := le_trans hlog_x2_pos hlog_x2_le
    have htri1 := abs_add_le (2 * (y : ℝ) * (Real.log y - Real.log ((x : ℝ) / 2)) -
      ((x % 2 : ℕ) : ℝ) * Real.log ((x : ℝ) / 2)) ((x % 2 : ℕ) : ℝ)
    have htri2 := abs_sub (2 * (y : ℝ) * (Real.log y - Real.log ((x : ℝ) / 2)))
      (((x % 2 : ℕ) : ℝ) * Real.log ((x : ℝ) / 2))
    linarith
  -- Combine all parts of rem!
  have hlog2_split : (x : ℝ) * Real.log 2 =
      ((x : ℝ) * Real.log x - (x : ℝ)) - ((x : ℝ) * Real.log ((x : ℝ) / 2) - (x : ℝ)) := by
    rw [Real.log_div (by positivity) (by norm_num)]; ring
  have hrem_decomp : rem =
      2 * (x : ℝ) * (H1 - H2 - (Real.log ((R1 : ℝ) + 1 / 2) - Real.log ((R2 : ℝ) + 1 / 2))) +
      2 * ((x % 2 : ℕ) : ℝ) * H2 +
      (2 * (x : ℝ) * Real.log ((R1 : ℝ) + 1 / 2) - (R1 : ℝ) - (R1 : ℝ) ^ 2 -
        ((x : ℝ) * Real.log x - (x : ℝ))) -
      2 * (2 * (y : ℝ) * Real.log ((R2 : ℝ) + 1 / 2) - (R2 : ℝ) - (R2 : ℝ) ^ 2 -
        ((y : ℝ) * Real.log y - (y : ℝ))) -
      2 * ((x % 2 : ℕ) : ℝ) * Real.log ((R2 : ℝ) + 1 / 2) -
      (2 * ((y : ℝ) * Real.log y - (y : ℝ)) - ((x : ℝ) * Real.log ((x : ℝ) / 2) - (x : ℝ))) := by
    simp only [rem]
    rw [hlog2_split]
    have hxy : 2 * (y : ℝ) = (x : ℝ) - ((x % 2 : ℕ) : ℝ) := by linarith
    linarith [show 2 * (x : ℝ) * H1 - 2 * (2 * (y : ℝ) * H2) =
      2 * (x : ℝ) * (H1 - H2) + 2 * ((x % 2 : ℕ) : ℝ) * H2 by rw [hxy]; ring,
      show 2 * (x : ℝ) * Real.log ((R2 : ℝ) + 1 / 2) =
      2 * (2 * (y : ℝ) * Real.log ((R2 : ℝ) + 1 / 2)) + 2 * ((x % 2 : ℕ) : ℝ) * Real.log ((R2 : ℝ) + 1 / 2) by
        rw [hxy]; ring]
  have hpart2 : |2 * ((x % 2 : ℕ) : ℝ) * H2| ≤ 2 * Real.log x + 4 := by
    rw [abs_of_nonneg (by positivity)]
    have : 2 * ((x % 2 : ℕ) : ℝ) * H2 ≤ 2 * 1 * (Real.log x + 2) :=
      mul_le_mul (by linarith) hH2_le hH2_nonneg (by norm_num)
    linarith
  have hpart5 : |2 * ((x % 2 : ℕ) : ℝ) * Real.log ((R2 : ℝ) + 1 / 2)| ≤ 2 * Real.log x + 2 := by
    have hR2_le_x : (R2 : ℝ) + 1 / 2 ≤ (x : ℝ) := by
      have : R2 ≤ x := le_trans (Nat.sqrt_le_self y) (Nat.div_le_self x 2)
      have h1 : (R2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast this
      have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have : (R2 : ℝ) ≤ (x : ℝ) / 2 := by
        have h2 : R2 ≤ y := Nat.sqrt_le_self y
        have h3 : (R2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast h2
        linarith
      linarith
    have hlog_pos : 0 ≤ Real.log ((R2 : ℝ) + 1 / 2) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ (R2 : ℝ) := by exact_mod_cast hR2_ge2
      linarith)
    have hlog_le : Real.log ((R2 : ℝ) + 1 / 2) ≤ Real.log x :=
      Real.log_le_log (by positivity) hR2_le_x
    rw [abs_of_nonneg (by positivity)]
    have : 2 * ((x % 2 : ℕ) : ℝ) * Real.log ((R2 : ℝ) + 1 / 2) ≤ 2 * 1 * Real.log x :=
      mul_le_mul (by linarith) hlog_le hlog_pos (by norm_num)
    linarith
  rw [hrem_decomp]
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by
    have : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith)
  -- Apply triangle inequality cleanly
  set a1 := 2 * (x : ℝ) * (H1 - H2 - (Real.log ((R1 : ℝ) + 1 / 2) - Real.log ((R2 : ℝ) + 1 / 2)))
  set a2 := 2 * ((x % 2 : ℕ) : ℝ) * H2
  set a3 := 2 * (x : ℝ) * Real.log ((R1 : ℝ) + 1 / 2) - (R1 : ℝ) - (R1 : ℝ) ^ 2 -
      ((x : ℝ) * Real.log x - (x : ℝ))
  set a4 := 2 * (y : ℝ) * Real.log ((R2 : ℝ) + 1 / 2) - (R2 : ℝ) - (R2 : ℝ) ^ 2 -
      ((y : ℝ) * Real.log y - (y : ℝ))
  set a5 := 2 * ((x % 2 : ℕ) : ℝ) * Real.log ((R2 : ℝ) + 1 / 2)
  set a6 := 2 * ((y : ℝ) * Real.log y - (y : ℝ)) - ((x : ℝ) * Real.log ((x : ℝ) / 2) - (x : ℝ))
  have htri_all : |a1 + a2 + a3 - 2 * a4 - a5 - a6| ≤
      |a1| + |a2| + |a3| + 2 * |a4| + |a5| + |a6| := by
    have t1 := abs_sub (a1 + a2 + a3 - 2 * a4 - a5) a6
    have t2 := abs_sub (a1 + a2 + a3 - 2 * a4) a5
    have t3 := abs_sub (a1 + a2 + a3) (2 * a4)
    have t4 := abs_add_le (a1 + a2) a3
    have t5 := abs_add_le a1 a2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t3
    linarith only [t1, t2, t3, t4, t5]
  linarith only [htri_all, hpart1, hpart2, hmid_x, hmid_y, hpart5, hlog_xy, hlog_nonneg]

/-- Dirichlet's approximation theorem via pigeonhole principle, with reduced fraction. -/
lemma dirichlet_approx (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Int.gcd p q = 1 ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  let f : ℕ → ℕ := fun j => Nat.floor (Int.fract ((j : ℝ) * α) * (Q : ℝ))
  have hmaps : ∀ j ∈ Finset.range (Q + 1), f j ∈ Finset.range Q := by
    intro j _
    simp only [Finset.mem_range, f]
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))]
    have hlt : Int.fract ((j : ℝ) * α) < 1 := Int.fract_lt_one _
    nlinarith
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨j1, hj1, j2, hj2, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  wlog hlt : j1 < j2 generalizing j1 j2
  · exact this j2 hj2 j1 hj1 hne.symm hfeq.symm (by omega)
  have hfrac_close : |Int.fract ((j2 : ℝ) * α) - Int.fract ((j1 : ℝ) * α)| ≤ 1 / (Q : ℝ) := by
    have h1_le : (f j1 : ℝ) ≤ Int.fract ((j1 : ℝ) * α) * (Q : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))
    have h1_lt : Int.fract ((j1 : ℝ) * α) * (Q : ℝ) < (f j1 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_le : (f j2 : ℝ) ≤ Int.fract ((j2 : ℝ) * α) * (Q : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hQ_pos))
    have h2_lt : Int.fract ((j2 : ℝ) * α) * (Q : ℝ) < (f j2 : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfeq] at h1_le h1_lt
    have habs : |(Int.fract ((j2 : ℝ) * α) - Int.fract ((j1 : ℝ) * α)) * (Q : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hQ_pos] at habs
    rw [le_div_iff₀ hQ_pos]
    exact habs
  set q' : ℕ := j2 - j1
  set p' : ℤ := ⌊(j2 : ℝ) * α⌋ - ⌊(j1 : ℝ) * α⌋
  have hq'_pos : 1 ≤ q' := by omega
  have hq'_le : q' ≤ Q := by
    simp only [Finset.mem_range] at hj1 hj2; omega
  have hdiff_eq : (q' : ℝ) * α - (p' : ℝ) =
      Int.fract ((j2 : ℝ) * α) - Int.fract ((j1 : ℝ) * α) := by
    have hq'_cast : (q' : ℝ) = (j2 : ℝ) - (j1 : ℝ) := Nat.cast_sub (le_of_lt hlt)
    rw [hq'_cast]
    simp only [p', Int.cast_sub, Int.fract]
    ring
  have hq'_approx : |α - (p' : ℝ) / (q' : ℝ)| ≤ 1 / ((q' : ℝ) * (Q : ℝ)) := by
    have hq'_rpos : (0 : ℝ) < (q' : ℝ) := by positivity
    have heq : α - (p' : ℝ) / (q' : ℝ) = ((q' : ℝ) * α - (p' : ℝ)) / (q' : ℝ) := by field_simp
    rw [heq, abs_div, abs_of_pos hq'_rpos, hdiff_eq, div_le_iff₀ hq'_rpos]
    calc |Int.fract ((j2 : ℝ) * α) - Int.fract ((j1 : ℝ) * α)|
        ≤ 1 / (Q : ℝ) := hfrac_close
      _ = 1 / ((q' : ℝ) * (Q : ℝ)) * (q' : ℝ) := by field_simp
  -- Reduce p' / q' by g = Int.gcd p' q'
  set g : ℕ := Int.gcd p' q'
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0
    have := Int.gcd_eq_zero_iff.mp h0
    omega)
  have hg_dvd_q : g ∣ q' := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right p' (q' : ℤ))
  have hg_dvd_p : (g : ℤ) ∣ p' := Int.gcd_dvd_left p' (q' : ℤ)
  set p : ℤ := p' / (g : ℤ)
  set q : ℕ := q' / g
  have hq_mul : q * g = q' := Nat.div_mul_cancel hg_dvd_q
  have hp_mul : p * (g : ℤ) = p' := Int.ediv_mul_cancel hg_dvd_p
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (fun hq0 => by
    have h0 : q * g = 0 := by rw [hq0, zero_mul]
    omega)
  have hq_le : q ≤ Q := le_trans (Nat.div_le_self q' g) hq'_le
  have hgcd : Int.gcd p q = 1 := by
    have h1 : Int.gcd (p * (g : ℤ)) (q * g) = Int.gcd p q * g := by
      simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.gcd_mul_right p.natAbs g q
    have h2 : Int.gcd (p * (g : ℤ)) (q * g) = g := by
      rw [hp_mul, ← Nat.cast_mul, hq_mul]
    have h3 : Int.gcd p q * g = 1 * g := by linarith
    exact Nat.eq_of_mul_eq_mul_right hg_pos h3
  have hfrac_eq : (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ) := by
    have hp_r : (p' : ℝ) = (p : ℝ) * (g : ℝ) := by exact_mod_cast hp_mul.symm
    have hq_r : (q' : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
    have hg_ne : (g : ℝ) ≠ 0 := by positivity
    rw [hp_r, hq_r, mul_div_mul_right _ _ hg_ne]
  refine ⟨p, q, hq_pos, hq_le, hgcd, ?_⟩
  rw [hfrac_eq]
  refine le_trans hq'_approx ?_
  have hq_le_q' : (q : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.div_le_self q' g
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right hq_le_q' (le_of_lt hQ_pos))

/-- Perturbed arithmetic progression cancellation for `ψ(t) = {t} - 1/2`. -/
lemma abs_sum_psi_perturbed_ap (β : ℝ) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (hgcd : Int.gcd p q = 1)
    (err : ℕ → ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1 / 4) (herr : ∀ j < q, |err j| ≤ δ) :
    |∑ j ∈ Finset.range q, psi (β - (j : ℝ) * (p : ℝ) / (q : ℝ) + err j)| ≤
      3 * (q : ℝ) * δ + 5 / 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_zpos : (0 : ℤ) < (q : ℤ) := by positivity
  set β0 : ℝ := Int.fract β
  have hβ0_nonneg : 0 ≤ β0 := Int.fract_nonneg β
  have hβ0_lt : β0 < 1 := Int.fract_lt_one β
  set k0 : ℕ := Nat.floor (β0 * (q : ℝ))
  have hk0_lt : k0 < q := by
    rw [Nat.floor_lt (mul_nonneg hβ0_nonneg (le_of_lt hq_pos))]
    nlinarith
  set u0 : ℝ := β0 - (k0 : ℝ) / (q : ℝ)
  have hu0_nonneg : 0 ≤ u0 := by
    have h := Nat.floor_le (mul_nonneg hβ0_nonneg (le_of_lt hq_pos))
    have : (k0 : ℝ) / (q : ℝ) ≤ β0 := (div_le_iff₀ hq_pos).mpr h
    linarith
  have hu0_lt : u0 < 1 / (q : ℝ) := by
    have h := Nat.lt_floor_add_one (β0 * (q : ℝ))
    have : β0 < ((k0 : ℝ) + 1) / (q : ℝ) := (lt_div_iff₀ hq_pos).mpr h
    have heq : ((k0 : ℝ) + 1) / (q : ℝ) = (k0 : ℝ) / (q : ℝ) + 1 / (q : ℝ) := by ring
    linarith
  let φ : ℕ → ℕ := fun j => Int.toNat (((k0 : ℤ) - (j : ℤ) * p) % (q : ℤ))
  have hφ_mem : ∀ j ∈ Finset.range q, φ j ∈ Finset.range q := by
    intro j _
    simp only [Finset.mem_range, φ]
    have hnonneg : 0 ≤ ((k0 : ℤ) - (j : ℤ) * p) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hq_zpos)
    have hlt : ((k0 : ℤ) - (j : ℤ) * p) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq_zpos
    omega
  have hφ_inj : Set.InjOn φ (Finset.range q : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    have h1nn : 0 ≤ ((k0 : ℤ) - (j1 : ℤ) * p) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hq_zpos)
    have h2nn : 0 ≤ ((k0 : ℤ) - (j2 : ℤ) * p) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hq_zpos)
    have hmod : ((k0 : ℤ) - (j1 : ℤ) * p) % (q : ℤ) = ((k0 : ℤ) - (j2 : ℤ) * p) % (q : ℤ) := by
      have : (φ j1 : ℤ) = (φ j2 : ℤ) := by exact_mod_cast heq
      simpa only [φ, Int.toNat_of_nonneg h1nn, Int.toNat_of_nonneg h2nn] using this
    have hdvd : (q : ℤ) ∣ ((j2 : ℤ) - (j1 : ℤ)) * p := by
      have hsub := Int.dvd_of_emod_eq_zero (show (((k0 : ℤ) - (j1 : ℤ) * p) - ((k0 : ℤ) - (j2 : ℤ) * p)) % (q : ℤ) = 0 by
        rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
      simpa [show ((k0 : ℤ) - (j1 : ℤ) * p) - ((k0 : ℤ) - (j2 : ℤ) * p) = ((j2 : ℤ) - (j1 : ℤ)) * p by ring] using hsub
    have hcop : IsCoprime (q : ℤ) p := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact_mod_cast hgcd
    have hdvd2 : (q : ℤ) ∣ ((j2 : ℤ) - (j1 : ℤ)) := hcop.dvd_of_dvd_mul_right hdvd
    obtain ⟨t, ht⟩ := hdvd2
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    omega
  have hφ_bij : Set.BijOn φ (Finset.range q) (Finset.range q) :=
    ⟨fun j hj => hφ_mem j hj, hφ_inj,
      Finset.surjOn_of_injOn_of_card_le φ (fun j hj => hφ_mem j hj) hφ_inj le_rfl⟩
  -- For each j < q, psi(β - j*p/q + err j) = psi(u0 + φ(j)/q + err j)
  have hpsi_eq : ∀ j ∈ Finset.range q,
      psi (β - (j : ℝ) * (p : ℝ) / (q : ℝ) + err j) =
      psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) := by
    intro j _
    have hnn : 0 ≤ ((k0 : ℤ) - (j : ℤ) * p) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hq_zpos)
    have hφ_cast : (φ j : ℤ) = ((k0 : ℤ) - (j : ℤ) * p) % (q : ℤ) := Int.toNat_of_nonneg hnn
    set divz : ℤ := ((k0 : ℤ) - (j : ℤ) * p) / (q : ℤ)
    have hdm : (q : ℤ) * divz + (φ j : ℤ) = (k0 : ℤ) - (j : ℤ) * p := by
      rw [hφ_cast]; exact Int.mul_ediv_add_emod _ _
    have hdm_r : ((k0 : ℝ) - (j : ℝ) * (p : ℝ)) / (q : ℝ) = (divz : ℝ) + (φ j : ℝ) / (q : ℝ) := by
      have hdm' : (q : ℝ) * (divz : ℝ) + (φ j : ℝ) = (k0 : ℝ) - (j : ℝ) * (p : ℝ) := by
        exact_mod_cast hdm
      rw [← hdm']; field_simp
    have hdiff : (β - (j : ℝ) * (p : ℝ) / (q : ℝ) + err j) =
        (u0 + (φ j : ℝ) / (q : ℝ) + err j) + ((⌊β⌋ + divz : ℤ) : ℝ) := by
      have hβ : β = (⌊β⌋ : ℝ) + β0 := by dsimp only [β0, Int.fract]; ring
      have hu : β0 = u0 + (k0 : ℝ) / (q : ℝ) := by dsimp only [u0]; ring
      have h1 : (k0 : ℝ) / (q : ℝ) - (j : ℝ) * (p : ℝ) / (q : ℝ) =
          ((k0 : ℝ) - (j : ℝ) * (p : ℝ)) / (q : ℝ) := by ring
      push_cast
      linarith [hβ, hu, h1, hdm_r]
    unfold psi
    rw [hdiff, Int.fract_add_intCast]
  rw [Finset.sum_congr rfl hpsi_eq]
  -- Split into ideal sum ∑ (u0 + φ(j)/q - 1/2) + perturbation error
  have hideal : |∑ j ∈ Finset.range q, (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2)| ≤ 1 / 2 := by
    have hre : ∑ j ∈ Finset.range q, (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2) =
        ∑ s ∈ Finset.range q, (u0 + (s : ℝ) / (q : ℝ) - 1 / 2) :=
      Finset.sum_bij (fun j _ => φ j) (fun j hj => hφ_mem j hj)
        (fun j1 hj1 j2 hj2 h => hφ_inj hj1 hj2 h)
        (fun s hs => by obtain ⟨j, hj, rfl⟩ := hφ_bij.2.2 hs; exact ⟨j, hj, rfl⟩)
        (fun _ _ => rfl)
    rw [hre]
    have hsum_s : ∑ s ∈ Finset.range q, (s : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ s ∈ Finset.range q, s = q * (q - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two q
      have hreal : (2 : ℝ) * ∑ s ∈ Finset.range q, (s : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
        have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by simpa using Nat.cast_sub hq
        rw [← hsub]
        have h2 : ((2 * ∑ s ∈ Finset.range q, s : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) :=
          by exact_mod_cast hnat
        push_cast at h2
        exact h2
      linarith
    have heval : ∑ s ∈ Finset.range q, (u0 + (s : ℝ) / (q : ℝ) - 1 / 2) = (q : ℝ) * u0 - 1 / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hsum_s]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp; ring
    rw [heval, abs_le]
    have hqu0 : 0 ≤ (q : ℝ) * u0 := mul_nonneg (le_of_lt hq_pos) hu0_nonneg
    have hqu1 : (q : ℝ) * u0 < 1 := by
      have := mul_lt_mul_of_pos_left hu0_lt hq_pos
      rwa [mul_one_div_cancel (ne_of_gt hq_pos)] at this
    constructor <;> linarith
  -- Bound perturbation error
  have hpert : |∑ j ∈ Finset.range q,
      (psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) - (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2))| ≤
      3 * (q : ℝ) * δ + 2 := by
    let bad := (Finset.range q).filter (fun j => u0 + (φ j : ℝ) / (q : ℝ) < δ ∨
        1 - δ ≤ u0 + (φ j : ℝ) / (q : ℝ))
    have hterm_good : ∀ j ∈ Finset.range q, j ∉ bad →
        |psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) - (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2)| ≤ δ := by
      intro j hj hnb
      simp only [bad, Finset.mem_filter, hj, true_and, not_or, not_lt, not_le] at hnb
      have herr_j := herr j (Finset.mem_range.mp hj)
      have hv0 : 0 ≤ u0 + (φ j : ℝ) / (q : ℝ) + err j := by linarith [(abs_le.mp herr_j).1]
      have hv1 : u0 + (φ j : ℝ) / (q : ℝ) + err j < 1 := by linarith [(abs_le.mp herr_j).2]
      unfold psi
      rw [Int.fract_eq_self.mpr ⟨hv0, hv1⟩]
      simpa using herr_j
    have hterm_bad : ∀ j ∈ Finset.range q,
        |psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) - (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2)| ≤ 1 := by
      intro j hj
      have hφ_lt : (φ j : ℝ) ≤ (q : ℝ) - 1 := by
        have : φ j < q := Finset.mem_range.mp (hφ_mem j hj)
        have : φ j + 1 ≤ q := by omega
        have : (φ j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hv_ge : 0 ≤ u0 + (φ j : ℝ) / (q : ℝ) := by positivity
      have hv_lt : u0 + (φ j : ℝ) / (q : ℝ) < 1 := by
        have h1 : (φ j : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) :=
          div_le_div_of_nonneg_right hφ_lt (le_of_lt hq_pos)
        have h2 : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by field_simp
        linarith
      have h1 : |u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have h2 := abs_psi_le (u0 + (φ j : ℝ) / (q : ℝ) + err j)
      have h3 := abs_sub (psi (u0 + (φ j : ℝ) / (q : ℝ) + err j)) (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2)
      linarith
    -- Count |bad| ≤ 2 * (q * δ + 1)
    have hbad_card : (bad.card : ℝ) ≤ 2 * ((q : ℝ) * δ + 1) := by
      set K : ℕ := Nat.floor ((q : ℝ) * δ)
      let badS := (Finset.range q).filter (fun s => s ≤ K ∨ q - 1 - K ≤ s)
      have hbad_le : bad.card ≤ badS.card := by
        refine Finset.card_le_card_of_injOn φ ?_ (fun j1 hj1 j2 hj2 h =>
          hφ_inj (Finset.filter_subset _ _ hj1) (Finset.filter_subset _ _ hj2) h)
        intro j hj
        simp only [Finset.mem_coe, bad, Finset.mem_filter] at hj
        simp only [badS, Finset.mem_coe, Finset.mem_filter]
        refine ⟨hφ_mem j hj.1, ?_⟩
        rcases hj.2 with hlow | hhigh
        · left
          have h1 : (φ j : ℝ) / (q : ℝ) < δ := by linarith
          have h2 : (φ j : ℝ) < (q : ℝ) * δ := by
            have := (div_lt_iff₀ hq_pos).mp h1; linarith
          have h3 : (φ j : ℝ) < (K : ℝ) + 1 := lt_trans h2 (Nat.lt_floor_add_one _)
          have h4 : φ j < K + 1 := by exact_mod_cast h3
          omega
        · right
          have h1 : 1 - δ < ((φ j : ℝ) + 1) / (q : ℝ) := by
            have : ((φ j : ℝ) + 1) / (q : ℝ) = (φ j : ℝ) / (q : ℝ) + 1 / (q : ℝ) := by ring
            linarith
          have h2 : (q : ℝ) * (1 - δ) < (φ j : ℝ) + 1 := by
            have := (lt_div_iff₀ hq_pos).mp h1; linarith
          have h3 : (q : ℝ) - 1 - (φ j : ℝ) < (q : ℝ) * δ := by linarith
          have h4 : (q : ℝ) - 1 - (φ j : ℝ) < (K : ℝ) + 1 := lt_trans h3 (Nat.lt_floor_add_one _)
          have h5 : (q : ℝ) < (φ j : ℝ) + (K : ℝ) + 2 := by linarith
          have h6 : q < φ j + K + 2 := by exact_mod_cast h5
          omega
      have hbadS_le : badS.card ≤ 2 * (K + 1) := by
        have hsub : badS ⊆ Finset.range (K + 1) ∪ Finset.Ico (q - 1 - K) q := by
          intro s hs
          simp only [badS, Finset.mem_filter, Finset.mem_range] at hs
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        calc badS.card ≤ (Finset.range (K + 1) ∪ Finset.Ico (q - 1 - K) q).card := Finset.card_le_card hsub
          _ ≤ (Finset.range (K + 1)).card + (Finset.Ico (q - 1 - K) q).card := Finset.card_union_le _ _
          _ ≤ (K + 1) + (K + 1) := by simp; omega
          _ = 2 * (K + 1) := by ring
      have hK_le : (K : ℝ) ≤ (q : ℝ) * δ := Nat.floor_le (mul_nonneg (le_of_lt hq_pos) hδ0)
      have hcard_r : (bad.card : ℝ) ≤ 2 * ((K : ℝ) + 1) := by
        exact_mod_cast le_trans hbad_le hbadS_le
      linarith
    calc |∑ j ∈ Finset.range q,
            (psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) - (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2))|
        ≤ ∑ j ∈ Finset.range q,
            |psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) - (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range q, (if j ∈ bad then (1 : ℝ) else δ) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          split_ifs with hjb
          · exact hterm_bad j hj
          · exact hterm_good j hj hjb
      _ ≤ ∑ j ∈ Finset.range q, ((if j ∈ bad then (1 : ℝ) else 0) + δ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          split_ifs <;> linarith
      _ = (bad.card : ℝ) + (q : ℝ) * δ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_boole, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hfilt : (Finset.range q).filter (fun j => j ∈ bad) = bad := by
            ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun h => (Finset.mem_filter.mp h).1
          rw [hfilt]
      _ ≤ 3 * (q : ℝ) * δ + 2 := by linarith
  have hsplit : ∑ j ∈ Finset.range q, psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) =
      (∑ j ∈ Finset.range q, (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2)) +
      ∑ j ∈ Finset.range q,
        (psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) - (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit]
  have htri := abs_add_le (∑ j ∈ Finset.range q, (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2))
    (∑ j ∈ Finset.range q, (psi (u0 + (φ j : ℝ) / (q : ℝ) + err j) - (u0 + (φ j : ℝ) / (q : ℝ) - 1 / 2)))
  linarith

/-- Greedy partition helper: if every good `m` starts a block of length `q ∈ [1, Q]` with average
at most `η` and every bad `m` contributes at most `1/2`, then `|∑_{m=a}^b g m| ≤ η*(b+1-a) + #bad + Q`. -/
lemma greedy_block_sum_le (g : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good]
    (a b Q : ℕ) (η : ℝ) (hη : 0 ≤ η) (hg : ∀ m, |g m| ≤ 1 / 2)
    (hblock : ∀ m, a ≤ m → m + Q ≤ b + 1 → good m →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ |∑ j ∈ Finset.range q, g (m + j)| ≤ η * (q : ℝ)) :
    |∑ m ∈ Finset.Icc a b, g m| ≤
      η * ((b + 1 - a : ℕ) : ℝ) +
        (((Finset.Icc a b).filter (fun m => ¬ good m)).card : ℝ) + (Q : ℝ) := by
  -- Strong induction on L = b + 1 - a
  suffices h : ∀ L : ℕ, ∀ a : ℕ, b + 1 - a = L →
      (∀ m, a ≤ m → m + Q ≤ b + 1 → good m →
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ |∑ j ∈ Finset.range q, g (m + j)| ≤ η * (q : ℝ)) →
      |∑ m ∈ Finset.Icc a b, g m| ≤
        η * (L : ℝ) + (((Finset.Icc a b).filter (fun m => ¬ good m)).card : ℝ) + (Q : ℝ) by
    exact h (b + 1 - a) a rfl hblock
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro a hL hblk
    by_cases hLQ : L ≤ Q
    · calc |∑ m ∈ Finset.Icc a b, g m|
          ≤ ∑ m ∈ Finset.Icc a b, |g m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Icc a b, (1 / 2 : ℝ) := Finset.sum_le_sum (fun m _ => hg m)
        _ = (L : ℝ) * (1 / 2) := by simp [Nat.card_Icc, hL]
        _ ≤ (Q : ℝ) := by
            have : (L : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hLQ
            linarith [Nat.cast_nonneg (α := ℝ) L]
        _ ≤ η * (L : ℝ) + (((Finset.Icc a b).filter (fun m => ¬ good m)).card : ℝ) + (Q : ℝ) := by
            have hnn : 0 ≤ η * (L : ℝ) + (((Finset.Icc a b).filter (fun m => ¬ good m)).card : ℝ) :=
              by positivity
            linarith
    · have haQ : a + Q ≤ b + 1 := by omega
      have ha_le_b : a ≤ b := by omega
      by_cases hga : good a
      · obtain ⟨q, hq1, hqQ, hq_sum⟩ := hblk a le_rfl haQ hga
        have hsplit : Finset.Icc a b = Finset.Ico a (a + q) ∪ Finset.Icc (a + q) b := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        conv_lhs => rw [hsplit]
        rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp at hm ⊢; omega)]
        have hre : ∑ m ∈ Finset.Ico a (a + q), g m = ∑ j ∈ Finset.range q, g (a + j) := by
          symm
          refine Finset.sum_bij (fun j _ => a + j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
          · intro j1 _ j2 _ h; omega
          · intro m hm; simp only [Finset.mem_Ico] at hm
            exact ⟨m - a, by simp only [Finset.mem_range]; omega, by omega⟩
          · intro j _; rfl
        have hrec := ih (b + 1 - (a + q)) (by omega) (a + q) rfl
          (fun m hm1 hm2 hgm => hblk m (by omega) hm2 hgm)
        have hcard_le : ((Finset.Icc (a + q) b).filter (fun m => ¬ good m)).card ≤
            ((Finset.Icc a b).filter (fun m => ¬ good m)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (fun m hm => by
            simp only [Finset.mem_Icc] at hm ⊢; omega))
        have hcard_r : (((Finset.Icc (a + q) b).filter (fun m => ¬ good m)).card : ℝ) ≤
            (((Finset.Icc a b).filter (fun m => ¬ good m)).card : ℝ) := by exact_mod_cast hcard_le
        have hLq : ((b + 1 - (a + q) : ℕ) : ℝ) + (q : ℝ) = (L : ℝ) := by
          exact_mod_cast (by omega : b + 1 - (a + q) + q = L)
        rw [hre]
        have htri := abs_add_le (∑ j ∈ Finset.range q, g (a + j)) (∑ m ∈ Finset.Icc (a + q) b, g m)
        nlinarith [htri, hq_sum, hrec, hcard_r, hLq]
      · -- a is bad: step by 1
        have hsplit : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        conv_lhs => rw [hsplit]
        rw [Finset.sum_insert (by simp)]
        have hrec := ih (b + 1 - (a + 1)) (by omega) (a + 1) rfl
          (fun m hm1 hm2 hgm => hblk m (by omega) hm2 hgm)
        have hbad_ins : (Finset.Icc a b).filter (fun m => ¬ good m) =
            insert a ((Finset.Icc (a + 1) b).filter (fun m => ¬ good m)) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · intro ⟨⟨h1, h2⟩, hng⟩
            by_cases hma : m = a
            · exact Or.inl hma
            · exact Or.inr ⟨⟨by omega, h2⟩, hng⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hng⟩)
            · exact ⟨⟨le_rfl, ha_le_b⟩, hga⟩
            · exact ⟨⟨by omega, h2⟩, hng⟩
        have hcard_eq : (((Finset.Icc a b).filter (fun m => ¬ good m)).card : ℝ) =
            (((Finset.Icc (a + 1) b).filter (fun m => ¬ good m)).card : ℝ) + 1 := by
          rw [hbad_ins, Finset.card_insert_of_notMem (by simp)]
          push_cast; ring
        have hL1 : ((b + 1 - (a + 1) : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : b + 1 - (a + 1) ≤ L)
        have htri := abs_add_le (g a) (∑ m ∈ Finset.Icc (a + 1) b, g m)
        have hga_le := hg a
        have hηL : η * ((b + 1 - (a + 1) : ℕ) : ℝ) ≤ η * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hL1 hη
        linarith

/-- Count of bad `m ∈ [M0 + 1, √x]` whose `x / m^2` is close to a fraction `p / q` with `q < Q0`. -/
lemma bad_m_card_le (e : ℝ) (he_pos : 0 < e) (Q0 Q x M0 : ℕ) (hQ0_pos : 1 ≤ Q0) (hQ_pos : 1 ≤ Q)
    (hx_pos : (0 : ℝ) < (x : ℝ))
    (hQ_ge : 32 * (Q0 : ℝ) * (64 / e ^ 2 + 3) / e ≤ (Q : ℝ))
    (hsx_ge_bad : 8 * (Q0 : ℝ) ^ 2 * (64 / e ^ 2 + 3) / e ≤ Real.sqrt x)
    (hM0_lt : e / 8 * Real.sqrt x < (M0 : ℝ) + 1)
    [DecidablePred (fun m : ℕ => ¬ ∀ q : ℕ, 1 ≤ q → q < Q0 → ∀ p : ℤ,
      1 / ((q : ℝ) * (Q : ℝ)) < |(x : ℝ) / (m : ℝ) ^ 2 - (p : ℝ) / (q : ℝ)|)] :
    (((Finset.Icc (M0 + 1) (Nat.sqrt x)).filter (fun m : ℕ => ¬ ∀ q : ℕ, 1 ≤ q → q < Q0 → ∀ p : ℤ,
      1 / ((q : ℝ) * (Q : ℝ)) < |(x : ℝ) / (m : ℝ) ^ 2 - (p : ℝ) / (q : ℝ)|)).card : ℝ) ≤
      e / 4 * Real.sqrt x := by
  set R := Nat.sqrt x
  let good : ℕ → Prop := fun m =>
    ∀ q : ℕ, 1 ≤ q → q < Q0 → ∀ p : ℤ,
      1 / ((q : ℝ) * (Q : ℝ)) < |(x : ℝ) / (m : ℝ) ^ 2 - (p : ℝ) / (q : ℝ)|
  change (((Finset.Icc (M0 + 1) R).filter (fun m => ¬ good m)).card : ℝ) ≤ e / 4 * Real.sqrt x
  set B_e : ℝ := 64 / e ^ 2 + 3
  have hBe_pos : 0 < B_e := by positivity
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hm_low : ∀ m ∈ Finset.Icc (M0 + 1) R, e / 8 * Real.sqrt x ≤ (m : ℝ) := by
    intro m hm
    have h1 : M0 + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h3 : (M0 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hm_high : ∀ m ∈ Finset.Icc (M0 + 1) R, (m : ℝ) ≤ Real.sqrt x := by
    intro m hm
    have h1 : m ≤ R := (Finset.mem_Icc.mp hm).2
    have h2 : (R : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (Nat.cast_nonneg R) (Nat.cast_nonneg x), sq]
      exact_mod_cast Nat.sqrt_le x
    exact le_trans (by exact_mod_cast h1) h2
  let Pmax (q : ℕ) : ℕ := Nat.ceil ((q : ℝ) * (64 / e ^ 2)) + 1
  let badPair (q p : ℕ) : Finset ℕ :=
    (Finset.Icc (M0 + 1) R).filter (fun m => |(x : ℝ) / (m : ℝ) ^ 2 - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)))
  have hsub : (Finset.Icc (M0 + 1) R).filter (fun m => ¬ good m) ⊆
      (Finset.Ico 1 Q0).biUnion (fun q => (Finset.range (Pmax q + 1)).biUnion (fun p => badPair q p)) := by
    intro m hm
    simp only [Finset.mem_filter] at hm
    have hm_mem := hm.1
    have hng := hm.2
    simp only [good, not_forall, not_lt] at hng
    obtain ⟨q, hq1, hqQ0, p, hp_le⟩ := hng
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by positivity
    have hm_l := hm_low m hm_mem
    have hm_rpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_l
    have hxm2_le : (x : ℝ) / (m : ℝ) ^ 2 ≤ 64 / e ^ 2 := by
      have hsq : (e / 8 * Real.sqrt x) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm_l 2
      have hsq2 : (e / 8 * Real.sqrt x) ^ 2 = e ^ 2 / 64 * (x : ℝ) := by
        rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg x)]; ring
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_rpos) (sq_pos_of_pos he_pos)]
      nlinarith
    have hp_nonneg : 0 ≤ p := by
      have h1 := (abs_le.mp hp_le).2
      have h2 : (p : ℝ) / (q : ℝ) ≥ (x : ℝ) / (m : ℝ) ^ 2 - 1 / ((q : ℝ) * (Q : ℝ)) := by linarith
      have hxm2_ge1 : 1 ≤ (x : ℝ) / (m : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hm_rpos), one_mul]
        have hsq := pow_le_pow_left₀ (le_of_lt hm_rpos) (hm_high m hm_mem) 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg x)] at hsq
      have hqQ : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        nlinarith
      have h3 : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by linarith
      by_contra hp_neg
      have hp_lt : (p : ℝ) < 0 := by exact_mod_cast (by omega : p < 0)
      have hdiv_neg : (p : ℝ) / (q : ℝ) < 0 := div_neg_of_neg_of_pos hp_lt hq_rpos
      linarith
    set pn : ℕ := p.toNat
    have hpn_eq : (pn : ℤ) = p := Int.toNat_of_nonneg hp_nonneg
    have hpn_le : pn ≤ Pmax q := by
      have h1 := (abs_le.mp hp_le).1
      have h2 : (p : ℝ) / (q : ℝ) ≤ 64 / e ^ 2 + 1 / ((q : ℝ) * (Q : ℝ)) := by linarith
      have h3 : (p : ℝ) ≤ (q : ℝ) * (64 / e ^ 2) + 1 / (Q : ℝ) := by
        have := (div_le_iff₀ hq_rpos).mp h2
        have heq : (64 / e ^ 2 + 1 / ((q : ℝ) * (Q : ℝ))) * (q : ℝ) =
            (q : ℝ) * (64 / e ^ 2) + 1 / (Q : ℝ) := by field_simp
        linarith
      have h4 : 1 / (Q : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hQ_pos
      have h5 : (pn : ℝ) ≤ (Nat.ceil ((q : ℝ) * (64 / e ^ 2)) : ℝ) + 1 := by
        have hpn_r : (pn : ℝ) = (p : ℝ) := by exact_mod_cast hpn_eq
        linarith [Nat.le_ceil ((q : ℝ) * (64 / e ^ 2))]
      exact_mod_cast h5
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range, badPair, Finset.mem_filter]
    refine ⟨q, ⟨hq1, hqQ0⟩, pn, by omega, hm_mem, ?_⟩
    have hpn_r : (pn : ℝ) = (p : ℝ) := by exact_mod_cast hpn_eq
    rw [hpn_r]; exact hp_le
  have hpair_card : ∀ q ∈ Finset.Ico 1 Q0, ∀ p : ℕ,
      ((badPair q p).card : ℝ) ≤ 1 + 2 * Real.sqrt x / ((q : ℝ) * (Q : ℝ)) := by
    intro q hq p
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by positivity
    by_cases hne : (badPair q p).Nonempty
    · obtain ⟨m1, hm1, hm1_min⟩ := Finset.exists_min_image (badPair q p) id hne
      obtain ⟨m2, hm2, hm2_max⟩ := Finset.exists_max_image (badPair q p) id hne
      have hsub_Icc : badPair q p ⊆ Finset.Icc m1 m2 := by
        intro m hm; simp only [Finset.mem_Icc]; exact ⟨hm1_min m hm, hm2_max m hm⟩
      have hcard_le : (badPair q p).card ≤ m2 - m1 + 1 := by
        calc (badPair q p).card ≤ (Finset.Icc m1 m2).card := Finset.card_le_card hsub_Icc
          _ = m2 + 1 - m1 := Nat.card_Icc m1 m2
          _ = m2 - m1 + 1 := by have := hm1_min m2 hm2; dsimp at this; omega
      have hm1_mem := (Finset.mem_filter.mp hm1).1
      have hm2_mem := (Finset.mem_filter.mp hm2).1
      have hm1_err := (Finset.mem_filter.mp hm1).2
      have hm2_err := (Finset.mem_filter.mp hm2).2
      have hm1_le_m2 : m1 ≤ m2 := hm1_min m2 hm2
      have hdiff_le : (x : ℝ) / (m1 : ℝ) ^ 2 - (x : ℝ) / (m2 : ℝ) ^ 2 ≤ 2 / ((q : ℝ) * (Q : ℝ)) := by
        have h1 := (abs_le.mp hm1_err).2
        have h2 := (abs_le.mp hm2_err).1
        have h12 : 1 / ((q : ℝ) * (Q : ℝ)) + 1 / ((q : ℝ) * (Q : ℝ)) = 2 / ((q : ℝ) * (Q : ℝ)) := by ring
        linarith
      have hm1_pos : (0 : ℝ) < (m1 : ℝ) := lt_of_lt_of_le (by positivity) (hm_low m1 hm1_mem)
      have hm2_pos : (0 : ℝ) < (m2 : ℝ) := lt_of_lt_of_le (by positivity) (hm_low m2 hm2_mem)
      have hm1_le_sx : (m1 : ℝ) ≤ Real.sqrt x := hm_high m1 hm1_mem
      have hm2_le_sx : (m2 : ℝ) ≤ Real.sqrt x := hm_high m2 hm2_mem
      have hdiff_ge : ((m2 : ℝ) - (m1 : ℝ)) / Real.sqrt x ≤ (x : ℝ) / (m1 : ℝ) ^ 2 - (x : ℝ) / (m2 : ℝ) ^ 2 := by
        have hfac : (x : ℝ) / (m1 : ℝ) ^ 2 - (x : ℝ) / (m2 : ℝ) ^ 2 =
            ((m2 : ℝ) - (m1 : ℝ)) * ((x : ℝ) * ((m2 : ℝ) + (m1 : ℝ)) / ((m1 : ℝ) ^ 2 * (m2 : ℝ) ^ 2)) := by
          field_simp; ring
        rw [hfac, div_eq_mul_inv]
        have hm21 : 0 ≤ (m2 : ℝ) - (m1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hm1_le_m2)
        refine mul_le_mul_of_nonneg_left ?_ hm21
        rw [inv_eq_one_div, div_le_div_iff₀ hsx_pos (by positivity)]
        have h1 : (m1 : ℝ) ^ 2 ≤ (m1 : ℝ) * Real.sqrt x := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hm1_le_sx (le_of_lt hm1_pos)
        have h2 : (m2 : ℝ) ^ 2 ≤ (x : ℝ) := by
          have := pow_le_pow_left₀ (le_of_lt hm2_pos) hm2_le_sx 2
          rwa [Real.sq_sqrt (Nat.cast_nonneg x)] at this
        have h3 : (m1 : ℝ) ^ 2 * (m2 : ℝ) ^ 2 ≤ (m1 : ℝ) * Real.sqrt x * (x : ℝ) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        have h4 : (m1 : ℝ) * Real.sqrt x * (x : ℝ) ≤ (x : ℝ) * ((m2 : ℝ) + (m1 : ℝ)) * Real.sqrt x := by
          have hle : (m1 : ℝ) ≤ (m2 : ℝ) + (m1 : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (le_of_lt hx_pos)) (le_of_lt hsx_pos)
          linarith
        linarith
      have hm2_sub_m1 : (m2 : ℝ) - (m1 : ℝ) ≤ 2 * Real.sqrt x / ((q : ℝ) * (Q : ℝ)) := by
        have h1 : ((m2 : ℝ) - (m1 : ℝ)) / Real.sqrt x ≤ 2 / ((q : ℝ) * (Q : ℝ)) := le_trans hdiff_ge hdiff_le
        have h2 := (div_le_iff₀ hsx_pos).mp h1
        linarith [show 2 / ((q : ℝ) * (Q : ℝ)) * Real.sqrt x = 2 * Real.sqrt x / ((q : ℝ) * (Q : ℝ)) by ring]
      have hcard_r : ((badPair q p).card : ℝ) ≤ ((m2 - m1 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      have hsub_r : ((m2 - m1 : ℕ) : ℝ) = (m2 : ℝ) - (m1 : ℝ) := Nat.cast_sub hm1_le_m2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hcard_bi : (((Finset.Icc (M0 + 1) R).filter (fun m => ¬ good m)).card : ℝ) ≤
      ∑ q ∈ Finset.Ico 1 Q0, ∑ p ∈ Finset.range (Pmax q + 1), ((badPair q p).card : ℝ) := by
    have hnat : ((Finset.Icc (M0 + 1) R).filter (fun m => ¬ good m)).card ≤
        ∑ q ∈ Finset.Ico 1 Q0, ∑ p ∈ Finset.range (Pmax q + 1), (badPair q p).card := by
      calc ((Finset.Icc (M0 + 1) R).filter (fun m => ¬ good m)).card
          ≤ ((Finset.Ico 1 Q0).biUnion (fun q => (Finset.range (Pmax q + 1)).biUnion (fun p => badPair q p))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ q ∈ Finset.Ico 1 Q0, ((Finset.range (Pmax q + 1)).biUnion (fun p => badPair q p)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Finset.Ico 1 Q0, ∑ p ∈ Finset.range (Pmax q + 1), (badPair q p).card :=
            Finset.sum_le_sum (fun q _ => Finset.card_biUnion_le)
    exact_mod_cast hnat
  have hsum_q : ∀ q ∈ Finset.Ico 1 Q0,
      ∑ p ∈ Finset.range (Pmax q + 1), ((badPair q p).card : ℝ) ≤
        (q : ℝ) * B_e + 2 * B_e * Real.sqrt x / (Q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by positivity
    have hPmax_le : ((Pmax q + 1 : ℕ) : ℝ) ≤ (q : ℝ) * B_e := by
      have hceil : (Nat.ceil ((q : ℝ) * (64 / e ^ 2)) : ℝ) ≤ (q : ℝ) * (64 / e ^ 2) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      simp only [Pmax, B_e]; push_cast; nlinarith
    calc ∑ p ∈ Finset.range (Pmax q + 1), ((badPair q p).card : ℝ)
        ≤ ∑ _ ∈ Finset.range (Pmax q + 1), (1 + 2 * Real.sqrt x / ((q : ℝ) * (Q : ℝ))) :=
          Finset.sum_le_sum (fun p _ => hpair_card q hq p)
      _ = ((Pmax q + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt x / ((q : ℝ) * (Q : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((q : ℝ) * B_e) * (1 + 2 * Real.sqrt x / ((q : ℝ) * (Q : ℝ))) :=
          mul_le_mul_of_nonneg_right hPmax_le (by positivity)
      _ = (q : ℝ) * B_e + 2 * B_e * Real.sqrt x / (Q : ℝ) := by field_simp
  have htot : ∑ q ∈ Finset.Ico 1 Q0, ((q : ℝ) * B_e + 2 * B_e * Real.sqrt x / (Q : ℝ)) ≤
      e / 4 * Real.sqrt x := by
    have h1 : ∑ q ∈ Finset.Ico 1 Q0, ((q : ℝ) * B_e + 2 * B_e * Real.sqrt x / (Q : ℝ)) ≤
        ∑ _ ∈ Finset.Ico 1 Q0, ((Q0 : ℝ) * B_e + 2 * B_e * Real.sqrt x / (Q : ℝ)) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hq_le : (q : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_Ico.mp hq).2
      have := mul_le_mul_of_nonneg_right hq_le (le_of_lt hBe_pos)
      linarith only [this]
    have hcard_Q0 : ((Finset.Ico 1 Q0).card : ℝ) ≤ (Q0 : ℝ) := by
      simp only [Nat.card_Ico]; exact_mod_cast (by omega : Q0 - 1 ≤ Q0)
    have h2 : ∑ _ ∈ Finset.Ico 1 Q0, ((Q0 : ℝ) * B_e + 2 * B_e * Real.sqrt x / (Q : ℝ)) ≤
        (Q0 : ℝ) ^ 2 * B_e + 2 * (Q0 : ℝ) * B_e * Real.sqrt x / (Q : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((Finset.Ico 1 Q0).card : ℝ) * ((Q0 : ℝ) * B_e + 2 * B_e * Real.sqrt x / (Q : ℝ))
          ≤ (Q0 : ℝ) * ((Q0 : ℝ) * B_e + 2 * B_e * Real.sqrt x / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_Q0 (by positivity)
        _ = (Q0 : ℝ) ^ 2 * B_e + 2 * (Q0 : ℝ) * B_e * Real.sqrt x / (Q : ℝ) := by ring
    have hA : (Q0 : ℝ) ^ 2 * B_e ≤ e / 8 * Real.sqrt x := by
      have hmul := mul_le_mul_of_nonneg_left hsx_ge_bad (by positivity : 0 ≤ e / 8)
      have heq : e / 8 * (8 * (Q0 : ℝ) ^ 2 * B_e / e) = (Q0 : ℝ) ^ 2 * B_e := by field_simp
      linarith only [hmul, heq]
    have hB : 2 * (Q0 : ℝ) * B_e * Real.sqrt x / (Q : ℝ) ≤ e / 8 * Real.sqrt x := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hQ_ge (by positivity : 0 ≤ e / 8 * Real.sqrt x)
      have heq : e / 8 * Real.sqrt x * (32 * (Q0 : ℝ) * B_e / e) =
          4 * (Q0 : ℝ) * B_e * Real.sqrt x := by field_simp; ring
      have hnn : 0 ≤ (Q0 : ℝ) * B_e * Real.sqrt x := by positivity
      linarith only [hmul, heq, hnn]
    linarith only [h1, h2, hA, hB]
  exact le_trans hcard_bi (le_trans (Finset.sum_le_sum hsum_q) htot)

/-- Elementary `o(√x)` bound for the Dirichlet sawtooth sum `∑_{m=1}^{⌊√x⌋} ψ(x/m)`. -/
lemma sum_psi_div_o_sqrt :
    ∀ ε : ℝ, 0 < ε → ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x →
      |∑ m ∈ Finset.Icc 1 (Nat.sqrt x), psi ((x : ℝ) / (m : ℝ))| ≤ ε * Real.sqrt x := by
  intro ε hε
  -- Work with ε' = min ε 1 so ε' ≤ 1
  set e : ℝ := min ε 1
  have he_pos : 0 < e := lt_min hε zero_lt_one
  have he_le1 : e ≤ 1 := min_le_right ε 1
  have he_leε : e ≤ ε := min_le_left ε 1
  -- Fixed constants Q0 and Q depending only on e
  set Q0 : ℕ := Nat.ceil (40 / e) + 1
  have hQ0_pos : 1 ≤ Q0 := by omega
  have hQ0_ge : 40 / e ≤ (Q0 : ℝ) := by
    have h1 : 40 / e ≤ (Nat.ceil (40 / e) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (40 / e) : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (by omega : Nat.ceil (40 / e) ≤ Q0)
    linarith
  set B_e : ℝ := 64 / e ^ 2 + 3
  have hBe_pos : 0 < B_e := by positivity
  set Q : ℕ := Nat.ceil (32 * (Q0 : ℝ) * B_e / e) + Q0 + 10
  have hQ_pos : 1 ≤ Q := by omega
  have hQ_ge_Q0 : Q0 ≤ Q := by omega
  have hQ_ge : 32 * (Q0 : ℝ) * B_e / e ≤ (Q : ℝ) := by
    have h1 : 32 * (Q0 : ℝ) * B_e / e ≤ (Nat.ceil (32 * (Q0 : ℝ) * B_e / e) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (32 * (Q0 : ℝ) * B_e / e) : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (32 * (Q0 : ℝ) * B_e / e) ≤ Q)
    linarith
  -- Choose X0 large enough so that for all x ≥ X0:
  -- 1) (e / 8) * √x ≥ 2
  -- 2) (Q : ℝ) ≤ (e / 8) * √x
  -- 3) (Q0 : ℝ)^2 * B_e ≤ (e / 8) * √x
  -- 4) (512 * (Q : ℝ)^2 / e^3) / √x ≤ 1 / (Q : ℝ)
  set S0 : ℝ := max (16 / e) (max (8 * (Q : ℝ) / e)
    (max (8 * (Q0 : ℝ) ^ 2 * B_e / e) (512 * (Q : ℝ) ^ 3 / e ^ 3)))
  have hS0_pos : 0 < S0 := lt_of_lt_of_le (by positivity : 0 < 16 / e) (le_max_left _ _)
  refine ⟨Nat.ceil (S0 ^ 2) + 100, fun x hx => ?_⟩
  have hsx_ge : S0 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (le_of_lt hS0_pos) (Nat.cast_nonneg x)]
    have h1 : S0 ^ 2 ≤ (Nat.ceil (S0 ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (S0 ^ 2) : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : Nat.ceil (S0 ^ 2) ≤ x)
    linarith
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le hS0_pos hsx_ge
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : 100 ≤ x := by omega
    positivity
  set R : ℕ := Nat.sqrt x
  set M0 : ℕ := Nat.floor (e / 8 * Real.sqrt x)
  have hM0_ge2 : 2 ≤ M0 := by
    have h1 : 16 / e ≤ Real.sqrt x := le_trans (le_max_left _ _) hsx_ge
    have h2 : 2 ≤ e / 8 * Real.sqrt x := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ e / 8)
      have heq : e / 8 * (16 / e) = 2 := by field_simp; ring
      linarith
    exact Nat.le_floor h2
  have hM0_le_R : M0 ≤ R := by
    have h1 : (M0 : ℝ) ≤ e / 8 * Real.sqrt x := Nat.floor_le (by positivity)
    have h2 : e / 8 * Real.sqrt x ≤ Real.sqrt x := by nlinarith
    have h3 : (M0 : ℝ) ^ 2 ≤ (x : ℝ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg M0) (le_trans h1 h2) 2
      rw [Real.sq_sqrt (Nat.cast_nonneg x)] at hsq
      exact hsq
    have h4 : M0 * M0 ≤ x := by rw [← sq]; exact_mod_cast h3
    exact Nat.le_sqrt.mpr h4
  -- Split sum at M0
  have hsplit : Finset.Icc 1 R = Finset.Icc 1 M0 ∪ Finset.Icc (M0 + 1) R := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp at hm ⊢; omega)]
  have hpart_small : |∑ m ∈ Finset.Icc 1 M0, psi ((x : ℝ) / (m : ℝ))| ≤ e / 8 * Real.sqrt x := by
    calc |∑ m ∈ Finset.Icc 1 M0, psi ((x : ℝ) / (m : ℝ))|
        ≤ ∑ m ∈ Finset.Icc 1 M0, |psi ((x : ℝ) / (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 M0, (1 / 2 : ℝ) := Finset.sum_le_sum (fun m _ => abs_psi_le _)
      _ = (M0 : ℝ) * (1 / 2) := by simp [Nat.card_Icc]
      _ ≤ (M0 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M0]
      _ ≤ e / 8 * Real.sqrt x := Nat.floor_le (by positivity)
  -- Define bad m ∈ [M0 + 1, R]: ∃ 1 ≤ q < Q0, ∃ p ∈ ℤ, |x/m^2 - p/q| ≤ 1/(q*Q)
  let good : ℕ → Prop := fun m =>
    ∀ q : ℕ, 1 ≤ q → q < Q0 → ∀ p : ℤ, 1 / ((q : ℝ) * (Q : ℝ)) < |(x : ℝ) / (m : ℝ) ^ 2 - (p : ℝ) / (q : ℝ)|
  classical
  -- Step 1: Bound the number of bad m in Icc (M0 + 1) R
  have hbad_card : (((Finset.Icc (M0 + 1) R).filter (fun m => ¬ good m)).card : ℝ) ≤
      e / 4 * Real.sqrt x := by
    have hS3 : 8 * (Q0 : ℝ) ^ 2 * B_e / e ≤ Real.sqrt x :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hsx_ge)
    have hM0_lt : e / 8 * Real.sqrt x < (M0 : ℝ) + 1 := Nat.lt_floor_add_one _
    exact bad_m_card_le e he_pos Q0 Q x M0 hQ0_pos hQ_pos hx_pos hQ_ge hS3 hM0_lt
  -- Step 2: Apply greedy_block_sum_le on Icc (M0 + 1) R with η = e / 4
  have hpart_large : |∑ m ∈ Finset.Icc (M0 + 1) R, psi ((x : ℝ) / (m : ℝ))| ≤
      e / 4 * ((R + 1 - (M0 + 1) : ℕ) : ℝ) +
        (((Finset.Icc (M0 + 1) R).filter (fun m => ¬ good m)).card : ℝ) + (Q : ℝ) := by
    refine greedy_block_sum_le (fun m => psi ((x : ℝ) / (m : ℝ))) good (M0 + 1) R Q (e / 4)
      (by positivity) (fun m => abs_psi_le _) ?_
    intro m hm1 hmQ hgm
    obtain ⟨p, q, hq1, hqQ, hgcd, happrox⟩ := dirichlet_approx ((x : ℝ) / (m : ℝ) ^ 2) Q hQ_pos
    have hq_ge_Q0 : Q0 ≤ q := by
      by_contra hlt
      have := hgm q hq1 (by omega) p
      linarith
    refine ⟨q, hq1, hqQ, ?_⟩
    -- Express x / (m + j) = x / m - j * p / q + err j
    let err : ℕ → ℝ := fun j =>
      ((x : ℝ) / ((m + j : ℕ) : ℝ) - ((x : ℝ) / (m : ℝ) - (j : ℝ) * ((x : ℝ) / (m : ℝ) ^ 2))) +
      (j : ℝ) * ((p : ℝ) / (q : ℝ) - (x : ℝ) / (m : ℝ) ^ 2)
    have hterm_eq : ∀ j ∈ Finset.range q,
        psi ((x : ℝ) / ((m + j : ℕ) : ℝ)) =
        psi ((x : ℝ) / (m : ℝ) - (j : ℝ) * (p : ℝ) / (q : ℝ) + err j) := by
      intro j _
      congr 1; dsimp [err]; ring
    rw [Finset.sum_congr rfl hterm_eq]
    have hm_low : e / 8 * Real.sqrt x ≤ (m : ℝ) := by
      have h2 : e / 8 * Real.sqrt x < (M0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (M0 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_low
    have hδ_bound : (x : ℝ) * (Q : ℝ) ^ 2 / (m : ℝ) ^ 3 ≤ 1 / (Q : ℝ) := by
      have hcube : (e / 8 * Real.sqrt x) ^ 3 ≤ (m : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hm_low 3
      have hcube_eq : (e / 8 * Real.sqrt x) ^ 3 = e ^ 3 / 512 * ((x : ℝ) * Real.sqrt x) := by
        have hsq : Real.sqrt x ^ 2 = (x : ℝ) := Real.sq_sqrt (Nat.cast_nonneg x)
        calc (e / 8 * Real.sqrt x) ^ 3 = (e / 8) ^ 3 * (Real.sqrt x ^ 2 * Real.sqrt x) := by ring
          _ = e ^ 3 / 512 * ((x : ℝ) * Real.sqrt x) := by rw [hsq]; ring
      have hS4 : 512 * (Q : ℝ) ^ 3 / e ^ 3 ≤ Real.sqrt x :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hsx_ge)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (x : ℝ) * (Q : ℝ) ^ 2 * (Q : ℝ) ≤ (e ^ 3 / 512) * ((x : ℝ) * Real.sqrt x) := by
        have hmul := mul_le_mul_of_nonneg_left hS4 (by positivity : 0 ≤ e ^ 3 / 512 * (x : ℝ))
        have heq : e ^ 3 / 512 * (x : ℝ) * (512 * (Q : ℝ) ^ 3 / e ^ 3) = (x : ℝ) * (Q : ℝ) ^ 2 * (Q : ℝ) := by
          field_simp
        linarith
      linarith
    have herr : ∀ j < q, |err j| ≤ 2 / (Q : ℝ) := by
      intro j hj
      have hj_le_q : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hj
      have hj_le_Q : (j : ℝ) ≤ (Q : ℝ) := le_trans hj_le_q (by exact_mod_cast hqQ)
      have hA : |(x : ℝ) / ((m + j : ℕ) : ℝ) - ((x : ℝ) / (m : ℝ) - (j : ℝ) * ((x : ℝ) / (m : ℝ) ^ 2))| ≤
          1 / (Q : ℝ) := by
        have heq : (x : ℝ) / ((m + j : ℕ) : ℝ) - ((x : ℝ) / (m : ℝ) - (j : ℝ) * ((x : ℝ) / (m : ℝ) ^ 2)) =
            (x : ℝ) * (j : ℝ) ^ 2 / ((m : ℝ) ^ 2 * ((m : ℝ) + (j : ℝ))) := by
          push_cast; field_simp; ring
        rw [heq, abs_of_nonneg (by positivity)]
        calc (x : ℝ) * (j : ℝ) ^ 2 / ((m : ℝ) ^ 2 * ((m : ℝ) + (j : ℝ)))
            ≤ (x : ℝ) * (Q : ℝ) ^ 2 / ((m : ℝ) ^ 2 * (m : ℝ)) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le_Q 2) (le_of_lt hx_pos))
                (by positivity) (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) j]) (sq_nonneg _))
          _ = (x : ℝ) * (Q : ℝ) ^ 2 / (m : ℝ) ^ 3 := by ring
          _ ≤ 1 / (Q : ℝ) := hδ_bound
      have hB : |(j : ℝ) * ((p : ℝ) / (q : ℝ) - (x : ℝ) / (m : ℝ) ^ 2)| ≤ 1 / (Q : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_sub_comm]
        calc (j : ℝ) * |(x : ℝ) / (m : ℝ) ^ 2 - (p : ℝ) / (q : ℝ)|
            ≤ (q : ℝ) * (1 / ((q : ℝ) * (Q : ℝ))) :=
              mul_le_mul hj_le_q happrox (abs_nonneg _) (by positivity)
          _ = 1 / (Q : ℝ) := by field_simp
      have htri := abs_add_le
        ((x : ℝ) / ((m + j : ℕ) : ℝ) - ((x : ℝ) / (m : ℝ) - (j : ℝ) * ((x : ℝ) / (m : ℝ) ^ 2)))
        ((j : ℝ) * ((p : ℝ) / (q : ℝ) - (x : ℝ) / (m : ℝ) ^ 2))
      have h12 : 1 / (Q : ℝ) + 1 / (Q : ℝ) = 2 / (Q : ℝ) := by ring
      linarith
    have hδ1 : 2 / (Q : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (10 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 10 ≤ Q)
      linarith
    have hap := abs_sum_psi_perturbed_ap ((x : ℝ) / (m : ℝ)) p q hq1 hgcd err (2 / (Q : ℝ))
      (by positivity) hδ1 herr
    refine le_trans hap ?_
    -- Show 3 * q * (2 / Q) + 5 / 2 ≤ (e / 4) * q
    have hq_ge_Q0_r : (Q0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_Q0
    have h1 : 3 * (q : ℝ) * (2 / (Q : ℝ)) ≤ (e / 8) * (q : ℝ) := by
      have hQ_ge48 : 48 / e ≤ (Q : ℝ) := by
        have hBe_ge3 : 3 ≤ B_e := by simp only [B_e]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 64) (sq_nonneg e)]
        have hQ0_ge1 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        have h48 : 48 / e ≤ 32 * (Q0 : ℝ) * B_e / e := by
          rw [div_le_div_iff₀ he_pos he_pos]
          have h96 : (96 : ℝ) ≤ 32 * (Q0 : ℝ) * B_e := by nlinarith
          have := mul_le_mul_of_nonneg_right h96 (le_of_lt he_pos)
          linarith
        linarith
      have h6 : 6 / (Q : ℝ) ≤ e / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hQ_ge48 (by positivity : 0 ≤ e / 8)
        have heq : e / 8 * (48 / e) = 6 := by field_simp; ring
        linarith
      have h6q := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ (q : ℝ))
      have heq : 3 * (q : ℝ) * (2 / (Q : ℝ)) = 6 / (Q : ℝ) * (q : ℝ) := by ring
      linarith
    have h2 : (5 / 2 : ℝ) ≤ (e / 8) * (q : ℝ) := by
      have h40 : 40 / e ≤ (q : ℝ) := le_trans hQ0_ge hq_ge_Q0_r
      have := mul_le_mul_of_nonneg_left h40 (by positivity : 0 ≤ e / 8)
      have heq : e / 8 * (40 / e) = 5 := by field_simp; ring
      linarith
    linarith
  -- Combine hpart_small, hpart_large, hbad_card, and Q ≤ (e / 8) * √x
  have hQ_le : (Q : ℝ) ≤ e / 8 * Real.sqrt x := by
    have hS2 : 8 * (Q : ℝ) / e ≤ Real.sqrt x :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hsx_ge)
    have hmul := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ e / 8)
    have heq : e / 8 * (8 * (Q : ℝ) / e) = (Q : ℝ) := by field_simp
    linarith
  have hlen_le : ((R + 1 - (M0 + 1) : ℕ) : ℝ) ≤ Real.sqrt x := by
    have h1 : R + 1 - (M0 + 1) ≤ R := by omega
    have h2 : (R : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (Nat.cast_nonneg R) (Nat.cast_nonneg x), sq]
      exact_mod_cast Nat.sqrt_le x
    exact le_trans (by exact_mod_cast h1) h2
  have htri := abs_add_le (∑ m ∈ Finset.Icc 1 M0, psi ((x : ℝ) / (m : ℝ)))
    (∑ m ∈ Finset.Icc (M0 + 1) R, psi ((x : ℝ) / (m : ℝ)))
  have hlen_mul : e / 4 * ((R + 1 - (M0 + 1) : ℕ) : ℝ) ≤ e / 4 * Real.sqrt x :=
    mul_le_mul_of_nonneg_left hlen_le (by positivity)
  have he_mul : e * Real.sqrt x ≤ ε * Real.sqrt x :=
    mul_le_mul_of_nonneg_right he_leε (le_of_lt hsx_pos)
  linarith

/-- Uniform `o(√n)` bound on `max_{1 ≤ d ≤ n} |Fsum(d)|`. -/
lemma Fsum_o_sqrt :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∀ d ∈ Finset.Icc 1 n, |Fsum d| ≤ ε * Real.sqrt n := by
  intro ε hε
  obtain ⟨X1, hX1⟩ := sum_psi_div_o_sqrt (ε / 10) (by positivity)
  -- Also ensure 20 * log d + 50 ≤ (ε / 10) * √d for d ≥ X2
  -- Note: log t ≤ 2 * t^(1/4) or simply log t ≤ √t / (200 / ε) — use log(u) ≤ u - 1 on u = √d * δ!
  set δ : ℝ := ε / 400
  have hδ_pos : 0 < δ := by positivity
  set X2 : ℕ := max (2 * X1 + 20) (max (Nat.ceil ((2000 / ε) ^ 2) + 1) (Nat.ceil ((40 / (δ * δ)) ^ 2) + 1))
  -- For d < X2, |Fsum d| is bounded by a finite constant C0
  set C0 : ℝ := ∑ d ∈ Finset.Icc 1 X2, |Fsum d|
  have hC0_nonneg : 0 ≤ C0 := Finset.sum_nonneg (fun d _ => abs_nonneg _)
  refine ⟨max X2 (Nat.ceil ((C0 / ε) ^ 2) + 1), fun n hn d hd => ?_⟩
  have hd_le_n : d ≤ n := (Finset.mem_Icc.mp hd).2
  have hsd_le_sn : Real.sqrt d ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hd_le_n)
  by_cases hd_small : d ≤ X2
  · have hFd_le_C0 : |Fsum d| ≤ C0 :=
      Finset.single_le_sum (fun k _ => abs_nonneg (Fsum k))
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, hd_small⟩)
    have hsn : C0 / ε ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]
      have h1 : (C0 / ε) ^ 2 ≤ (Nat.ceil ((C0 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((C0 / ε) ^ 2) : ℝ) ≤ (n : ℝ) := by
        have : Nat.ceil ((C0 / ε) ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
        exact_mod_cast (by omega : Nat.ceil ((C0 / ε) ^ 2) ≤ n)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsn (le_of_lt hε)
    have heq : ε * (C0 / ε) = C0 := by field_simp
    linarith
  · have hd_ge : X2 ≤ d := by omega
    have hd16 : 16 ≤ d := by omega
    have hd_X1 : X1 ≤ d := by omega
    have hd2_X1 : X1 ≤ d / 2 := by omega
    have hF_le := abs_Fsum_le_psi_sums d hd16
    have hS1 := hX1 d hd_X1
    have hS2 := hX1 (d / 2) hd2_X1
    have hsd2_le : Real.sqrt ((d / 2 : ℕ) : ℝ) ≤ Real.sqrt d :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self d 2)
    -- Bound 50 ≤ (ε / 10) * √d
    have hsd_ge1 : 2000 / ε ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg d)]
      have h1 : (2000 / ε) ^ 2 ≤ (Nat.ceil ((2000 / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ((2000 / ε) ^ 2) + 1 ≤ d :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd_ge
      have h3 : (Nat.ceil ((2000 / ε) ^ 2) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2000 / ε) ^ 2) ≤ d)
      linarith
    have h50 : 50 ≤ ε / 10 * Real.sqrt d := by
      have := mul_le_mul_of_nonneg_left hsd_ge1 (by positivity : 0 ≤ ε / 10)
      have heq : ε / 10 * (2000 / ε) = 200 := by field_simp; ring
      linarith
    -- Bound 20 * log d ≤ (ε / 10) * √d using log(d^(1/4)) ≤ d^(1/4) i.e. 4 * log(√(√d)) ≤ 4 * √(√d)
    have hlog_le : 20 * Real.log d ≤ ε / 10 * Real.sqrt d := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
      have hlog4 : Real.log d = 4 * Real.log (Real.sqrt (Real.sqrt d)) := by
        rw [Real.log_sqrt (le_of_lt hsd_pos), Real.log_sqrt (le_of_lt hd_pos)]; ring
      have hlog_lt : Real.log (Real.sqrt (Real.sqrt d)) ≤ Real.sqrt (Real.sqrt d) := by
        have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hsd_pos)
        linarith
      have hsd_ge2 : 40 / (δ * δ) ≤ Real.sqrt d := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg d)]
        have h1 : (40 / (δ * δ)) ^ 2 ≤ (Nat.ceil ((40 / (δ * δ)) ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil ((40 / (δ * δ)) ^ 2) + 1 ≤ d :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd_ge
        have h3 : (Nat.ceil ((40 / (δ * δ)) ^ 2) : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((40 / (δ * δ)) ^ 2) ≤ d)
        linarith
      -- 80 * √(√d) ≤ (ε / 10) * √d  ↔  (800 / ε)^2 ≤ √d, and 40 / δ^2 = 40 * 160000 / ε^2 ≥ (800 / ε)^2!
      have h800 : (800 / ε) ^ 2 ≤ Real.sqrt d := by
        have : (800 / ε) ^ 2 ≤ 40 / (δ * δ) := by
          simp only [δ]; field_simp; norm_num
        linarith
      have hss : 800 / ε ≤ Real.sqrt (Real.sqrt d) := by
        rw [Real.le_sqrt (by positivity) (le_of_lt hsd_pos)]; exact h800
      have hmul : 80 * Real.sqrt (Real.sqrt d) ≤ ε / 10 * Real.sqrt d := by
        have h1 := mul_le_mul_of_nonneg_right hss (le_of_lt (Real.sqrt_pos.mpr hsd_pos))
        rw [Real.mul_self_sqrt (le_of_lt hsd_pos)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 10)
        have heq : ε / 10 * (800 / ε * Real.sqrt (Real.sqrt d)) = 80 * Real.sqrt (Real.sqrt d) := by
          field_simp; ring
        linarith
      linarith
    have hS2' : |∑ m ∈ Finset.Icc 1 (d / 2).sqrt, psi (((d / 2 : ℕ) : ℝ) / (m : ℝ))| ≤ ε / 10 * Real.sqrt d :=
      le_trans hS2 (mul_le_mul_of_nonneg_left hsd2_le (by positivity))
    have hFd : |Fsum d| ≤ ε * Real.sqrt d := by linarith only [hF_le, hS1, hS2', h50, hlog_le]
    exact le_trans hFd (mul_le_mul_of_nonneg_left hsd_le_sn (le_of_lt hε))

/-! ### Part 5: Main asymptotic theorem -/

theorem main_asymp :
    (fun n : ℕ => ((OMA.S_oeis_a330445.a n : ℚ) : ℝ)) ~[atTop]
      (fun n : ℕ => ((n - 1).factorial : ℝ) / (Real.log 2) ^ (n - 1)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    obtain ⟨N1, hN1⟩ := peak_c_le_const_div_sqrt
    obtain ⟨N2, hN2⟩ := Fsum_o_sqrt (ε * Real.log 2 / 400) (by positivity)
    set N3 : ℕ := Nat.ceil ((8 / ε) ^ 2) + 10
    refine ⟨max (max N1 N2) (max N3 1000000), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_big : 1000000 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    set target : ℝ := ((n - 1).factorial : ℝ) / (Real.log 2) ^ (n - 1)
    have htarg_pos : 0 < target := by positivity
    rw [Real.dist_eq]
    simp only [Pi.div_apply]
    have hdiv_eq : ((OMA.S_oeis_a330445.a n : ℚ) : ℝ) / target - 1 =
        (((OMA.S_oeis_a330445.a n : ℚ) : ℝ) - Real.log 2 * T1 n) / target +
        (Real.log 2 * T1 n - target) / target := by
      field_simp; ring
    rw [hdiv_eq]
    -- Part A: |a(n) - log 2 * T1(n)| / target < ε / 2
    have hA : |(((OMA.S_oeis_a330445.a n : ℚ) : ℝ) - Real.log 2 * T1 n) / target| ≤ ε / 2 := by
      rw [abs_div, abs_of_pos htarg_pos, abel_summation n (by omega)]
      obtain ⟨d0, hd0_mem, _, htv⟩ := total_variation_c_le n (by omega)
      have hpeak : (c n d0 : ℝ) ≤ 50 * T1 n / Real.sqrt n := hN1 n hn1 d0 hd0_mem
      have hFmax : ∀ d ∈ Finset.Icc 1 n, |Fsum d| ≤ (ε * Real.log 2 / 400) * Real.sqrt n :=
        hN2 n hn2
      have habs_abel : |(c n n : ℝ) * Fsum n +
          ∑ d ∈ Finset.Icc 1 (n - 1), ((c n d : ℝ) - (c n (d + 1) : ℝ)) * Fsum d| ≤
          ((c n n : ℝ) + ∑ d ∈ Finset.Icc 1 (n - 1), |(c n d : ℝ) - (c n (d + 1) : ℝ)|) *
            ((ε * Real.log 2 / 400) * Real.sqrt n) := by
        have h1 := abs_add_le ((c n n : ℝ) * Fsum n)
          (∑ d ∈ Finset.Icc 1 (n - 1), ((c n d : ℝ) - (c n (d + 1) : ℝ)) * Fsum d)
        have h2 := Finset.abs_sum_le_sum_abs
          (fun d => ((c n d : ℝ) - (c n (d + 1) : ℝ)) * Fsum d) (Finset.Icc 1 (n - 1))
        have h3 : |(c n n : ℝ) * Fsum n| ≤ (c n n : ℝ) * ((ε * Real.log 2 / 400) * Real.sqrt n) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hFmax n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) (Nat.cast_nonneg _)
        have h4 : ∑ d ∈ Finset.Icc 1 (n - 1), |((c n d : ℝ) - (c n (d + 1) : ℝ)) * Fsum d| ≤
            (∑ d ∈ Finset.Icc 1 (n - 1), |(c n d : ℝ) - (c n (d + 1) : ℝ)|) *
              ((ε * Real.log 2 / 400) * Real.sqrt n) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun d hd => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hFmax d (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, by have := (Finset.mem_Icc.mp hd).2; omega⟩))
            (abs_nonneg _)
        linarith
      have hprod : |(c n n : ℝ) * Fsum n +
          ∑ d ∈ Finset.Icc 1 (n - 1), ((c n d : ℝ) - (c n (d + 1) : ℝ)) * Fsum d| ≤
          (ε / 4) * (Real.log 2 * T1 n) := by
        have hsn_ne : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        calc |(c n n : ℝ) * Fsum n +
              ∑ d ∈ Finset.Icc 1 (n - 1), ((c n d : ℝ) - (c n (d + 1) : ℝ)) * Fsum d|
            ≤ (2 * (c n d0 : ℝ)) * ((ε * Real.log 2 / 400) * Real.sqrt n) :=
              le_trans habs_abel (mul_le_mul_of_nonneg_right htv (by positivity))
          _ ≤ (2 * (50 * T1 n / Real.sqrt n)) * ((ε * Real.log 2 / 400) * Real.sqrt n) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (ε / 4) * (Real.log 2 * T1 n) := by field_simp [hsn_ne]; ring
      have hT1_up : Real.log 2 * T1 n ≤ 1.01 * target := by
        obtain ⟨_, hup, _, _⟩ := T1_ratio_bounds n hn_big
        have hpow : Real.log 2 ^ n = Real.log 2 ^ (n - 1) * Real.log 2 := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        have heq : Real.log 2 * (((n - 1).factorial : ℝ) / Real.log 2 ^ n) = target := by
          simp only [target]; rw [hpow]; field_simp
        have hmul := mul_le_mul_of_nonneg_left hup (le_of_lt hlog2_pos)
        linarith [show Real.log 2 * (1.01 * (((n - 1).factorial : ℝ) / Real.log 2 ^ n)) =
          1.01 * (Real.log 2 * (((n - 1).factorial : ℝ) / Real.log 2 ^ n)) by ring]
      rw [div_le_iff₀ htarg_pos]
      have h1 : (ε / 4) * (Real.log 2 * T1 n) ≤ (ε / 4) * (1.01 * target) :=
        mul_le_mul_of_nonneg_left hT1_up (by positivity)
      have h2 : (ε / 4) * (1.01 * target) ≤ (ε / 2) * target := by
        have : (ε / 4) * (1.01 * target) = (1.01 / 4) * (ε * target) := by ring
        have : (ε / 2) * target = (1 / 2) * (ε * target) := by ring
        have hnn : 0 ≤ ε * target := mul_nonneg (le_of_lt hε) (le_of_lt htarg_pos)
        linarith
      linarith only [hprod, h1, h2]
    -- Part B: |log 2 * T1(n) - target| / target < ε / 2
    have hB : |(Real.log 2 * T1 n - target) / target| < ε / 2 := by
      have hT1_err := abs_T1_sub_asymp_le n (by omega)
      have hpow : Real.log 2 ^ n = Real.log 2 ^ (n - 1) * Real.log 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hrew : Real.log 2 * T1 n - target =
          Real.log 2 * (T1 n - ((n - 1).factorial : ℝ) / Real.log 2 ^ n) := by
        simp only [target]; rw [hpow]; field_simp
      rw [hrew, abs_div, abs_mul, abs_of_pos hlog2_pos, abs_of_pos htarg_pos]
      have h1 : Real.log 2 * |T1 n - ((n - 1).factorial : ℝ) / Real.log 2 ^ n| / target ≤
          2 * Real.log 2 / Real.sqrt ((n : ℝ) - 1) := by
        rw [div_le_div_iff₀ htarg_pos (by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          exact Real.sqrt_pos.mpr (by linarith))]
        have hmul := mul_le_mul_of_nonneg_left hT1_err (le_of_lt hlog2_pos)
        have hsr_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
          linarith)
        have heq : 2 * ((n - 1).factorial : ℝ) / (Real.log 2 ^ (n - 1) * Real.sqrt ((n : ℝ) - 1)) *
            Real.sqrt ((n : ℝ) - 1) = 2 * target := by
          simp only [target]; field_simp
        have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT1_err (le_of_lt hsr_pos))
          (le_of_lt hlog2_pos)
        rw [heq] at hmul2
        have h1' : Real.log 2 * |T1 n - ((n - 1).factorial : ℝ) / Real.log 2 ^ n| * Real.sqrt ((n : ℝ) - 1) =
            Real.log 2 * (|T1 n - ((n - 1).factorial : ℝ) / Real.log 2 ^ n| * Real.sqrt ((n : ℝ) - 1)) := by ring
        have h2t : Real.log 2 * (2 * target) = 2 * Real.log 2 * target := by ring
        linarith only [hmul2, h1', h2t]
      have hsr_gt : 8 / ε < Real.sqrt ((n : ℝ) - 1) := by
        rw [Real.lt_sqrt (by positivity)]
        have h1' : (8 / ε) ^ 2 ≤ (Nat.ceil ((8 / ε) ^ 2) : ℝ) := Nat.le_ceil _
        have h2' : (Nat.ceil ((8 / ε) ^ 2) : ℝ) + 1 < (n : ℝ) - 1 := by
          have : Nat.ceil ((8 / ε) ^ 2) + 10 ≤ n := hn3
          have : (Nat.ceil ((8 / ε) ^ 2) : ℝ) + 10 ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have h2 : 2 * Real.log 2 / Real.sqrt ((n : ℝ) - 1) < ε / 2 := by
        have hsr_pos : 0 < Real.sqrt ((n : ℝ) - 1) := lt_trans (by positivity) hsr_gt
        rw [div_lt_iff₀ hsr_pos]
        have hmul := mul_lt_mul_of_pos_left hsr_gt (by positivity : 0 < ε / 2)
        have heq : ε / 2 * (8 / ε) = 4 := by field_simp; ring
        linarith
      linarith
    have htri := abs_add_le
      ((((OMA.S_oeis_a330445.a n : ℚ) : ℝ) - Real.log 2 * T1 n) / target)
      ((Real.log 2 * T1 n - target) / target)
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    exact ne_of_gt (by positivity)

end OMA.A330445Proof

open OMA.A330445Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a330445.main :=
  main_asymp
