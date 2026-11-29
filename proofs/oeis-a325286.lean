import OMAStatements.S_oeis_a325286

/-!
# Proof of `oeis-a325286`

We prove that if `a : ℕ → ℤ` with `a 0 = 1` and `B : PowerSeries ℚ` satisfies `B * A = 1`
(where `A = ∑ a_k X^k`) and `∑_{n ≥ 0} [X^k]((1 + X)^(n(n-1)/2) B^n) / 2^(n+1) = δ_{k,0}`,
then `a k % 3 = 1` if the base-3 expansion of `k` has no digit `2`, and `0` otherwise.

The proof proceeds in three steps:
1. For any `f : ℕ → ℤ` annihilated by `Δ^(D+1)`, `∑_{n ≥ 0} f(n) / 2^(n+1) = ∑_{r ≤ D} Δ^r f(0)`.
2. For every `j ≥ 1`, `3 ∣ ∑_{r ≤ 2j} Δ^r (n ↦ C(n^2, j))(0)`, proved by comparing the
   rational generating functions of `f(n) = C(n^2, j)` and `f(-n) = f(n)` at `X = -1`.
3. Lifting `B` to `PowerSeries ℤ` and comparing with the inverse `B0` of the Cantor power
   series `A0` in `PowerSeries (ZMod 3)` (which satisfies `B0^2 = 1 + X`), strong induction
   on `k` shows `B ≡ B0 (mod 3)`, hence `A ≡ A0 (mod 3)`.
-/

open scoped BigOperators
open PowerSeries Polynomial Filter Topology Finset

namespace OMA.P_oeis_a325286

/-! ### Part 1: Exact evaluation of `∑_{n ≥ 0} f(n) / 2^(n+1)` via forward differences -/

private lemma partial_sum_choose_succ (r N : ℕ) :
    ∑ n ∈ range N, (Nat.choose n (r + 1) : ℝ) / 2 ^ (n + 1) =
      (∑ n ∈ range N, (Nat.choose n r : ℝ) / 2 ^ (n + 1)) -
        (Nat.choose N (r + 1) : ℝ) / 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

private lemma tendsto_choose_div_two_pow (k : ℕ) :
    Tendsto (fun N : ℕ => (Nat.choose N k : ℝ) / 2 ^ N) atTop (𝓝 0) := by
  have h_le : ∀ N : ℕ, (Nat.choose N k : ℝ) / 2 ^ N ≤ (N : ℝ) ^ k / 2 ^ N := by
    intro N
    gcongr
    have h1 : Nat.choose N k ≤ N ^ k := by
      calc Nat.choose N k ≤ k.factorial * Nat.choose N k :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
        _ = N.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose N k).symm
        _ ≤ N ^ k := Nat.descFactorial_le_pow N k
    exact_mod_cast h1
  refine squeeze_zero (fun N => by positivity) h_le ?_
  simpa using tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)

private lemma hasSum_choose_div_two_pow (r : ℕ) :
    HasSum (fun n : ℕ => (Nat.choose n r : ℝ) / 2 ^ (n + 1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  induction r with
  | zero =>
    have h_eq : ∀ N : ℕ, ∑ n ∈ range N, (Nat.choose n 0 : ℝ) / 2 ^ (n + 1) = 1 - (1 / 2 : ℝ) ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih]
        simp only [Nat.choose_zero_right, Nat.cast_one]
        have hdiv : (1 : ℝ) / 2 ^ (N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2) := by
          rw [one_div_pow, pow_succ]
          ring
        rw [hdiv]
        ring
    simp_rw [h_eq]
    have h0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub h0
  | succ r ih =>
    simp_rw [partial_sum_choose_succ]
    simpa using ih.sub (tendsto_choose_div_two_pow (r + 1))

private def fwdDiff (f : ℕ → ℤ) : ℕ → ℤ := fun n => f (n + 1) - f n

private lemma fwdDiff_add (f g : ℕ → ℤ) :
    fwdDiff (fun n => f n + g n) = fun n => fwdDiff f n + fwdDiff g n := by
  ext n; simp [fwdDiff]; ring

private lemma fwdDiff_sub (f g : ℕ → ℤ) :
    fwdDiff (fun n => f n - g n) = fun n => fwdDiff f n - fwdDiff g n := by
  ext n; simp [fwdDiff]; ring

private lemma fwdDiff_mul_const (c : ℤ) (f : ℕ → ℤ) :
    fwdDiff (fun n => f n * c) = fun n => fwdDiff f n * c := by
  ext n; simp [fwdDiff]; ring

private lemma fwdDiff_iterate_add (r : ℕ) (f g : ℕ → ℤ) :
    fwdDiff^[r] (fun n => f n + g n) = fun n => fwdDiff^[r] f n + fwdDiff^[r] g n := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    rw [fwdDiff_add, ih]

private lemma fwdDiff_iterate_sub (r : ℕ) (f g : ℕ → ℤ) :
    fwdDiff^[r] (fun n => f n - g n) = fun n => fwdDiff^[r] f n - fwdDiff^[r] g n := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    rw [fwdDiff_sub, ih]

private lemma fwdDiff_iterate_mul_const (r : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    fwdDiff^[r] (fun n => f n * c) = fun n => fwdDiff^[r] f n * c := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply]
    rw [fwdDiff_mul_const, ih]

private lemma fwdDiff_iterate_zero (r : ℕ) :
    fwdDiff^[r] (fun _ => (0 : ℤ)) = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    ext n; simp [fwdDiff]

private lemma fwdDiff_iterate_sum {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → ℕ → ℤ) :
    fwdDiff^[r] (fun n => ∑ i ∈ s, f i n) = fun n => ∑ i ∈ s, fwdDiff^[r] (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact fwdDiff_iterate_zero r
  | insert a s ha ih =>
    have h1 : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
      ext n; exact sum_insert ha
    rw [h1, fwdDiff_iterate_add, ih]
    ext n; rw [sum_insert ha]

private lemma fwdDiff_iterate_congr_mod {f g : ℕ → ℤ}
    (h : ∀ n, (f n : ZMod 3) = (g n : ZMod 3)) (r n : ℕ) :
    (fwdDiff^[r] f n : ZMod 3) = (fwdDiff^[r] g n : ZMod 3) := by
  induction r generalizing n with
  | zero => exact h n
  | succ r ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, Int.cast_sub]
    rw [ih (n + 1), ih n]

private lemma newton_forward (D : ℕ) (f : ℕ → ℤ) (hf : fwdDiff^[D + 1] f = 0) :
    ∀ n : ℕ, f n = ∑ r ∈ range (D + 1), fwdDiff^[r] f 0 * (Nat.choose n r : ℤ) := by
  induction D generalizing f with
  | zero =>
    have hconst : ∀ n, f n = f 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have h0 : fwdDiff f n = 0 := congr_fun hf n
        simp only [fwdDiff, sub_eq_zero] at h0
        rw [h0, ih]
    intro n
    simp [hconst n]
  | succ D ih =>
    have hf' : fwdDiff^[D + 1] (fwdDiff f) = 0 := by
      rwa [← Function.iterate_succ_apply]
    have hdiff := ih (fwdDiff f) hf'
    intro n
    induction n with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ n ihn =>
      have hstep : f (n + 1) = f n + fwdDiff f n := by simp [fwdDiff]
      rw [hstep, ihn, hdiff n]
      conv_lhs => arg 1; rw [sum_range_succ']
      conv_rhs => rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Function.iterate_zero_apply]
      rw [add_right_comm, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro r _
      rw [← Function.iterate_succ_apply, Nat.choose_succ_succ]
      push_cast
      ring

private def diffSum (D : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ r ∈ range (D + 1), fwdDiff^[r] f 0

private lemma hasSum_of_fwdDiff_eq_zero (D : ℕ) (f : ℕ → ℤ) (hf : fwdDiff^[D + 1] f = 0) :
    HasSum (fun n : ℕ => (f n : ℝ) / 2 ^ (n + 1)) (diffSum D f : ℝ) := by
  have hfun : (fun n : ℕ => (f n : ℝ) / 2 ^ (n + 1)) =
      fun n => ∑ r ∈ range (D + 1),
        (fwdDiff^[r] f 0 : ℝ) * ((Nat.choose n r : ℝ) / 2 ^ (n + 1)) := by
    ext n
    rw [newton_forward D f hf n]
    push_cast
    rw [sum_div]
    apply sum_congr rfl
    intro r _
    ring
  rw [hfun]
  have hsum : HasSum
      (fun n => ∑ r ∈ range (D + 1),
        (fwdDiff^[r] f 0 : ℝ) * ((Nat.choose n r : ℝ) / 2 ^ (n + 1)))
      (∑ r ∈ range (D + 1), (fwdDiff^[r] f 0 : ℝ) * 1) := by
    refine hasSum_sum (fun r _ => ?_)
    exact (hasSum_choose_div_two_pow r).mul_left _
  simpa [diffSum] using hsum

private noncomputable def polyDiff (P : Polynomial ℚ) : Polynomial ℚ :=
  P.comp (Polynomial.X + 1) - P

private lemma coeff_comp_X_add_one_top {P : Polynomial ℚ} {D : ℕ} (hP : P.natDegree ≤ D) :
    (P.comp (Polynomial.X + 1)).coeff D = P.coeff D := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hdeg1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_add_C (1 : ℚ)
  have h_each : ∀ i ∈ range (P.natDegree + 1),
      ((Polynomial.C (P.coeff i) * Polynomial.X ^ i).comp (Polynomial.X + 1)).coeff D =
        if i = D then P.coeff D else 0 := by
    intro i hi
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
    split_ifs with h
    · subst h
      have hmon : ((Polynomial.X + 1 : Polynomial ℚ) ^ i).Monic := by
        simpa using (Polynomial.monic_X_add_C (1 : ℚ)).pow i
      have hdeg : ((Polynomial.X + 1 : Polynomial ℚ) ^ i).natDegree = i := by
        rw [Polynomial.natDegree_pow, hdeg1, mul_one]
      have hcoeff : ((Polynomial.X + 1 : Polynomial ℚ) ^ i).coeff i = 1 := by
        simpa [hdeg] using hmon.coeff_natDegree
      rw [hcoeff, mul_one]
    · have hi' : i < D := by
        have : i ≤ P.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
        omega
      have hdeg : ((Polynomial.X + 1 : Polynomial ℚ) ^ i).natDegree < D := by
        rw [Polynomial.natDegree_pow, hdeg1, mul_one]
        exact hi'
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  rw [sum_congr rfl h_each, sum_ite_eq']
  split_ifs with h
  · rfl
  · symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    simp only [mem_range, not_lt] at h
    omega

private lemma polyDiff_natDegree_le {P : Polynomial ℚ} {D : ℕ} (hP : P.natDegree ≤ D + 1) :
    (polyDiff P).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  simp only [polyDiff, Polynomial.coeff_sub]
  have hPm : P.natDegree ≤ m := by omega
  rw [coeff_comp_X_add_one_top hPm, sub_self]

private lemma polyDiff_iterate_eq_zero (D : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ D) :
    polyDiff^[D + 1] P = 0 := by
  induction D generalizing P with
  | zero =>
    rw [Function.iterate_one]
    have h0 : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP)
    rw [h0]
    simp [polyDiff]
  | succ D ih =>
    rw [Function.iterate_succ_apply]
    exact ih (polyDiff P) (polyDiff_natDegree_le hP)

private lemma fwdDiff_iterate_eval (r : ℕ) (f : ℕ → ℤ) (P : Polynomial ℚ)
    (h : ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ)) :
    ∀ n : ℕ, (fwdDiff^[r] f n : ℚ) = (polyDiff^[r] P).eval (n : ℚ) := by
  induction r generalizing f P with
  | zero => exact h
  | succ r ih =>
    intro n
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih (fwdDiff f) (polyDiff P)
    intro m
    simp only [fwdDiff, polyDiff, Int.cast_sub, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [h (m + 1), h m]
    push_cast
    rfl

private lemma fwdDiff_eq_zero_of_poly (D : ℕ) (f : ℕ → ℤ) (P : Polynomial ℚ)
    (hP : P.natDegree ≤ D) (h : ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ)) :
    fwdDiff^[D + 1] f = 0 := by
  ext n
  have h1 := fwdDiff_iterate_eval (D + 1) f P h n
  rw [polyDiff_iterate_eq_zero D P hP, Polynomial.eval_zero] at h1
  exact_mod_cast h1

/-! ### Part 2: Divisibility by 3 for `C(n^2, j)` -/

private lemma one_sub_X_pow_mul_choose (r : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ (r + 1) *
      PowerSeries.mk (fun n => (Nat.choose n r : ℚ)) = PowerSeries.X ^ r := by
  induction r with
  | zero =>
    ext n
    simp only [zero_add, pow_one, pow_zero, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
      Nat.choose_zero_right, Nat.cast_one]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      simp
  | succ r ih =>
    have hstep : (1 - PowerSeries.X : PowerSeries ℚ) *
        PowerSeries.mk (fun n => (Nat.choose n (r + 1) : ℚ)) =
        PowerSeries.X * PowerSeries.mk (fun n => (Nat.choose n r : ℚ)) := by
      ext n
      cases n with
      | zero => simp [sub_mul]
      | succ n =>
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.choose_succ_succ]
        push_cast
        ring
    calc (1 - PowerSeries.X : PowerSeries ℚ) ^ (r + 2) *
          PowerSeries.mk (fun n => (Nat.choose n (r + 1) : ℚ))
        = (1 - PowerSeries.X) ^ (r + 1) *
            ((1 - PowerSeries.X) * PowerSeries.mk (fun n => (Nat.choose n (r + 1) : ℚ))) := by ring
      _ = (1 - PowerSeries.X) ^ (r + 1) *
            (PowerSeries.X * PowerSeries.mk (fun n => (Nat.choose n r : ℚ))) := by rw [hstep]
      _ = PowerSeries.X * ((1 - PowerSeries.X) ^ (r + 1) *
            PowerSeries.mk (fun n => (Nat.choose n r : ℚ))) := by ring
      _ = PowerSeries.X * PowerSeries.X ^ r := by rw [ih]
      _ = PowerSeries.X ^ (r + 1) := by ring

private lemma one_sub_X_pow_mul_choose_add (r : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ (r + 1) *
      PowerSeries.mk (fun n => (Nat.choose (n + r) r : ℚ)) = 1 := by
  induction r with
  | zero =>
    simpa using one_sub_X_pow_mul_choose 0
  | succ r ih =>
    have hstep : (1 - PowerSeries.X : PowerSeries ℚ) *
        PowerSeries.mk (fun n => (Nat.choose (n + (r + 1)) (r + 1) : ℚ)) =
        PowerSeries.mk (fun n => (Nat.choose (n + r) r : ℚ)) := by
      ext n
      cases n with
      | zero => simp [sub_mul]
      | succ n =>
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hchoose : Nat.choose (n + 1 + (r + 1)) (r + 1) =
            Nat.choose (n + (r + 1)) r + Nat.choose (n + (r + 1)) (r + 1) := by
          have : n + 1 + (r + 1) = (n + (r + 1)) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        have hidx : n + (r + 1) = n + 1 + r := by omega
        rw [hchoose, hidx]
        push_cast
        ring
    calc (1 - PowerSeries.X : PowerSeries ℚ) ^ (r + 2) *
          PowerSeries.mk (fun n => (Nat.choose (n + (r + 1)) (r + 1) : ℚ))
        = (1 - PowerSeries.X) ^ (r + 1) *
            ((1 - PowerSeries.X) *
              PowerSeries.mk (fun n => (Nat.choose (n + (r + 1)) (r + 1) : ℚ))) := by ring
      _ = (1 - PowerSeries.X) ^ (r + 1) *
            PowerSeries.mk (fun n => (Nat.choose (n + r) r : ℚ)) := by rw [hstep]
      _ = 1 := ih

private lemma one_sub_X_pow_mul_choose_add_sub_one (r : ℕ) (hr : 1 ≤ r) :
    (1 - PowerSeries.X : PowerSeries ℚ) ^ (r + 1) *
      PowerSeries.mk (fun n => (Nat.choose (n + r - 1) r : ℚ)) = PowerSeries.X := by
  have hshift : PowerSeries.mk (fun n => (Nat.choose (n + r - 1) r : ℚ)) =
      PowerSeries.X * PowerSeries.mk (fun n => (Nat.choose (n + r) r : ℚ)) := by
    ext n
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_mk, zero_add, PowerSeries.coeff_zero_X_mul]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    | succ n =>
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      have : n + 1 + r - 1 = n + r := by omega
      rw [this]
  rw [hshift]
  calc (1 - PowerSeries.X : PowerSeries ℚ) ^ (r + 1) *
        (PowerSeries.X * PowerSeries.mk (fun n => (Nat.choose (n + r) r : ℚ)))
      = PowerSeries.X * ((1 - PowerSeries.X) ^ (r + 1) *
          PowerSeries.mk (fun n => (Nat.choose (n + r) r : ℚ))) := by ring
    _ = PowerSeries.X * 1 := by rw [one_sub_X_pow_mul_choose_add]
    _ = PowerSeries.X := mul_one _

private lemma descProd_eval_nat (m r : ℕ) :
    (∏ i ∈ range r, ((m : ℚ) - (i : ℚ))) * (r.factorial : ℚ)⁻¹ = (Nat.choose m r : ℚ) := by
  have hfact : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [mul_inv_eq_iff_eq_mul₀ hfact]
  clear hfact
  rw [← Nat.cast_mul, mul_comm (Nat.choose m r), ← Nat.descFactorial_eq_factorial_mul_choose]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases h : m < r
    · have hd : m.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
      simp [hd]
    · push Not at h
      rw [Nat.cast_mul, Nat.cast_sub h]
      ring

private lemma descProd_eval_neg_nat (n r : ℕ) (hr : 1 ≤ r) :
    (∏ i ∈ range r, (-(n : ℚ) - (i : ℚ))) * (r.factorial : ℚ)⁻¹ =
      (-1 : ℚ) ^ r * (Nat.choose (n + r - 1) r : ℚ) := by
  have h1 : ∏ i ∈ range r, (-(n : ℚ) - (i : ℚ)) =
      (-1 : ℚ) ^ r * ∏ i ∈ range r, ((n : ℚ) + (i : ℚ)) := by
    calc ∏ i ∈ range r, (-(n : ℚ) - (i : ℚ))
        = ∏ i ∈ range r, ((-1 : ℚ) * ((n : ℚ) + (i : ℚ))) := by
          apply prod_congr rfl; intro i _; ring
      _ = (∏ _i ∈ range r, (-1 : ℚ)) * ∏ i ∈ range r, ((n : ℚ) + (i : ℚ)) := prod_mul_distrib
      _ = (-1 : ℚ) ^ r * ∏ i ∈ range r, ((n : ℚ) + (i : ℚ)) := by simp
  rw [h1, mul_assoc]
  congr 1
  have h2 : ∏ i ∈ range r, ((n : ℚ) + (i : ℚ)) =
      ∏ i ∈ range r, (((n + r - 1 : ℕ) : ℚ) - (i : ℚ)) := by
    rw [← prod_range_reflect]
    apply prod_congr rfl
    intro i hi
    have hi' : i < r := mem_range.mp hi
    have hcast : ((n + r - 1 : ℕ) : ℚ) = (n : ℚ) + (r : ℚ) - 1 := by
      have : 1 ≤ n + r := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    have hcast2 : ((r - 1 - i : ℕ) : ℚ) = (r : ℚ) - 1 - (i : ℚ) := by
      have h1' : i ≤ r - 1 := by omega
      rw [Nat.cast_sub h1', Nat.cast_sub hr, Nat.cast_one]
    rw [hcast, hcast2]
    ring
  rw [h2, descProd_eval_nat]

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : ℕ → M) :
    ∑ r ∈ range (m + 1), f r = f 0 + ∑ r ∈ Icc 1 m, f r := by
  rw [sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ h; omega
  · intro b hb
    rw [mem_Icc] at hb
    exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

private lemma diffSum_choose_sq_dvd_three (j : ℕ) (hj : 1 ≤ j) :
    (diffSum (2 * j) (fun n => (Nat.choose (n ^ 2) j : ℤ)) : ZMod 3) = 0 := by
  set f : ℕ → ℤ := fun n => (Nat.choose (n ^ 2) j : ℤ)
  set c : ℕ → ℤ := fun r => fwdDiff^[r] f 0
  set P : Polynomial ℚ :=
    (∏ i ∈ range j, (Polynomial.X ^ 2 - Polynomial.C (i : ℚ))) *
      Polynomial.C ((j.factorial : ℚ)⁻¹)
  have hP_deg : P.natDegree ≤ 2 * j := by
    calc P.natDegree ≤ (∏ i ∈ range j, (Polynomial.X ^ 2 - Polynomial.C (i : ℚ))).natDegree +
          (Polynomial.C ((j.factorial : ℚ)⁻¹)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (∑ i ∈ range j, (Polynomial.X ^ 2 - Polynomial.C (i : ℚ)).natDegree) + 0 := by
          gcongr
          · exact Polynomial.natDegree_prod_le _ _
          · simp
      _ ≤ (∑ _i ∈ range j, 2) + 0 := by
          gcongr with i _
          calc (Polynomial.X ^ 2 - Polynomial.C (i : ℚ)).natDegree
              ≤ max (Polynomial.X ^ 2 : Polynomial ℚ).natDegree
                  (Polynomial.C (i : ℚ)).natDegree := Polynomial.natDegree_sub_le _ _
            _ ≤ 2 := by simp
      _ = 2 * j := by simp [mul_comm]
  have hP_eval : ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) := by
    intro n
    simp only [f, P, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hsq : ((n ^ 2 : ℕ) : ℚ) = (n : ℚ) ^ 2 := by push_cast; rfl
    rw [← hsq, descProd_eval_nat]
    simp
  have hdiff0 : fwdDiff^[2 * j + 1] f = 0 :=
    fwdDiff_eq_zero_of_poly (2 * j) f P hP_deg hP_eval
  have hc0 : c 0 = 0 := by
    simp only [c, Function.iterate_zero_apply, f, zero_pow (by norm_num : 2 ≠ 0)]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  set P_newt : Polynomial ℚ :=
    ∑ r ∈ range (2 * j + 1), Polynomial.C (c r : ℚ) *
      (∏ i ∈ range r, (Polynomial.X - Polynomial.C (i : ℚ))) *
      Polynomial.C ((r.factorial : ℚ)⁻¹)
  have hP_eq : P = P_newt := by
    apply Polynomial.eq_of_infinite_eval_eq P P_newt
    refine Set.infinite_of_injective_forall_mem Nat.cast_injective fun n => ?_
    simp only [Set.mem_ofPred_eq]
    rw [← hP_eval n, newton_forward (2 * j) f hdiff0 n]
    simp only [P_newt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
    apply sum_congr rfl
    intro r _
    rw [mul_assoc, descProd_eval_nat]
  have hP_even : ∀ n : ℕ, P.eval (-(n : ℚ)) = P.eval (n : ℚ) := by
    intro n
    simp only [P, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, neg_sq]
  have hf_form1 : ∀ n : ℕ, (f n : ℚ) =
      ∑ r ∈ Icc 1 (2 * j), (c r : ℚ) * (Nat.choose n r : ℚ) := by
    intro n
    rw [newton_forward (2 * j) f hdiff0 n]
    push_cast
    rw [sum_range_succ_eq_zero_add_Icc]
    simp only [c] at hc0
    rw [hc0, Int.cast_zero, zero_mul, zero_add]
  have hf_form2 : ∀ n : ℕ, (f n : ℚ) =
      ∑ r ∈ Icc 1 (2 * j), (c r : ℚ) * (-1 : ℚ) ^ r * (Nat.choose (n + r - 1) r : ℚ) := by
    intro n
    rw [hP_eval n, ← hP_even n, hP_eq]
    simp only [P_newt, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [sum_range_succ_eq_zero_add_Icc]
    simp only [hc0, Int.cast_zero, zero_mul, zero_add]
    apply sum_congr rfl
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    rw [mul_assoc, descProd_eval_neg_nat n r hr1, ← mul_assoc]
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => (f n : ℚ))
  have hps1 : (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * j + 1) * F =
      ∑ r ∈ Icc 1 (2 * j),
        PowerSeries.C (c r : ℚ) * (1 - PowerSeries.X) ^ (2 * j - r) * PowerSeries.X ^ r := by
    have hF : F = ∑ r ∈ Icc 1 (2 * j),
        PowerSeries.C (c r : ℚ) * PowerSeries.mk (fun n => (Nat.choose n r : ℚ)) := by
      ext n
      simp only [F, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
      exact hf_form1 n
    rw [hF, mul_sum]
    apply sum_congr rfl
    intro r hr
    have hr2 : r ≤ 2 * j := (mem_Icc.mp hr).2
    have hexp : (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * j + 1) =
        (1 - PowerSeries.X) ^ (2 * j - r) * (1 - PowerSeries.X) ^ (r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp]
    calc (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * j - r) * (1 - PowerSeries.X) ^ (r + 1) *
          (PowerSeries.C (c r : ℚ) * PowerSeries.mk (fun n => (Nat.choose n r : ℚ)))
        = PowerSeries.C (c r : ℚ) * (1 - PowerSeries.X) ^ (2 * j - r) *
            ((1 - PowerSeries.X) ^ (r + 1) *
              PowerSeries.mk (fun n => (Nat.choose n r : ℚ))) := by ring
      _ = PowerSeries.C (c r : ℚ) * (1 - PowerSeries.X) ^ (2 * j - r) * PowerSeries.X ^ r := by
          rw [one_sub_X_pow_mul_choose]
  have hps2 : (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * j + 1) * F =
      ∑ r ∈ Icc 1 (2 * j),
        PowerSeries.C (c r : ℚ) * (-1 : PowerSeries ℚ) ^ r *
          (1 - PowerSeries.X) ^ (2 * j - r) * PowerSeries.X := by
    have hF : F = ∑ r ∈ Icc 1 (2 * j),
        PowerSeries.C ((c r : ℚ) * (-1 : ℚ) ^ r) *
          PowerSeries.mk (fun n => (Nat.choose (n + r - 1) r : ℚ)) := by
      ext n
      simp only [F, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
      exact hf_form2 n
    rw [hF, mul_sum]
    apply sum_congr rfl
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hr2 : r ≤ 2 * j := (mem_Icc.mp hr).2
    have hexp : (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * j + 1) =
        (1 - PowerSeries.X) ^ (2 * j - r) * (1 - PowerSeries.X) ^ (r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hexp]
    have hC : PowerSeries.C ((c r : ℚ) * (-1 : ℚ) ^ r) =
        PowerSeries.C (c r : ℚ) * (-1 : PowerSeries ℚ) ^ r := by
      rw [map_mul, map_pow, map_neg, map_one]
    rw [hC]
    calc (1 - PowerSeries.X : PowerSeries ℚ) ^ (2 * j - r) * (1 - PowerSeries.X) ^ (r + 1) *
          (PowerSeries.C (c r : ℚ) * (-1 : PowerSeries ℚ) ^ r *
            PowerSeries.mk (fun n => (Nat.choose (n + r - 1) r : ℚ)))
        = PowerSeries.C (c r : ℚ) * (-1 : PowerSeries ℚ) ^ r *
            (1 - PowerSeries.X) ^ (2 * j - r) *
            ((1 - PowerSeries.X) ^ (r + 1) *
              PowerSeries.mk (fun n => (Nat.choose (n + r - 1) r : ℚ))) := by ring
      _ = PowerSeries.C (c r : ℚ) * (-1 : PowerSeries ℚ) ^ r *
            (1 - PowerSeries.X) ^ (2 * j - r) * PowerSeries.X := by
          rw [one_sub_X_pow_mul_choose_add_sub_one r hr1]
  set Q1 : Polynomial ℚ :=
    ∑ r ∈ Icc 1 (2 * j),
      Polynomial.C (c r : ℚ) * (1 - Polynomial.X) ^ (2 * j - r) * Polynomial.X ^ r
  set Q2 : Polynomial ℚ :=
    ∑ r ∈ Icc 1 (2 * j),
      Polynomial.C (c r : ℚ) * (-1 : Polynomial ℚ) ^ r *
        (1 - Polynomial.X) ^ (2 * j - r) * Polynomial.X
  have hQ_eq : Q1 = Q2 := by
    apply Polynomial.coe_injective
    have h1 : (Q1 : PowerSeries ℚ) = (1 - PowerSeries.X) ^ (2 * j + 1) * F := by
      rw [hps1]
      change Polynomial.coeToPowerSeries.ringHom Q1 = _
      simp only [Q1, map_sum, map_mul, map_pow, map_sub, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    have h2 : (Q2 : PowerSeries ℚ) = (1 - PowerSeries.X) ^ (2 * j + 1) * F := by
      rw [hps2]
      change Polynomial.coeToPowerSeries.ringHom Q2 = _
      simp only [Q2, map_sum, map_mul, map_pow, map_sub, map_neg, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [h1, h2]
  have heval := congr_arg (Polynomial.eval (-1 : ℚ)) hQ_eq
  have heval1 : Q1.eval (-1 : ℚ) =
      ∑ r ∈ Icc 1 (2 * j), (c r : ℚ) * 2 ^ (2 * j - r) * (-1 : ℚ) ^ r := by
    simp only [Q1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    apply sum_congr rfl; intro r _; norm_num
  have heval2 : Q2.eval (-1 : ℚ) = -Q1.eval (-1 : ℚ) := by
    rw [heval1, ← sum_neg_distrib]
    simp only [Q2, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_neg]
    apply sum_congr rfl; intro r _; ring
  rw [heval2] at heval
  have hQ1_zero : Q1.eval (-1 : ℚ) = 0 := by linarith
  rw [heval1] at hQ1_zero
  have hint_zero : ∑ r ∈ Icc 1 (2 * j), c r * 2 ^ (2 * j - r) * (-1 : ℤ) ^ r = 0 := by
    exact_mod_cast hQ1_zero
  have hmod := congr_arg (Int.cast (R := ZMod 3)) hint_zero
  rw [Int.cast_zero, Int.cast_sum] at hmod
  have hterm : ∀ r ∈ Icc 1 (2 * j),
      ((c r * 2 ^ (2 * j - r) * (-1 : ℤ) ^ r : ℤ) : ZMod 3) = (c r : ZMod 3) := by
    intro r hr
    have hr2 : r ≤ 2 * j := (mem_Icc.mp hr).2
    push_cast
    have h2 : (2 : ZMod 3) = -1 := by decide
    rw [h2, mul_assoc, ← pow_add, Nat.sub_add_cancel hr2, pow_mul]
    simp
  rw [sum_congr rfl hterm] at hmod
  simp only [diffSum, Int.cast_sum]
  rw [sum_range_succ_eq_zero_add_Icc]
  simp only [c] at hc0 hmod
  rw [hc0, Int.cast_zero, zero_add]
  exact hmod

/-! ### Part 3: Cantor series mod 3 and strong induction -/

private def cantor3 (k : ℕ) : ℤ :=
  if (∀ d ∈ Nat.digits 3 k, d ≠ 2) then 1 else 0

private lemma cantor3_zero : cantor3 0 = 1 := by
  simp [cantor3]

private lemma cantor3_mul_three (q : ℕ) : cantor3 (3 * q) = cantor3 q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [cantor3]
  · simp only [cantor3]
    have hne : 3 * q ≠ 0 := by omega
    rw [Nat.digits_def' (by norm_num : 1 < 3) (Nat.pos_of_ne_zero hne)]
    have hmod : (3 * q) % 3 = 0 := by omega
    have hdiv : (3 * q) / 3 = q := by omega
    rw [hmod, hdiv]
    simp

private lemma cantor3_mul_three_add_one (q : ℕ) : cantor3 (3 * q + 1) = cantor3 q := by
  simp only [cantor3]
  rw [Nat.digits_def' (by norm_num : 1 < 3) (by omega : 0 < 3 * q + 1)]
  have hmod : (3 * q + 1) % 3 = 1 := by omega
  have hdiv : (3 * q + 1) / 3 = q := by omega
  rw [hmod, hdiv]
  simp

private lemma cantor3_mul_three_add_two (q : ℕ) : cantor3 (3 * q + 2) = 0 := by
  simp only [cantor3]
  rw [Nat.digits_def' (by norm_num : 1 < 3) (by omega : 0 < 3 * q + 2)]
  have hmod : (3 * q + 2) % 3 = 2 := by omega
  rw [hmod]
  simp

private lemma sum_pow_three_poly_zmod3 {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 3)) :
    (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, f i ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
      rw [← map_ofNat Polynomial.C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
    have hadd : ∀ p q : Polynomial (ZMod 3), (p + q) ^ 3 = p ^ 3 + q ^ 3 := by
      intro p q
      calc (p + q) ^ 3 = p ^ 3 + 3 * p ^ 2 * q + 3 * p * q ^ 2 + q ^ 3 := by ring
        _ = p ^ 3 + q ^ 3 := by rw [h3]; ring
    rw [hadd, ih]

private lemma coeff_pow_three_zmod3 (f : PowerSeries (ZMod 3)) (m : ℕ) :
    PowerSeries.coeff m (f ^ 3) = if 3 ∣ m then PowerSeries.coeff (m / 3) f else 0 := by
  have htrunc : PowerSeries.coeff m (f ^ 3) =
      ((f.trunc (m + 1)) ^ 3).coeff m := by
    have hsub : ∀ g₁ g₂ : PowerSeries (ZMod 3),
        (∀ i ≤ m, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) →
        PowerSeries.coeff m (g₁ ^ 3) = PowerSeries.coeff m (g₂ ^ 3) := by
      intro g₁ g₂ h
      have hmul : ∀ a₁ a₂ b₁ b₂ : PowerSeries (ZMod 3),
          (∀ i ≤ m, PowerSeries.coeff i a₁ = PowerSeries.coeff i a₂) →
          (∀ i ≤ m, PowerSeries.coeff i b₁ = PowerSeries.coeff i b₂) →
          ∀ i ≤ m, PowerSeries.coeff i (a₁ * b₁) = PowerSeries.coeff i (a₂ * b₂) := by
        intro a₁ a₂ b₁ b₂ ha hb i hi
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply sum_congr rfl
        intro x hx
        have hxsum : x.1 + x.2 = i := HasAntidiagonal.mem_antidiagonal.mp hx
        rw [ha x.1 (by omega), hb x.2 (by omega)]
      have hsq := hmul g₁ g₂ g₁ g₂ h h
      have hcu := hmul (g₁ * g₁) (g₂ * g₂) g₁ g₂ hsq h m le_rfl
      simpa [pow_succ, pow_zero, one_mul] using hcu
    rw [hsub f (f.trunc (m + 1) : PowerSeries (ZMod 3)) (fun i hi => by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp [Nat.lt_succ_of_le hi])]
    rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [htrunc]
  set P := f.trunc (m + 1)
  have hP3 : P ^ 3 = ∑ i ∈ range (m + 1), Polynomial.C (PowerSeries.coeff i f) * Polynomial.X ^ (3 * i) := by
    have hPsum : P = ∑ i ∈ range (m + 1), Polynomial.C (PowerSeries.coeff i f) * Polynomial.X ^ i := by
      ext i
      rw [Polynomial.finsetSum_coeff]
      simp only [P, PowerSeries.coeff_trunc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      simp
    rw [hPsum, sum_pow_three_poly_zmod3]
    apply sum_congr rfl
    intro i _
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm i 3]
    have hcub : ∀ x : ZMod 3, x ^ 3 = x := by decide
    rw [hcub]
  rw [hP3, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hq : q ∈ range (3 * q + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single q]
    · simp [Nat.mul_div_right q (by norm_num : 0 < 3)]
    · intro i _ hi
      rw [if_neg (by omega)]
    · intro hq'; exact absurd hq hq'
  · apply sum_eq_zero
    intro i _
    rw [if_neg]
    intro heq
    exact hdiv ⟨i, heq⟩

private lemma A0_eq :
    let A0 : PowerSeries (ZMod 3) := PowerSeries.mk (fun k => (cantor3 k : ZMod 3))
    A0 = (1 + PowerSeries.X) * A0 ^ 3 := by
  intro A0
  ext k
  rw [add_mul, one_mul, map_add, coeff_pow_three_zmod3]
  cases k with
  | zero =>
    simp [A0, cantor3_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_pow_three_zmod3, PowerSeries.coeff_mk]
    have hmod : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · obtain ⟨q, hq⟩ : ∃ q, k + 1 = 3 * q := ⟨(k + 1) / 3, by omega⟩
      have hndiv : ¬ 3 ∣ k := by omega
      rw [if_pos ⟨q, hq⟩, if_neg hndiv, add_zero, hq,
        Nat.mul_div_right q (by norm_num : 0 < 3), PowerSeries.coeff_mk, cantor3_mul_three]
    · obtain ⟨q, hq⟩ : ∃ q, k + 1 = 3 * q + 1 := ⟨(k + 1) / 3, by omega⟩
      have hndiv : ¬ 3 ∣ (k + 1) := by omega
      have hdiv : 3 ∣ k := ⟨q, by omega⟩
      have hk : k = 3 * q := by omega
      rw [if_neg hndiv, if_pos hdiv, zero_add, hq, hk,
        Nat.mul_div_right q (by norm_num : 0 < 3), PowerSeries.coeff_mk,
        cantor3_mul_three_add_one]
    · obtain ⟨q, hq⟩ : ∃ q, k + 1 = 3 * q + 2 := ⟨(k + 1) / 3, by omega⟩
      have hndiv1 : ¬ 3 ∣ (k + 1) := by omega
      have hndiv2 : ¬ 3 ∣ k := by omega
      rw [if_neg hndiv1, if_neg hndiv2, add_zero, hq, cantor3_mul_three_add_two, Int.cast_zero]

private lemma coeff_pow_of_constantCoeff_zero {R : Type*} [CommRing R]
    {G : PowerSeries R} (hG : PowerSeries.constantCoeff G = 0) :
    ∀ j m : ℕ, m < j → PowerSeries.coeff m (G ^ j) = 0 := by
  intro j
  induction j with
  | zero => intro m hm; omega
  | succ j ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul]
    apply sum_eq_zero
    intro x hx
    have hxsum : x.1 + x.2 = m := HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hG, mul_zero]
    · have hx1 : x.1 < j := by omega
      rw [ih x.1 hx1, zero_mul]

private lemma coeff_one_add_X_pow (e i : ℕ) :
    PowerSeries.coeff i ((1 + PowerSeries.X : PowerSeries ℤ) ^ e) = (Nat.choose e i : ℤ) := by
  have hcoe : ((1 + PowerSeries.X : PowerSeries ℤ) ^ e) =
      (((1 + Polynomial.X : Polynomial ℤ) ^ e : Polynomial ℤ) : PowerSeries ℤ) := by
    simp
  rw [hcoe, Polynomial.coeff_coe, add_comm, Polynomial.coeff_X_add_one_pow]

private lemma coeff_pow_eq_sum_choose {F : PowerSeries ℤ}
    (hF : PowerSeries.constantCoeff F = 1) (m n : ℕ) :
    PowerSeries.coeff m (F ^ n) =
      ∑ j ∈ range (m + 1), (Nat.choose n j : ℤ) * PowerSeries.coeff m ((F - 1) ^ j) := by
  set G := F - 1
  have hG : PowerSeries.constantCoeff G = 0 := by simp [G, hF]
  have hFG : F = 1 + G := by simp [G]
  rw [hFG, add_comm 1 G, add_pow]
  simp only [one_pow, mul_one, map_sum]
  have hterm : ∀ j ∈ range (n + 1),
      PowerSeries.coeff m (G ^ j * (Nat.choose n j : PowerSeries ℤ)) =
        (Nat.choose n j : ℤ) * PowerSeries.coeff m (G ^ j) := by
    intro j _
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_mul_C, mul_comm]
  rw [sum_congr rfl hterm]
  by_cases hnm : n ≤ m
  · rw [← sum_subset (range_mono (Nat.succ_le_succ hnm))]
    intro j hj1 hj2
    simp only [mem_range, not_lt] at hj1 hj2
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rw [sum_subset (range_mono (Nat.succ_le_succ (by omega : m ≤ n)))]
    intro j hj1 hj2
    simp only [mem_range, not_lt] at hj1 hj2
    rw [coeff_pow_of_constantCoeff_zero hG j m (by omega), mul_zero]

private lemma g_fwdDiff_eq_zero (F : PowerSeries ℤ) (hF : PowerSeries.constantCoeff F = 1)
    (k : ℕ) :
    fwdDiff^[2 * k + 1]
      (fun n : ℕ => PowerSeries.coeff k ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * F ^ n)) = 0 := by
  set E : Polynomial ℚ := Polynomial.X * (Polynomial.X - 1) * Polynomial.C ((2 : ℚ)⁻¹)
  have hE_deg : E.natDegree ≤ 2 := by
    calc E.natDegree ≤ (Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ).natDegree +
          (Polynomial.C ((2 : ℚ)⁻¹)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (Polynomial.X : Polynomial ℚ).natDegree +
          (Polynomial.X - 1 : Polynomial ℚ).natDegree + 0 := by
          gcongr
          · exact Polynomial.natDegree_mul_le
          · simp
      _ ≤ 1 + 1 + 0 := by
          gcongr
          · simp
          · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      _ = 2 := by norm_num
  have hE_eval : ∀ n : ℕ, ((n * (n - 1) / 2 : ℕ) : ℚ) = E.eval (n : ℚ) := by
    intro n
    simp only [E, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]
    have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    have h2 : (2 : ℚ) * ((n * (n - 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
      have hnat : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
      have hcast : ((2 * (n * (n - 1) / 2) : ℕ) : ℚ) = ((n * (n - 1) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.add_sub_cancel] at hcast ⊢
        push_cast at hcast ⊢
        linarith
    linarith
  set P_choose : ℕ → Polynomial ℚ := fun i =>
    (∏ t ∈ range i, (E - Polynomial.C (t : ℚ))) * Polynomial.C ((i.factorial : ℚ)⁻¹)
  have hPc_deg : ∀ i, (P_choose i).natDegree ≤ 2 * i := by
    intro i
    calc (P_choose i).natDegree
        ≤ (∏ t ∈ range i, (E - Polynomial.C (t : ℚ))).natDegree +
            (Polynomial.C ((i.factorial : ℚ)⁻¹)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (∑ t ∈ range i, (E - Polynomial.C (t : ℚ)).natDegree) + 0 := by
          gcongr
          · exact Polynomial.natDegree_prod_le _ _
          · simp
      _ ≤ (∑ _t ∈ range i, 2) + 0 := by
          gcongr with t _
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le hE_deg (by simp))
      _ = 2 * i := by simp [mul_comm]
  have hPc_eval : ∀ i n : ℕ, (Nat.choose (n * (n - 1) / 2) i : ℚ) = (P_choose i).eval (n : ℚ) := by
    intro i n
    simp only [P_choose, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_C, ← hE_eval n, descProd_eval_nat]
  set P_F : ℕ → Polynomial ℚ := fun m =>
    ∑ j ∈ range (m + 1),
      (∏ t ∈ range j, (Polynomial.X - Polynomial.C (t : ℚ))) *
        Polynomial.C ((j.factorial : ℚ)⁻¹ * ((PowerSeries.coeff m ((F - 1) ^ j) : ℤ) : ℚ))
  have hPF_deg : ∀ m, (P_F m).natDegree ≤ m := by
    intro m
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun j hj => ?_⟩
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    calc ((∏ t ∈ range j, (Polynomial.X - Polynomial.C (t : ℚ))) *
            Polynomial.C ((j.factorial : ℚ)⁻¹ *
              ((PowerSeries.coeff m ((F - 1) ^ j) : ℤ) : ℚ))).natDegree
        ≤ (∏ t ∈ range j, (Polynomial.X - Polynomial.C (t : ℚ))).natDegree +
            (Polynomial.C ((j.factorial : ℚ)⁻¹ *
              ((PowerSeries.coeff m ((F - 1) ^ j) : ℤ) : ℚ))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (∑ t ∈ range j, (Polynomial.X - Polynomial.C (t : ℚ)).natDegree) + 0 := by
          gcongr
          · exact Polynomial.natDegree_prod_le _ _
          · rw [Polynomial.natDegree_C]
      _ ≤ (∑ _t ∈ range j, 1) + 0 := by
          gcongr with t _
          exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      _ = j := by simp
      _ ≤ m := hjm
  have hPF_eval : ∀ m n : ℕ, ((PowerSeries.coeff m (F ^ n) : ℤ) : ℚ) = (P_F m).eval (n : ℚ) := by
    intro m n
    rw [coeff_pow_eq_sum_choose hF m n]
    simp only [P_F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc, descProd_eval_nat]
  set P : Polynomial ℚ := ∑ x ∈ HasAntidiagonal.antidiagonal k, P_choose x.1 * P_F x.2
  have hP_deg : P.natDegree ≤ 2 * k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun x hx => ?_⟩
    have hxsum : x.1 + x.2 = k := HasAntidiagonal.mem_antidiagonal.mp hx
    calc (P_choose x.1 * P_F x.2).natDegree
        ≤ (P_choose x.1).natDegree + (P_F x.2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 * x.1 + x.2 := add_le_add (hPc_deg x.1) (hPF_deg x.2)
      _ ≤ 2 * k := by omega
  have hP_eval : ∀ n : ℕ,
      ((PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℤ) ^ (n * (n - 1) / 2) * F ^ n) : ℤ) : ℚ) =
        P.eval (n : ℚ) := by
    intro n
    rw [PowerSeries.coeff_mul]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Int.cast_sum, Int.cast_mul]
    apply sum_congr rfl
    intro x _
    rw [coeff_one_add_X_pow, Int.cast_natCast, hPc_eval, hPF_eval]
  exact fwdDiff_eq_zero_of_poly (2 * k) _ P hP_deg hP_eval

private lemma coeff_sub_pow_of_lt_eq_zero {R : Type*} [CommRing R]
    {P Q : PowerSeries R} {k : ℕ} (hk : 1 ≤ k)
    (hQ : PowerSeries.constantCoeff Q = 1)
    (hlt : ∀ i < k, PowerSeries.coeff i P = PowerSeries.coeff i Q)
    (n : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * P ^ n) -
      PowerSeries.coeff k ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * Q ^ n) =
      (n : R) * (PowerSeries.coeff k P - PowerSeries.coeff k Q) := by
  set H := P - Q
  have hHlt : ∀ i < k, PowerSeries.coeff i H = 0 := by
    intro i hi
    simp [H, hlt i hi]
  have hH2 : ∀ j ≥ 2, ∀ i ≤ k, PowerSeries.coeff i (H ^ j) = 0 := by
    intro j hj
    have hH2_base : ∀ i ≤ k, PowerSeries.coeff i (H ^ 2) = 0 := by
      intro i hi
      rw [sq, PowerSeries.coeff_mul]
      apply sum_eq_zero
      intro x hx
      have hxsum : x.1 + x.2 = i := HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 < k
      · rw [hHlt x.1 hx1, zero_mul]
      · have hx2 : x.2 < k := by omega
        rw [hHlt x.2 hx2, mul_zero]
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
    intro i hi
    rw [pow_add, PowerSeries.coeff_mul]
    apply sum_eq_zero
    intro x hx
    have hxsum : x.1 + x.2 = i := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hH2_base x.2 (by omega), mul_zero]
  have hPQ : P = Q + H := by simp [H]
  have hsub : P ^ n - Q ^ n =
      ∑ m ∈ Icc 1 n, H ^ m * Q ^ (n - m) * (Nat.choose n m : PowerSeries R) := by
    rw [hPQ, add_comm Q H, add_pow, sum_range_succ_eq_zero_add_Icc]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_left]
  rw [← map_sub, ← mul_sub, hsub, mul_sum, map_sum]
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_eq_single 1]
    · have h1 : (1 + PowerSeries.X : PowerSeries R) ^ ((n + 1) * n / 2) *
          (H ^ 1 * Q ^ n * (Nat.choose (n + 1) 1 : PowerSeries R)) =
          PowerSeries.C ((n + 1 : ℕ) : R) *
            (((1 + PowerSeries.X) ^ ((n + 1) * n / 2) * Q ^ n) * H) := by
        simp only [pow_one, Nat.choose_one_right, map_natCast]
        ring
      rw [Nat.add_sub_cancel, h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
      rw [sum_eq_single (0, k)]
      · have hconst : PowerSeries.coeff 0
            ((1 + PowerSeries.X : PowerSeries R) ^ ((n + 1) * n / 2) * Q ^ n) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
            map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow, hQ, one_pow, mul_one]
        rw [hconst, one_mul]
        simp [H]
      · intro x hx hne
        have hxsum : x.1 + x.2 = k := HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2 : x.2 < k := by
          by_contra hge
          push Not at hge
          have hx1 : x.1 = 0 := by omega
          have hx2' : x.2 = k := by omega
          exact hne (Prod.ext hx1 hx2')
        rw [hHlt x.2 hx2, mul_zero]
      · intro hmem
        exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (zero_add k)) hmem
    · intro m hm hm1
      have hm2 : m ≥ 2 := by
        have := (mem_Icc.mp hm).1
        omega
      rw [Nat.add_sub_cancel]
      have hre : (1 + PowerSeries.X : PowerSeries R) ^ ((n + 1) * n / 2) *
          (H ^ m * Q ^ (n + 1 - m) * (Nat.choose (n + 1) m : PowerSeries R)) =
          ((1 + PowerSeries.X) ^ ((n + 1) * n / 2) * Q ^ (n + 1 - m) *
            (Nat.choose (n + 1) m : PowerSeries R)) * H ^ m := by ring
      rw [hre, PowerSeries.coeff_mul]
      apply sum_eq_zero
      intro x hx
      have hxsum : x.1 + x.2 = k := HasAntidiagonal.mem_antidiagonal.mp hx
      rw [hH2 m hm2 x.2 (by omega), mul_zero]
    · intro h1
      exact absurd (mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩) h1

private lemma diffSum_id (D : ℕ) (hD : 1 ≤ D) :
    diffSum D (fun n : ℕ => (n : ℤ)) = 1 := by
  have hf1 : fwdDiff (fun n : ℕ => (n : ℤ)) = fun _ => 1 := by
    ext n; simp [fwdDiff]
  have hf2 : fwdDiff^[2] (fun n : ℕ => (n : ℤ)) = fun _ => 0 := by
    rw [Function.iterate_succ_apply, hf1]
    ext n; simp [fwdDiff]
  have hfr : ∀ r ≥ 2, fwdDiff^[r] (fun n : ℕ => (n : ℤ)) 0 = 0 := by
    intro r hr
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by omega⟩
    rw [Function.iterate_add_apply, hf2, fwdDiff_iterate_zero]
  simp only [diffSum]
  rw [sum_eq_single 1]
  · simp [hf1]
  · intro r _ hr1
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · exact hfr r (by omega)
  · intro h1
    exact absurd (mem_range.mpr (by omega)) h1

end OMA.P_oeis_a325286

theorem OMA.solution : type_of% @OMA.S_oeis_a325286.main := by
  intro a ha0 B hBA hsum
  open OMA.P_oeis_a325286 in
  let A_int : PowerSeries ℤ := PowerSeries.mk a
  have hA_unit : IsUnit A_int := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [A_int, ha0]
  obtain ⟨u, hu⟩ := hA_unit
  let B_int : PowerSeries ℤ := ↑u⁻¹
  have hBA_int : B_int * A_int = 1 := by
    change (↑u⁻¹ : PowerSeries ℤ) * A_int = 1
    rw [← hu]
    exact Units.inv_mul u
  have hAB_int : A_int * B_int = 1 := by
    change A_int * (↑u⁻¹ : PowerSeries ℤ) = 1
    rw [← hu]
    exact Units.mul_inv u
  have hB0_int : PowerSeries.constantCoeff B_int = 1 := by
    have h1 := congr_arg PowerSeries.constantCoeff hBA_int
    rw [map_mul, map_one] at h1
    have h2 : PowerSeries.constantCoeff A_int = 1 := by simp [A_int, ha0]
    rw [h2, mul_one] at h1
    exact h1
  have hB_eq : B = PowerSeries.map (Int.castRingHom ℚ) B_int := by
    have hA_map : PowerSeries.map (Int.castRingHom ℚ) A_int =
        PowerSeries.mk (fun k => (a k : ℚ)) := by
      ext k; simp [A_int]
    have hAB_Q : PowerSeries.mk (fun k => (a k : ℚ)) *
        PowerSeries.map (Int.castRingHom ℚ) B_int = 1 := by
      rw [← hA_map, ← map_mul, hAB_int, map_one]
    calc B = B * 1 := (mul_one B).symm
      _ = B * (PowerSeries.mk (fun k => (a k : ℚ)) *
            PowerSeries.map (Int.castRingHom ℚ) B_int) := by rw [hAB_Q]
      _ = (B * PowerSeries.mk (fun k => (a k : ℚ))) *
            PowerSeries.map (Int.castRingHom ℚ) B_int := (mul_assoc _ _ _).symm
      _ = 1 * PowerSeries.map (Int.castRingHom ℚ) B_int := by rw [hBA]
      _ = PowerSeries.map (Int.castRingHom ℚ) B_int := one_mul _
  let A0 : PowerSeries (ZMod 3) := PowerSeries.mk (fun k => (cantor3 k : ZMod 3))
  have hA0_unit : IsUnit A0 := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [A0, cantor3_zero]
  obtain ⟨u0, hu0⟩ := hA0_unit
  let B0 : PowerSeries (ZMod 3) := ↑u0⁻¹
  have hB0A0 : B0 * A0 = 1 := by
    change (↑u0⁻¹ : PowerSeries (ZMod 3)) * A0 = 1
    rw [← hu0]
    exact Units.inv_mul u0
  have hA0B0 : A0 * B0 = 1 := by
    change A0 * (↑u0⁻¹ : PowerSeries (ZMod 3)) = 1
    rw [← hu0]
    exact Units.mul_inv u0
  have hB0_const : PowerSeries.constantCoeff B0 = 1 := by
    have h1 := congr_arg PowerSeries.constantCoeff hB0A0
    rw [map_mul, map_one] at h1
    have h2 : PowerSeries.constantCoeff A0 = 1 := by simp [A0, cantor3_zero]
    rw [h2, mul_one] at h1
    exact h1
  have hB0_sq : B0 ^ 2 = 1 + PowerSeries.X := by
    have hA0_eq : A0 = (1 + PowerSeries.X) * A0 ^ 3 := A0_eq
    calc B0 ^ 2 = B0 ^ 2 * 1 := (mul_one _).symm
      _ = B0 ^ 2 * (B0 * A0) := by rw [hB0A0]
      _ = B0 ^ 3 * A0 := by ring
      _ = B0 ^ 3 * ((1 + PowerSeries.X) * A0 ^ 3) := by rw [← hA0_eq]
      _ = (1 + PowerSeries.X) * (B0 * A0) ^ 3 := by ring
      _ = (1 + PowerSeries.X) * 1 ^ 3 := by rw [hB0A0]
      _ = 1 + PowerSeries.X := by ring
  let B_lift : PowerSeries ℤ :=
    PowerSeries.mk (fun i => if i = 0 then 1 else ((PowerSeries.coeff i B0).val : ℤ))
  have hBlift_const : PowerSeries.constantCoeff B_lift = 1 := by
    simp [B_lift]
  have hBlift_mod : PowerSeries.map (Int.castRingHom (ZMod 3)) B_lift = B0 := by
    ext i
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, B_lift, PowerSeries.coeff_mk]
    split_ifs with hi
    · subst hi
      rw [Int.cast_one, PowerSeries.coeff_zero_eq_constantCoeff, hB0_const]
    · simp
  let B_mod : PowerSeries (ZMod 3) := PowerSeries.map (Int.castRingHom (ZMod 3)) B_int
  have hB_mod_const : PowerSeries.constantCoeff B_mod = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hB0_int, map_one]
  have hB_mod_eq : ∀ k : ℕ, PowerSeries.coeff k B_mod = PowerSeries.coeff k B0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, hB_mod_const, hB0_const]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let gB : ℕ → ℤ := fun n =>
        PowerSeries.coeff k ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B_int ^ n)
      let gL : ℕ → ℤ := fun n =>
        PowerSeries.coeff k ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B_lift ^ n)
      have hgB_sum : diffSum (2 * k) gB = 0 := by
        have hs1 := hasSum_of_fwdDiff_eq_zero (2 * k) gB (g_fwdDiff_eq_zero B_int hB0_int k)
        have hs2 := hsum k
        rw [if_neg hk0] at hs2
        have hfun_eq : (fun n : ℕ =>
            ((PowerSeries.coeff k ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B ^ n) : ℚ) : ℝ) /
              2 ^ (n + 1)) =
            fun n => (gB n : ℝ) / 2 ^ (n + 1) := by
          ext n
          congr 1
          have hmap : PowerSeries.map (Int.castRingHom ℚ)
              ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B_int ^ n) =
              (1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B ^ n := by
            rw [hB_eq, map_mul, map_pow, map_pow, map_add, map_one, PowerSeries.map_X]
          rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom]
          simp [gB]
        rw [hfun_eq] at hs2
        have hreal : (diffSum (2 * k) gB : ℝ) = 0 := hs1.unique hs2
        exact_mod_cast hreal
      have hgL_mod : (diffSum (2 * k) gL : ZMod 3) = 0 := by
        have hgL_congr : ∀ n : ℕ,
            (gL n : ZMod 3) =
              ((∑ j ∈ Finset.Icc 1 k,
                (Nat.choose (n ^ 2) j : ℤ) * PowerSeries.coeff k ((B_lift - 1) ^ j) : ℤ) : ZMod 3) := by
          intro n
          have h1 : (gL n : ZMod 3) =
              PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (n * (n - 1) / 2) *
                B0 ^ n) := by
            have hmap : PowerSeries.map (Int.castRingHom (ZMod 3))
                ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B_lift ^ n) =
                (1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B0 ^ n := by
              rw [← hBlift_mod, map_mul, map_pow, map_pow, map_add, map_one, PowerSeries.map_X]
            rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom]
          have h2 : (1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (n * (n - 1) / 2) * B0 ^ n =
              B0 ^ (n ^ 2) := by
            rw [← hB0_sq, ← pow_mul, ← pow_add]
            congr 1
            have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
            have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
            cases n with
            | zero => simp
            | succ n =>
              rw [hmul]
              simp only [Nat.add_sub_cancel]
              ring
          have h3 : PowerSeries.coeff k (B0 ^ (n ^ 2)) =
              ((PowerSeries.coeff k (B_lift ^ (n ^ 2)) : ℤ) : ZMod 3) := by
            have hmap : PowerSeries.map (Int.castRingHom (ZMod 3)) (B_lift ^ (n ^ 2)) =
                B0 ^ (n ^ 2) := by
              rw [map_pow, hBlift_mod]
            rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom]
          rw [h1, h2, h3, coeff_pow_eq_sum_choose hBlift_const k (n ^ 2)]
          rw [sum_range_succ_eq_zero_add_Icc]
          have hc0 : PowerSeries.coeff k ((B_lift - 1) ^ 0) = 0 := by
            rw [pow_zero, PowerSeries.coeff_one, if_neg hk0]
          rw [hc0, mul_zero, zero_add]
        have hds_congr : (diffSum (2 * k) gL : ZMod 3) =
            (diffSum (2 * k) (fun n => ∑ j ∈ Finset.Icc 1 k,
              (Nat.choose (n ^ 2) j : ℤ) * PowerSeries.coeff k ((B_lift - 1) ^ j)) : ZMod 3) := by
          simp only [diffSum, Int.cast_sum]
          apply Finset.sum_congr rfl
          intro r _
          exact fwdDiff_iterate_congr_mod hgL_congr r 0
        rw [hds_congr]
        simp only [diffSum]
        have hswap : ∑ r ∈ Finset.range (2 * k + 1),
            fwdDiff^[r] (fun n => ∑ j ∈ Finset.Icc 1 k,
              (Nat.choose (n ^ 2) j : ℤ) * PowerSeries.coeff k ((B_lift - 1) ^ j)) 0 =
            ∑ j ∈ Finset.Icc 1 k,
              diffSum (2 * k) (fun n => (Nat.choose (n ^ 2) j : ℤ)) *
                PowerSeries.coeff k ((B_lift - 1) ^ j) := by
          calc ∑ r ∈ Finset.range (2 * k + 1),
                fwdDiff^[r] (fun n => ∑ j ∈ Finset.Icc 1 k,
                  (Nat.choose (n ^ 2) j : ℤ) * PowerSeries.coeff k ((B_lift - 1) ^ j)) 0
              = ∑ r ∈ Finset.range (2 * k + 1), ∑ j ∈ Finset.Icc 1 k,
                  fwdDiff^[r] (fun n => (Nat.choose (n ^ 2) j : ℤ)) 0 *
                    PowerSeries.coeff k ((B_lift - 1) ^ j) := by
                apply Finset.sum_congr rfl
                intro r _
                rw [fwdDiff_iterate_sum]
                apply Finset.sum_congr rfl
                intro j _
                rw [fwdDiff_iterate_mul_const]
            _ = ∑ j ∈ Finset.Icc 1 k, ∑ r ∈ Finset.range (2 * k + 1),
                  fwdDiff^[r] (fun n => (Nat.choose (n ^ 2) j : ℤ)) 0 *
                    PowerSeries.coeff k ((B_lift - 1) ^ j) := Finset.sum_comm
            _ = ∑ j ∈ Finset.Icc 1 k,
                  diffSum (2 * k) (fun n => (Nat.choose (n ^ 2) j : ℤ)) *
                    PowerSeries.coeff k ((B_lift - 1) ^ j) := by
                apply Finset.sum_congr rfl
                intro j _
                rw [← Finset.sum_mul]
                rfl
        rw [hswap, Int.cast_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        rw [Int.cast_mul]
        have htrunc : diffSum (2 * k) (fun n => (Nat.choose (n ^ 2) j : ℤ)) =
            diffSum (2 * j) (fun n => (Nat.choose (n ^ 2) j : ℤ)) := by
          simp only [diffSum]
          symm
          apply Finset.sum_subset (Finset.range_mono (by omega : 2 * j + 1 ≤ 2 * k + 1))
          intro r hr1 hr2
          simp only [Finset.mem_range, not_lt] at hr1 hr2
          have hP : fwdDiff^[2 * j + 1] (fun n => (Nat.choose (n ^ 2) j : ℤ)) = 0 := by
            set P : Polynomial ℚ :=
              (∏ i ∈ Finset.range j, (Polynomial.X ^ 2 - Polynomial.C (i : ℚ))) *
                Polynomial.C ((j.factorial : ℚ)⁻¹)
            have hP_deg : P.natDegree ≤ 2 * j := by
              calc P.natDegree ≤ (∏ i ∈ Finset.range j,
                    (Polynomial.X ^ 2 - Polynomial.C (i : ℚ))).natDegree +
                    (Polynomial.C ((j.factorial : ℚ)⁻¹)).natDegree := Polynomial.natDegree_mul_le
                _ ≤ (∑ i ∈ Finset.range j,
                    (Polynomial.X ^ 2 - Polynomial.C (i : ℚ)).natDegree) + 0 := by
                    gcongr
                    · exact Polynomial.natDegree_prod_le _ _
                    · simp
                _ ≤ (∑ _i ∈ Finset.range j, 2) + 0 := by
                    gcongr with i _
                    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
                _ = 2 * j := by simp [mul_comm]
            apply fwdDiff_eq_zero_of_poly (2 * j) _ P hP_deg
            intro n
            simp only [P, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
            have hsq : ((n ^ 2 : ℕ) : ℚ) = (n : ℚ) ^ 2 := by push_cast; rfl
            rw [← hsq, descProd_eval_nat]
            simp
          obtain ⟨t, rfl⟩ : ∃ t, r = t + (2 * j + 1) := ⟨r - (2 * j + 1), by omega⟩
          rw [Function.iterate_add_apply, hP]
          exact congr_fun (fwdDiff_iterate_zero t) 0
        rw [htrunc, diffSum_choose_sq_dvd_three j hj1, zero_mul]
      set d_int : ℤ := PowerSeries.coeff k B_int - PowerSeries.coeff k B_lift
      have hdiff_mod : ∀ n : ℕ,
          ((gB n - gL n : ℤ) : ZMod 3) = (((n : ℤ) * d_int : ℤ) : ZMod 3) := by
        intro n
        have h1 : (gB n : ZMod 3) =
            PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (n * (n - 1) / 2) *
              B_mod ^ n) := by
          have hmap : PowerSeries.map (Int.castRingHom (ZMod 3))
              ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B_int ^ n) =
              (1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B_mod ^ n := by
            rw [map_mul, map_pow, map_pow, map_add, map_one, PowerSeries.map_X]
          rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom]
        have h2 : (gL n : ZMod 3) =
            PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries (ZMod 3)) ^ (n * (n - 1) / 2) *
              B0 ^ n) := by
          have hmap : PowerSeries.map (Int.castRingHom (ZMod 3))
              ((1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B_lift ^ n) =
              (1 + PowerSeries.X) ^ (n * (n - 1) / 2) * B0 ^ n := by
            rw [← hBlift_mod, map_mul, map_pow, map_pow, map_add, map_one, PowerSeries.map_X]
          rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom]
        rw [Int.cast_sub, h1, h2,
          coeff_sub_pow_of_lt_eq_zero hk1 hB0_const ih n]
        have hd : (d_int : ZMod 3) = PowerSeries.coeff k B_mod - PowerSeries.coeff k B0 := by
          simp only [d_int, Int.cast_sub, B_mod, ← hBlift_mod, PowerSeries.coeff_map,
            Int.coe_castRingHom]
        rw [Int.cast_mul, Int.cast_natCast, hd]
      have hds_diff : (diffSum (2 * k) (fun n => gB n - gL n) : ZMod 3) =
          (diffSum (2 * k) (fun n => (n : ℤ) * d_int) : ZMod 3) := by
        simp only [diffSum, Int.cast_sum]
        apply Finset.sum_congr rfl
        intro r _
        exact fwdDiff_iterate_congr_mod hdiff_mod r 0
      have hds_lhs : (diffSum (2 * k) (fun n => gB n - gL n) : ZMod 3) = 0 := by
        have : diffSum (2 * k) (fun n => gB n - gL n) =
            diffSum (2 * k) gB - diffSum (2 * k) gL := by
          simp only [diffSum]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro r _
          rw [fwdDiff_iterate_sub]
        rw [this, Int.cast_sub, hgB_sum, Int.cast_zero, hgL_mod, sub_self]
      have hds_rhs : (diffSum (2 * k) (fun n => (n : ℤ) * d_int) : ZMod 3) = (d_int : ZMod 3) := by
        have : diffSum (2 * k) (fun n => (n : ℤ) * d_int) =
            diffSum (2 * k) (fun n : ℕ => (n : ℤ)) * d_int := by
          simp only [diffSum]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r _
          rw [fwdDiff_iterate_mul_const]
        rw [this, diffSum_id (2 * k) (by omega), one_mul]
      rw [hds_lhs, hds_rhs] at hds_diff
      have hd : (d_int : ZMod 3) = PowerSeries.coeff k B_mod - PowerSeries.coeff k B0 := by
        simp only [d_int, Int.cast_sub, B_mod, ← hBlift_mod, PowerSeries.coeff_map,
          Int.coe_castRingHom]
      rw [hd] at hds_diff
      exact sub_eq_zero.mp hds_diff.symm
  have hB_mod_full : B_mod = B0 := PowerSeries.ext hB_mod_eq
  let A_mod : PowerSeries (ZMod 3) := PowerSeries.map (Int.castRingHom (ZMod 3)) A_int
  have hA_mod_eq : A_mod = A0 := by
    have hBA_mod : B0 * A_mod = 1 := by
      rw [← hB_mod_full, ← map_mul, hBA_int, map_one]
    calc A_mod = 1 * A_mod := (one_mul _).symm
      _ = (A0 * B0) * A_mod := by rw [hA0B0]
      _ = A0 * (B0 * A_mod) := mul_assoc _ _ _
      _ = A0 * 1 := by rw [hBA_mod]
      _ = A0 := mul_one _
  intro k
  have hk_mod : (a k : ZMod 3) = (cantor3 k : ZMod 3) := by
    have h := congr_arg (PowerSeries.coeff k) hA_mod_eq
    simpa [A_mod, A_int, A0] using h
  have hdvd : (3 : ℤ) ∣ a k - cantor3 k := by
    change ((3 : ℕ) : ℤ) ∣ a k - cantor3 k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hk_mod, sub_self]
  have hmod_eq : a k % 3 = cantor3 k % 3 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  rw [hmod_eq]
  simp only [cantor3]
  split_ifs <;> norm_num
