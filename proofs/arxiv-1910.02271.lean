import OMAStatements.S_arxiv_1910_02271

/-!
The off-diagonal coefficient vanishes beyond the midpoint. On even grids
the first half has a characteristic polynomial with a single repeated root
tending to zero. On odd grids one extra coupled vertex changes the
determinant at that point. Its modulus stays bounded below exponentially
in the dimension. The truncated logarithm of the modulus therefore has
different root averages along the two subsequences.
-/

open Polynomial Complex Filter
open scoped Topology BigOperators

namespace SamplingJacobi
noncomputable section

open OMA.S_arxiv_1910_02271

def a (x : ℝ) : ℂ := Real.sqrt (max 0 (2 * x * (1 - 2 * x)))
def b (x : ℝ) : ℂ := (min 1 (4 * x - 1) : ℝ) * Complex.I

private def Y (c : ℂ) : ℂ[X] := X - C c

private def step (c s : ℂ) (p : ℂ[X]) : ℂ[X] :=
  (Y c + C (c * s)) * p - C c * Y c * derivative p

private def q (c l : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | j + 1 => step c (l - j - 1) (q c l j)

private theorem step_swap (c s t : ℂ) (p : ℂ[X]) :
    step c s (step c t p) = step c t (step c s p) := by
  simp only [step, derivative_sub, derivative_mul, derivative_add, derivative_C, Y,
    derivative_X, add_zero, sub_zero, zero_mul, one_mul, zero_add]
  ring

private theorem q_shift (c l : ℂ) (j : ℕ) :
    q c l (j+1) = step c (l-1) (q c (l-1) j) := by
  induction j with
  | zero => simp [q]
  | succ j ih =>
    rw [q, ih, step_swap, q]
    congr 2
    push_cast
    ring

private theorem q_even (c : ℂ) (j : ℕ) : q c j j = Y c ^ j := by
  induction j with
  | zero => simp [q]
  | succ j ih =>
    rw [q_shift, Nat.cast_succ, add_sub_cancel_right, ih]
    cases j with
    | zero => simp [step]
    | succ j =>
      simp only [step, derivative_pow, Y, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one, Nat.cast_succ, map_mul]
      rw [pow_succ (X - C c) (j+1), pow_succ (X - C c) j]
      rw [show j + 1 - 1 = j by omega]
      ring

private theorem q_E (c l : ℂ) (j : ℕ) :
    Y c * derivative (q c l (j+1)) =
      C (j+1 : ℂ) * q c l (j+1) - C (c * (j+1 : ℂ) * (l-j-1)) * q c l j := by
  induction j with
  | zero =>
    simp [q, step, Y]
  | succ j ih =>
    have h1 : q c l (j+2) =
        (Y c + C (c * (l - (j:ℂ) - 2))) * q c l (j+1) -
        C c * (Y c * derivative (q c l (j+1))) := by
      rw [q, step, mul_assoc]
      push_cast
      congr 3
      ring
    have h2 : step c (l - (j:ℂ) - 2) (q c l j) = q c l (j+1) - C c * q c l j := by
      rw [q, step, step]
      simp only [map_sub, map_mul, map_one, map_ofNat]
      ring
    have h3 (s : ℂ) (p : ℂ[X]) :
        Y c * derivative (step c s p) =
          step c s (Y c * derivative p) + Y c * p := by
      simp only [step, derivative_sub, derivative_mul, derivative_add, derivative_C, Y,
        derivative_X, add_zero, sub_zero, zero_mul, one_mul, zero_add]
      ring
    have hs (s t : ℂ) (p r : ℂ[X]) :
        step c s (C t * p - r) = C t * step c s p - step c s r := by
      simp only [step, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
      ring
    have hm (s t : ℂ) (p : ℂ[X]) :
        step c s (C t * p) = C t * step c s p := by
      simp only [step, derivative_mul, derivative_C, zero_mul, zero_add]
      ring
    conv_lhs => rw [q]
    rw [show l - (↑(j+1) : ℂ) - 1 = l - (j:ℂ) - 2 by push_cast; ring, h3, ih, hs,
      hm, h2]
    have hstep : step c (l - (j:ℂ) - 2) (q c l (j+1)) = q c l (j+2) := by
      change step c (l - (j:ℂ) - 2) (q c l (j+1)) =
        step c (l - (↑(j+1):ℂ) - 1) (q c l (j+1))
      rw [show l - (↑(j+1):ℂ) - 1 = l - (j:ℂ) - 2 by push_cast; ring]
    rw [hstep, h1, ih]
    push_cast
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
    ring

private theorem q_three (c l : ℂ) (j : ℕ) :
    q c l (j+2) =
      (X - C (c * (2 * (j + 2 : ℂ) - l))) * q c l (j+1) +
      C (c^2 * (j+1 : ℂ) * (l-j-1)) * q c l j := by
  conv_lhs => rw [q, step, mul_assoc, q_E]
  push_cast
  simp only [Y, map_sub, map_add, map_mul, map_one, map_ofNat, map_pow]
  ring


private theorem q_eval (c l : ℂ) (j : ℕ) :
    (q c l j).eval c = ∏ k ∈ Finset.range j, c * (l - (k : ℂ) - 1) := by
  induction j with
  | zero => simp [q]
  | succ j ih =>
    rw [q, Finset.prod_range_succ]
    simp [step, Y, ih, mul_comm]

private def scale (n : ℕ) : ℂ := Complex.I / ((n : ℂ) / 2)

private theorem scale_mul (n : ℕ) (hn : n ≠ 0) :
    scale n * ((n : ℂ) / 2) = Complex.I := by
  unfold scale
  field_simp

private theorem a_formula {n k : ℕ} (hn : n ≠ 0) (hk : 2*k ≤ n) :
    a ((k : ℝ) / n) ^ 2 = -(scale n ^ 2 * (k:ℂ) * ((n:ℂ)/2 - k)) := by
  have hnp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkr : (2:ℝ) * k ≤ n := by exact_mod_cast hk
  have h0 : 0 ≤ 2 * ((k:ℝ) / n) * (1 - 2 * ((k:ℝ) / n)) := by
    have hh : (k:ℝ) / n ≤ 1 / 2 := by apply (div_le_iff₀ hnp).2; linarith
    exact mul_nonneg (by positivity) (by linarith)
  rw [a, max_eq_right h0, ← ofReal_pow, Real.sq_sqrt h0]
  push_cast
  unfold scale
  field_simp
  rw [show Complex.I ^ 2 = -1 by exact Complex.I_sq]
  ring

private theorem a_zero {n k : ℕ} (hn : n ≠ 0) (hk : n ≤ 2*k) :
    a ((k : ℝ) / n) = 0 := by
  have hnp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkr : (n:ℝ) ≤ 2*k := by exact_mod_cast hk
  have hh : 1 / 2 ≤ (k:ℝ) / n := by apply (le_div_iff₀ hnp).2; linarith
  have h0 : 2 * ((k:ℝ) / n) * (1 - 2 * ((k:ℝ) / n)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  simp [a, max_eq_left h0]

private theorem b_formula {n k : ℕ} (hn : n ≠ 0) (hk : 2*k ≤ n) :
    b ((k : ℝ) / n) = scale n * (2 * k - (n:ℂ)/2) := by
  have hnp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkr : (2:ℝ) * k ≤ n := by exact_mod_cast hk
  have hh : (k:ℝ) / n ≤ 1/2 := by apply (div_le_iff₀ hnp).2; linarith
  rw [b, min_eq_right (by linarith)]
  push_cast
  unfold scale
  field_simp
  ring

private theorem b_clamp {n k : ℕ} (hn : n ≠ 0) (hk : n ≤ 2*k) :
    b ((k : ℝ) / n) = Complex.I := by
  have hnp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkr : (n:ℝ) ≤ 2*k := by exact_mod_cast hk
  have hh : 1/2 ≤ (k:ℝ) / n := by apply (le_div_iff₀ hnp).2; linarith
  simp [b, min_eq_left (show 1 ≤ 4*((k:ℝ)/n)-1 by linarith)]

private theorem sampled_q (n : ℕ) (hn : n ≠ 0) (k : ℕ) (hk : 2*k ≤ n) :
    sampled a b n k = q (scale n) ((n:ℂ)/2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sampled, q]
  | one =>
    have hb := b_formula hn hk
    simp only [Nat.cast_one] at hb
    simp only [sampled, q, step, derivative_one, mul_zero, sub_zero, mul_one, Nat.cast_zero]
    rw [hb]
    simp only [Y, map_mul, map_sub, map_one, map_ofNat]
    ring
  | more k ih₀ ih₁ =>
    rw [sampled, q_three, ih₀ (by omega), ih₁ (by omega)]
    have hb := b_formula hn hk
    have ha := a_formula (k := k+1) hn (by omega)
    push_cast at hb ha
    rw [hb, ha, map_neg]
    simp only [map_mul, map_sub, map_add, map_one]
    ring

private theorem sampled_tail {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    (hkn : n ≤ 2*k) (j : ℕ) :
    sampled a b n (k+j) = (X - C Complex.I)^j * sampled a b n k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : k + (j+1) = (k+j-1)+2 := by omega
    rw [hs, sampled]
    have hb := b_clamp (k := k+(j+1)) hn (by omega)
    have ha := a_zero (k := k+j) hn (by omega)
    push_cast at hb ha
    have h1 : (↑(k+j-1) : ℝ) + 2 = (k:ℝ) + ((j:ℝ)+1) := by exact_mod_cast (by omega : (k+j-1)+2 = k+(j+1))
    have h2 : (↑(k+j-1) : ℝ) + 1 = (k:ℝ) + j := by exact_mod_cast (by omega : (k+j-1)+1 = k+j)
    rw [h1, h2, hb, ha]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), map_zero, zero_mul, sub_zero]
    rw [show (k+j-1)+1 = k+j by omega, ih, pow_succ']
    ring

private theorem sampled_even (m : ℕ) (hm : 0 < m) :
    sampled a b (2*m) (2*m) = (X-C Complex.I)^m * Y (scale (2*m))^m := by
  have hn : 2*m ≠ 0 := by omega
  have htail := sampled_tail hn hm (le_refl (2*m)) m
  rw [show m+m = 2*m by omega, sampled_q _ hn _ (le_refl (2*m))] at htail
  rw [htail, show (((2*m : ℕ):ℂ)/2) = (m:ℂ) by push_cast; ring, q_even]

private theorem sampled_odd (m : ℕ) (hm : 0 < m) :
    let n := 2*m+1
    let c := scale n
    let l : ℂ := (n:ℂ)/2
    (sampled a b n n).eval c =
      (c-Complex.I)^m * (c/2) * ∏ k ∈ Finset.range m, c * (l - (k:ℂ) - 1) := by
  dsimp only
  let n := 2*m+1
  let c := scale n
  let l : ℂ := (n:ℂ)/2
  change (sampled a b n n).eval c = (c-Complex.I)^m * (c/2) *
    ∏ k ∈ Finset.range m, c * (l - (k:ℂ) - 1)
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hl : l = (m:ℂ) + 1/2 := by dsimp [l,n]; push_cast; ring
  have hi : c*l = Complex.I := scale_mul n hn
  have htail := sampled_tail hn (k := m+1) (by omega) (by dsimp [n]; omega) m
  rw [show m+1+m = n by dsimp [n]; omega] at htail
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hnext :
      sampled a b n ((k+1)+1) = q c l (k+2) + C c * q c l (k+1) := by
    rw [sampled, q_three, sampled_q n hn k (by dsimp [n]; omega),
      sampled_q n hn (k+1) (by dsimp [n]; omega)]
    have hb := b_clamp (k := k+2) hn (by dsimp [n]; omega)
    have ha := a_formula (k := k+1) hn (by dsimp [n]; omega)
    push_cast at hb ha
    rw [hb, ha, ← hi]
    change (X - C (c*l)) * q c l (k+1) -
      C (-(c^2 * ((k:ℂ)+1) * (l - ((k:ℂ)+1)))) * q c l k = _
    have hcoef : c * (2 * ((k:ℂ)+2) - l) = c*l+c := by rw [hl]; push_cast; ring
    rw [hcoef]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one]
    ring
  rw [htail, hnext]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_add]
  rw [q_eval c l (k+2), q_eval c l (k+1), Finset.prod_range_succ (n := k+1), hl]
  push_cast
  ring


private theorem abs_scale (n : ℕ) : ‖scale n‖ = 2 / (n:ℝ) := by
  simp [scale, div_div_eq_mul_div]

private theorem lower_factorial (m : ℕ) (hm : 0 < m) :
    Real.exp (-3 * (m:ℝ)) ≤ (m.factorial:ℝ) / (2*m+1)^m := by
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hmp1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have h2 : Real.exp (-2) ≤ (m:ℝ) / (2*m+1) := by
    rw [Real.exp_neg]
    apply le_trans (inv_anti₀ (by norm_num : (0:ℝ)<3) h1)
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have h3 := Real.pow_div_factorial_le_exp (m:ℝ) (le_of_lt hmp) m
  have h4 : (m:ℝ)^m ≤ Real.exp m * m.factorial :=
    (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)).1 h3
  calc
    _ = (Real.exp (-2))^m / Real.exp m := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      ring
    _ ≤ ((m:ℝ) / (2*m+1))^m / Real.exp m :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) h2 _) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [div_pow, div_div, mul_comm ((2*(m:ℝ)+1)^m), ← div_div]
      gcongr
      exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using h4)

private theorem odd_eval_lower (m : ℕ) (hm : 0 < m) :
    Real.exp (-4 * (↑(2*m+1):ℝ)) ≤ ‖(sampled a b (2*m+1) (2*m+1)).eval (scale (2*m+1))‖ := by
  rw [sampled_odd m hm]
  set n := 2*m+1 with hn
  set c := scale n with hc
  have hmp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (n:ℝ) = 2*(m:ℝ)+1 := by rw [hn]; push_cast; ring
  have hn3 : (3:ℝ) ≤ n := by linarith
  have hnp : (0:ℝ) < n := by linarith
  have hcn : ‖c‖ = 2/(n:ℝ) := abs_scale n
  have hexp : Real.exp (-2) ≤ (1:ℝ)/3 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 2])
  have hA : Real.exp (-2) ≤ ‖c - Complex.I‖ := by
    have hnorm : ‖Complex.I‖ ≤ ‖c - Complex.I‖ + ‖c‖ := by
      simpa [sub_sub_cancel, add_comm] using norm_sub_le c (c - Complex.I)
    rw [Complex.norm_I, hcn] at hnorm
    have : 2 / (n:ℝ) ≤ 2/3 := by gcongr
    linarith
  have hB : Real.exp (-2*(m:ℝ)) ≤ ‖c/2‖ := by
    have hnat (j : ℕ) : 2*j+1 ≤ 3^j := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
    have hnle : (n:ℝ) ≤ 3^m := by rw [hn]; exact_mod_cast hnat m
    rw [norm_div, hcn, Complex.norm_ofNat, show (2/(n:ℝ))/2 = 1/n by ring,
      mul_comm (-2), Real.exp_nat_mul]
    calc
      _ ≤ ((1:ℝ)/3)^m := pow_le_pow_left₀ (Real.exp_nonneg _) hexp m
      _ = (1:ℝ) / 3^m := by rw [div_pow, one_pow]
      _ ≤ _ := one_div_le_one_div_of_le hnp hnle
  have hprod :
      (m.factorial:ℝ) / (n:ℝ)^m ≤
        ∏ k ∈ Finset.range m, ‖c * ((n:ℂ)/2 - (k:ℂ) - 1)‖ := by
    have hfac : ∏ k ∈ Finset.range m, ((m:ℝ) - k) = (m.factorial:ℝ) := by
      rw [← Finset.prod_range_reflect]
      have he (k : ℕ) (hk : k ∈ Finset.range m) : (m:ℝ) - (↑(m-1-k):ℝ) = (↑(k+1):ℝ) := by
        have hlt := Finset.mem_range.mp hk
        rw [← Nat.cast_sub (show m-1-k ≤ m by omega)]
        norm_cast
        omega
      rw [Finset.prod_congr rfl he, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    have hp : (∏ _k ∈ Finset.range m, (n:ℝ)) = (n:ℝ)^m := by simp
    rw [← hfac, ← hp, ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod
    · intro k hk
      have hlt := Finset.mem_range.mp hk
      have hkr : (k:ℝ) ≤ m := by exact_mod_cast hlt.le
      positivity
    · intro k hk
      have hlt := Finset.mem_range.mp hk
      have hkr : (k:ℝ)+1 ≤ m := by exact_mod_cast hlt
      have he : (n:ℂ)/2 - (k:ℂ) - 1 = (((n:ℝ)/2 - (k:ℝ) - 1 : ℝ):ℂ) := by push_cast; ring
      rw [norm_mul, hcn, he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      apply (div_le_iff₀ hnp).2
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hnp.ne']
      linarith
  have hC := (lower_factorial m hm).trans (by simpa only [hnR] using hprod)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_prod]
  have hp : (Real.exp (-2))^m ≤ ‖c - Complex.I‖^m :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hA _
  calc
    _ ≤ Real.exp (-7 * (m:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-2))^m * Real.exp (-2*(m:ℝ)) * Real.exp (-3*(m:ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by gcongr

private theorem sampled_degree (a b : ℝ → ℂ) (n k : ℕ) :
    (sampled a b n k).Monic ∧ (sampled a b n k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sampled]
  | one => simp [sampled, monic_X_sub_C]
  | more k ih₀ ih₁ =>
    rw [sampled]
    have hp := (monic_X_sub_C (b ((k+2:ℝ)/n))).mul ih₁.1
    have hd := (monic_X_sub_C (b ((k+2:ℝ)/n))).natDegree_mul ih₁.1
    have hg := natDegree_C_mul_le (a ((k+1:ℝ)/n)^2) (sampled a b n k)
    simp only [natDegree_X_sub_C, ih₁.2] at hd
    rw [ih₀.2] at hg
    have hlt : _ < _ := hg.trans_lt (show k < (_ * sampled a b n (k+1)).natDegree by rw [hd]; omega)
    exact ⟨hp.sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (by omega)⟩

private theorem b_norm {x : ℝ} (hx : 0 ≤ x) : ‖b x‖ ≤ 1 := by
  rw [b, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  exact abs_le.2 ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

private theorem a_norm (x : ℝ) : ‖a x ^ 2‖ ≤ 1 := by
  rw [a, ← ofReal_pow, Real.sq_sqrt (le_max_left _ _), norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (by nlinarith [sq_nonneg (2*x-1/2)])

private theorem root_bound (n : ℕ) (z : ℂ) (hz : z ∈ (sampled a b n n).roots) : ‖z‖ ≤ 4 := by
  by_contra! h
  have he (k : ℕ) :
      1 ≤ ‖(sampled a b n k).eval z‖ ∧
        ‖(sampled a b n k).eval z‖ ≤ ‖(sampled a b n (k+1)).eval z‖ := by
    induction k with
    | zero =>
      have hb := b_norm (x := 1/(n:ℝ)) (by positivity)
      have hh : ‖z‖ ≤ ‖z-b (1/(n:ℝ))‖+‖b (1/(n:ℝ))‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z-b (1/(n:ℝ))) (b (1/(n:ℝ)))
      simp only [sampled, eval_one, norm_one, eval_sub, eval_X, eval_C]
      exact ⟨le_refl _, by linarith⟩
    | succ k ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      have hb := b_norm (x := (k+2:ℝ)/n) (by positivity)
      have ha := a_norm ((k+1:ℝ)/n)
      have hh : ‖z‖ ≤ ‖z-b ((k+2:ℝ)/n)‖+‖b ((k+2:ℝ)/n)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z-b ((k+2:ℝ)/n)) (b ((k+2:ℝ)/n))
      have hd : 3 ≤ ‖z - b ((k+2:ℝ)/n)‖ := by linarith
      change ‖(sampled a b n (k+1)).eval z‖ ≤ ‖(sampled a b n (k+2)).eval z‖
      conv_rhs => rw [sampled]
      simp only [eval_sub, eval_mul, eval_X, eval_C]
      have ht := norm_add_le
        ((z - b ((k+2:ℝ)/n)) * (sampled a b n (k+1)).eval z -
          a ((k+1:ℝ)/n)^2 * (sampled a b n k).eval z)
        (a ((k+1:ℝ)/n)^2 * (sampled a b n k).eval z)
      rw [sub_add_cancel, norm_mul (z - _), norm_mul (a _ ^ 2)] at ht
      have ht₁ := mul_le_mul_of_nonneg_right hd (norm_nonneg ((sampled a b n (k+1)).eval z))
      have ht₂ := mul_le_mul_of_nonneg_right ha (norm_nonneg ((sampled a b n k).eval z))
      linarith [ih.2]
  have hz0 := (mem_roots (sampled_degree a b n n).1.ne_zero).1 hz
  change (sampled a b n n).eval z = 0 at hz0
  have hn := (he n).1
  rw [hz0, norm_zero] at hn
  linarith


private def ε : ℝ := Real.exp (-20)
private def window (z : ℂ) : ℝ := max ε (min 4 ‖z‖)
private def test (z : ℂ) : ℝ := Real.log (window z)

private theorem eps_pos : 0 < ε := Real.exp_pos _
private theorem eps_le_one : ε ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
private theorem window_pos (z : ℂ) : 0 < window z :=
  eps_pos.trans_le (le_max_left _ _)

private theorem test_cont : Continuous test := by
  unfold test window
  exact (continuous_const.max (continuous_const.min continuous_norm)).log
    (fun z => (window_pos z).ne')

private theorem test_bdd (z : ℂ) : |test z| ≤ 20 := by
  have hlow : -20 ≤ test z := by
    have h := Real.log_le_log eps_pos (le_max_left ε (min 4 ‖z‖))
    simpa [test, window, ε] using h
  have hhigh : test z ≤ 3 :=
    (Real.log_le_log (window_pos z)
      (max_le (eps_le_one.trans (by norm_num)) (min_le_left _ _))).trans
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
  exact abs_le.2 ⟨hlow, hhigh.trans (by norm_num)⟩

private theorem test_at_I : test Complex.I = 0 := by
  simp [test, window, norm_I, max_eq_right eps_le_one]

private theorem test_near_zero {z : ℂ} (h : ‖z‖ ≤ ε) : test z = -20 := by
  rw [test, window, max_eq_left ((min_le_right _ _).trans h), ε, Real.log_exp]

private theorem even_average (m : ℕ) (hm : 0 < m) (hc : ‖scale (2*m)‖ ≤ ε) :
    rootAverage (sampled a b (2*m) (2*m)) (2*m) test = -10 := by
  have hp : (X-C Complex.I)^m * Y (scale (2*m))^m ≠ 0 := by
    unfold Y
    exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))
  rw [rootAverage, sampled_even m hm, roots_mul hp]
  simp only [Y, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton, Multiset.map_add,
    Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, test_at_I,
    test_near_zero hc, nsmul_eq_mul, mul_zero, zero_add]
  have hmn : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp
  ring

private theorem norm_product_bound (s : Multiset ℂ) (c : ℂ)
    (hc : ‖c‖ ≤ ε) (hs : ∀ z ∈ s, ‖z‖ ≤ 4) :
    ‖(s.map (fun z => c-z)).prod‖ ≤ Real.exp ((s.map test).sum + s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz4 := hs z (Multiset.mem_cons_self z s)
    have hz : ‖c - z‖ ≤ Real.exp (test z + 1) := by
      have h1 : ε ≤ window z := le_max_left _ _
      have h2 : ‖z‖ ≤ window z := by
        unfold window
        rw [min_eq_right hz4]
        exact le_max_right _ _
      calc
        _ ≤ ‖c‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ window z * 2 := by linarith
        _ ≤ Real.exp (test z + 1) := by
          rw [Real.exp_add, test, Real.exp_log (window_pos z)]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1])
            (window_pos z).le
    have ht := ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, norm_mul]
    rw [show test z + (s.map test).sum + ((s.card:ℝ)+1) =
      (test z + 1) + ((s.map test).sum + s.card) by ring, Real.exp_add]
    exact mul_le_mul hz ht (norm_nonneg _) (Real.exp_nonneg _)

private theorem odd_average (m : ℕ) (hm : 0 < m) (hc : ‖scale (2*m+1)‖ ≤ ε) :
    -5 ≤ rootAverage (sampled a b (2*m+1) (2*m+1)) (2*m+1) test := by
  let n := 2*m+1
  let p := sampled a b n n
  have hp : p.Monic := (sampled_degree a b n n).1
  have hsp : p.Splits := IsAlgClosed.splits _
  have hcard : p.roots.card = n := hsp.natDegree_eq_card_roots.symm.trans
    (sampled_degree a b n n).2
  have hlo := odd_eval_lower m hm
  have hhi := norm_product_bound p.roots (scale n) hc (root_bound n)
  rw [← hsp.eval_eq_prod_roots_of_monic hp, hcard] at hhi
  have hlog := Real.exp_le_exp.mp (hlo.trans hhi)
  have hnpos : (0:ℝ) < n := by dsimp [n]; positivity
  change -5 ≤ ((p.roots.map test).sum / (n:ℝ))
  apply (le_div_iff₀ hnpos).2
  change -4 * (n:ℝ) ≤ (p.roots.map test).sum + (n:ℝ) at hlog
  linarith

private theorem eventually_scale :
    ∀ᶠ n : ℕ in atTop, ‖scale n‖ ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hnR : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn' := hN.trans_le hnR
  have hnp : (0:ℝ) < n := (div_pos (by norm_num) eps_pos).trans hn'
  rw [abs_scale]
  apply (div_le_iff₀ hnp).2
  have hh := (div_lt_iff₀ eps_pos).1 hn'
  linarith

/-- A bounded continuous test whose root averages fail to converge. -/
theorem nonconvergence : type_of% @OMA.S_arxiv_1910_02271.main := by
  refine ⟨a, b, ?_, ?_, test, test_cont, ⟨20, test_bdd⟩, ?_⟩
  · unfold a
    fun_prop
  · unfold b
    fun_prop
  rintro ⟨L,hL⟩
  have he : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    exact eventually_atTop.2 ⟨N, fun m hm => by omega⟩
  have ho : Tendsto (fun m : ℕ => 2*m+1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    exact eventually_atTop.2 ⟨N, fun m hm => by omega⟩
  have hep : ∀ᶠ m : ℕ in atTop, rootAverage (sampled a b (2*m) (2*m)) (2*m) test = -10 := by
    filter_upwards [he.eventually eventually_scale, eventually_gt_atTop (0:ℕ)] with m hm hp
    exact even_average m hp hm
  have hlim : Tendsto (fun m : ℕ => rootAverage (sampled a b (2*m) (2*m)) (2*m) test)
      atTop (𝓝 (-10)) := tendsto_const_nhds.congr' (hep.mono fun _ h => h.symm)
  have hval : L = -10 := tendsto_nhds_unique (hL.comp he) hlim
  have hop : ∀ᶠ m : ℕ in atTop, -5 ≤ rootAverage (sampled a b (2*m+1) (2*m+1)) (2*m+1) test := by
    filter_upwards [ho.eventually eventually_scale, eventually_gt_atTop (0:ℕ)] with m hm hp
    exact odd_average m hp hm
  have hle : -5 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds (hL.comp ho) hop
  linarith

end
end SamplingJacobi

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main :=
  SamplingJacobi.nonconvergence
