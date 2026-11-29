import OMAStatements.S_oeis_a337390

-- Problem: A337390, Bala's conjecture a(n) = [x^n] ((1 + x^2)(1 + x)^2/(1 - x)^2)^n and its
-- double-sum form.
-- Upstream: statements/oeis-a337390.lean (declaration OMA.S_oeis_a337390.main)
--
-- Proof outline. First form: with W = 1/(1 - x), expand ((k x + (1 - x)^2)(1 + x)^2 W^2)^n
-- binomially; the coefficient c(u,m) = [x^u] (1+x)^(2u+2m) W^(2m) satisfies
-- c(u+1,m+1) = c(u+1,m) + 4 c(u,m+1) with the same boundary values as
-- binom(2n,n) binom(n,m) / binom(2m,m), n = u + m, and a factorial identity turns the resulting
-- sum into Sum_j k^(n-j) binom(2j,j) binom(2n,2j); take k = 2.
-- Second form: expand (1 + x^2)^n binomially and use [x^j] (1+x)^(2n) = binom(2n,j) and
-- [x^i] W^(2n) = binom(2n-1+i, i).

namespace OMA.P337390

open OMA.S_oeis_a337390

open PowerSeries

open Finset

/-- `Tk(n,k) = Sum_{j=0..n} k^(n-j) * binomial(2*j,j) * binomial(2*n,2*j)`. -/
def Tk (n k : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), k ^ (n - j) * (2 * j).choose j * (2 * n).choose (2 * j)

/-- `(1 + (k-2)*x + x^2) * (1 + x)^2 / (1 - x)^2`. -/
noncomputable def Fk (k : ℕ) : PowerSeries ℚ :=
  (1 + C ((k : ℚ) - 2) * X + X ^ 2) * (1 + X) ^ 2 * ((1 - X) ^ 2)⁻¹

/-- `W = (1 - x)⁻¹`. -/
noncomputable def W : PowerSeries ℚ := (1 - X)⁻¹

theorem hW : (1 - X) * W = 1 := PowerSeries.mul_inv_cancel _ (by simp)

theorem cW : constantCoeff W = 1 := by
  have h := congrArg constantCoeff hW
  simpa using h

/-- `c(u,m) = [x^u] (1+x)^(2u+2m) (1-x)^(-2m)`. -/
noncomputable def c (u m : ℕ) : ℚ := coeff u ((1 + X) ^ (2 * u + 2 * m) * W ^ (2 * m))

/-- the target `t(u,m) = binom(2n,n) binom(n,m) / binom(2m,m)`, `n = u + m`. -/
noncomputable def t (u m : ℕ) : ℚ :=
  ((2 * (u + m)).choose (u + m) * (u + m).choose m : ℚ) / (2 * m).choose m

theorem coeff_onePlusX_pow (N j : ℕ) : coeff j ((1 + X : PowerSeries ℚ) ^ N) = N.choose j := by
  have : ((1 + X : PowerSeries ℚ) ^ N) = (((1 + Polynomial.X : Polynomial ℚ) ^ N : Polynomial ℚ) :
      PowerSeries ℚ) := by
    simp [Polynomial.coe_pow]
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem c_zero_left (m : ℕ) : c 0 m = 1 := by
  simp [c, cW]

theorem c_zero_right (u : ℕ) : c u 0 = (2 * u).choose u := by
  simp [c, coeff_onePlusX_pow]

theorem c_rec (u m : ℕ) : c (u + 1) (m + 1) = c (u + 1) m + 4 * c u (m + 1) := by
  unfold c
  have key : (1 + X : PowerSeries ℚ) ^ (2 * (u + 1) + 2 * (m + 1)) * W ^ (2 * (m + 1)) =
      (1 + X) ^ (2 * (u + 1) + 2 * m) * W ^ (2 * m) +
      X * (4 * ((1 + X) ^ (2 * u + 2 * (m + 1)) * W ^ (2 * (m + 1)))) := by
    have e1 : 2 * (u + 1) + 2 * (m + 1) = (2 * u + 2 * m + 2) + 2 := by ring
    have e2 : 2 * (u + 1) + 2 * m = 2 * u + 2 * m + 2 := by ring
    have e3 : 2 * u + 2 * (m + 1) = 2 * u + 2 * m + 2 := by ring
    have e4 : W ^ (2 * m) = W ^ (2 * (m + 1)) * (1 - X) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, mul_assoc, ← mul_pow, mul_comm W, hW,
        one_pow, mul_one]
    rw [e1, e2, e3, e4, pow_add]
    ring
  rw [key, map_add, coeff_succ_X_mul, show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm,
    coeff_C_mul]

theorem t_zero_left (m : ℕ) : t 0 m = 1 := by
  unfold t; rw [zero_add, Nat.choose_self]
  have : ((2 * m).choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [Nat.cast_one, mul_one, div_self this]

theorem t_zero_right (u : ℕ) : t u 0 = (2 * u).choose u := by
  simp [t]

theorem cb_succ (n : ℕ) : ((n + 1).centralBinom : ℚ) = 2 * (2 * n + 1) * n.centralBinom / (n + 1) := by
  rw [eq_div_iff (by positivity)]
  have := Nat.succ_mul_centralBinom_succ n
  exact_mod_cast (by rw [mul_comm]; exact this)

theorem a_rec (n i : ℕ) (hi : i ≤ n) :
    ((2 * (n + 1)).choose (n + 1) * (n + 1).choose (i + 1) : ℚ) / (2 * (i + 1)).choose (i + 1) =
    ((2 * n).choose n * n.choose i : ℚ) / (2 * i).choose i +
      4 * (((2 * n).choose n * n.choose (i + 1) : ℚ) / (2 * (i + 1)).choose (i + 1)) := by
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  rw [cb_succ, cb_succ]
  have f2 : ((n + 1).choose (i + 1) : ℚ) = (n + 1) * n.choose i / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
  have f4 : (n.choose (i + 1) : ℚ) = n.choose i * (n - i) / (i + 1) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.choose_succ_right_eq n i
    have h' : ((n - i : ℕ) : ℚ) = n - i := by push_cast [Nat.cast_sub hi]; ring
    rw [← h']; exact_mod_cast this
  rw [f2, f4]
  have h1 : (i.centralBinom : ℚ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero i
  field_simp
  ring

theorem t_rec (u m : ℕ) : t (u + 1) (m + 1) = t (u + 1) m + 4 * t u (m + 1) := by
  unfold t
  rw [show u + 1 + (m + 1) = (u + 1 + m) + 1 by ring, show u + (m + 1) = u + 1 + m by ring]
  exact a_rec (u + 1 + m) m (by omega)

theorem c_eq_t : ∀ u m : ℕ, c u m = t u m
  | 0, m => by rw [c_zero_left, t_zero_left]
  | u + 1, 0 => by rw [c_zero_right, t_zero_right]
  | u + 1, m + 1 => by rw [c_rec, t_rec, c_eq_t (u + 1) m, c_eq_t u (m + 1)]

theorem F_pow (k n : ℕ) : Fk k ^ n = ∑ m ∈ range (n + 1),
    C ((n.choose m : ℚ) * (k : ℚ) ^ m) * (X ^ m * ((1 + X) ^ (2 * (n - m) + 2 * m) * W ^ (2 * m))) := by
  have hinv : ((1 - X : PowerSeries ℚ) ^ 2)⁻¹ = W ^ 2 := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← mul_pow, mul_comm, hW, one_pow]
  have hF : Fk k = (C (k : ℚ) * X + (1 - X) ^ 2) * ((1 + X) ^ 2 * W ^ 2) := by
    unfold Fk
    rw [hinv]
    have : (C ((k : ℚ) - 2) : PowerSeries ℚ) = C (k : ℚ) - 2 := by
      rw [map_sub, map_ofNat]
    rw [this]; ring
  rw [hF, mul_pow, add_pow, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have hW2 : (1 - X : PowerSeries ℚ) ^ (2 * (n - m)) * W ^ (2 * (n - m)) = 1 := by
    rw [← mul_pow, hW, one_pow]
  rw [show 2 * (n - m) + 2 * m = 2 * n by omega]
  rw [show ((1 + X : PowerSeries ℚ) ^ 2 * W ^ 2) ^ n = (1 + X) ^ (2 * n) * W ^ (2 * n) by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]]
  rw [show W ^ (2 * n) = W ^ (2 * (n - m)) * W ^ (2 * m) by rw [← pow_add]; congr 1; omega]
  rw [map_mul, map_pow, map_natCast C (n.choose m), mul_pow (C (k : ℚ)) X m, ← pow_mul,
    mul_comm 2 (n - m)]
  linear_combination ((n.choose m : PowerSeries ℚ) * C (k : ℚ) ^ m * X ^ m * (1 + X) ^ (2 * n) *
    W ^ (2 * m)) * hW2

theorem ident (n m : ℕ) (h : m ≤ n) :
    (n.choose m : ℚ) * t (n - m) m = (2 * (n - m)).choose (n - m) * (2 * n).choose (2 * (n - m)) := by
  unfold t
  rw [show n - m + m = n by omega]
  rw [Nat.cast_choose ℚ h, Nat.cast_choose ℚ (show n ≤ 2 * n by omega),
    Nat.cast_choose ℚ (show m ≤ 2 * m by omega), Nat.cast_choose ℚ (show n - m ≤ 2 * (n - m) by omega),
    Nat.cast_choose ℚ (show 2 * (n - m) ≤ 2 * n by omega)]
  rw [show 2 * n - n = n by omega, show 2 * m - m = m by omega,
    show 2 * (n - m) - (n - m) = n - m by omega, show 2 * n - 2 * (n - m) = 2 * m by omega]
  have := Nat.factorial_ne_zero
  field_simp

theorem solution_main : ∀ n k : ℕ, (Tk n k : ℚ) = coeff n (Fk k ^ n) := by
  intro n k
  rw [F_pow, map_sum]
  have hterm : ∀ m ∈ range (n + 1), coeff n (C ((n.choose m : ℚ) * (k : ℚ) ^ m) *
      (X ^ m * ((1 + X) ^ (2 * (n - m) + 2 * m) * W ^ (2 * m)))) =
      (k : ℚ) ^ m * ((2 * (n - m)).choose (n - m) * (2 * n).choose (2 * (n - m))) := by
    intro m hm
    rw [mem_range] at hm
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
    have : coeff (n - m) ((1 + X) ^ (2 * (n - m) + 2 * m) * W ^ (2 * m)) = c (n - m) m := rfl
    rw [this, c_eq_t, mul_assoc, ← ident n m (by omega)]
    ring
  rw [sum_congr rfl hterm]
  unfold Tk
  push_cast
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
  ring

/-! ### The case k = 2 and the double sum -/

lemma a_eq (n : ℕ) : a n = Tk n 2 := rfl

lemma F_eq : F = Fk 2 := by
  unfold F Fk
  have h : (C (((2 : ℕ) : ℚ) - 2) : PowerSeries ℚ) = 0 := by
    rw [show (((2 : ℕ) : ℚ) - 2) = 0 by norm_num, map_zero]
  rw [h, zero_mul, add_zero]

theorem part1 (n : ℕ) : (a n : ℚ) = coeff n (F ^ n) := by
  rw [a_eq, F_eq]
  exact solution_main n 2

lemma W_eq : W = PowerSeries.mk (fun _ => (1 : ℚ)) := by
  unfold W
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℚ

lemma coeff_W (n i : ℕ) (hn : 1 ≤ n) :
    coeff i (W ^ (2 * n)) = ((2 * n - 1 + i).choose i : ℚ) := by
  have h := PowerSeries.mk_one_pow_eq_mk_choose_add (S := ℚ) (2 * n - 1)
  rw [W_eq]
  have e : 2 * n = 2 * n - 1 + 1 := by omega
  have h' : (PowerSeries.mk (fun _ => (1 : ℚ))) ^ (2 * n) =
      PowerSeries.mk fun m => (((2 * n - 1 + m).choose (2 * n - 1) : ℕ) : ℚ) := by
    conv_lhs => rw [e]
    exact h
  rw [h', coeff_mk, Nat.choose_symm_add]

theorem F_pow2 (n : ℕ) : F ^ n = ∑ k ∈ range (n + 1),
    C (n.choose k : ℚ) * (X ^ (2 * k) * ((1 + X) ^ (2 * n) * W ^ (2 * n))) := by
  have hinv : ((1 - X : PowerSeries ℚ) ^ 2)⁻¹ = W ^ 2 := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← mul_pow, mul_comm, hW, one_pow]
  have hF : F = (X ^ 2 + 1) * ((1 + X) ^ 2 * W ^ 2) := by
    unfold F
    rw [hinv]
    ring
  rw [hF, mul_pow, add_pow, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, map_natCast C (n.choose k)]
  ring

theorem coeff_main (n : ℕ) (hn : 1 ≤ n) :
    coeff n (F ^ n) = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1 - 2 * k),
      ((n.choose k : ℚ) * ((2 * n).choose j : ℚ) *
        ((3 * n - 2 * k - j - 1).choose (n - 2 * k - j) : ℚ)) := by
  rw [F_pow2, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
      show (n - 2 * k).succ = n + 1 - 2 * k by omega]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    dsimp only
    rw [coeff_onePlusX_pow, coeff_W n _ hn,
      show 2 * n - 1 + (n - 2 * k - j) = 3 * n - 2 * k - j - 1 by omega]
    ring
  · rw [show n + 1 - 2 * k = 0 by omega, range_zero, sum_empty, mul_zero]

end OMA.P337390

open OMA.S_oeis_a337390 OMA.P337390 in
theorem OMA.solution : type_of% @OMA.S_oeis_a337390.main := by
  intro n
  refine ⟨part1 n, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have h := (part1 n).trans (coeff_main n hn)
    exact_mod_cast h
