import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1.H2.R1 of step Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1.H2
-- Credit: @ytako6706-max

/-!
Proved here: the case `y = 2` for every exponent (Ramanujan-Nagell) and the exponents
`5, 7, 9, 11` for every `y ≥ 3` (squeezing `(2 x + 1) ^ 2` between consecutive candidates).
Open: `y ≥ 3` with exponent at least `13`, split by whether `y` divides `x` or `x + 1`
(which covers every prime power `y`) or divides neither.
-/

-- The Ramanujan-Nagell block below is copied from the accepted proof of oeis-a202274.R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a202274.R1.H1.lean (via LTS Wiki)
namespace OMAGoormaghtighRN

open Finset

theorem A_zero : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ 0).re = 1 := by decide

theorem B_zero : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ 0).im = 0 := by decide

theorem A_succ (j : ℕ) : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (j + 1)).re = -2 * ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im := by
  rw [pow_succ, QuadraticAlgebra.re_mul]; simp

theorem B_succ (j : ℕ) : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (j + 1)).im = ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).re + ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im := by
  rw [pow_succ, QuadraticAlgebra.im_mul]; simp

theorem B_two_step (j : ℕ) : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (j + 2)).im = -2 * ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im + ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (j + 1)).im := by
  rw [show j + 2 = (j + 1) + 1 by ring, B_succ, A_succ]

theorem descent (j : ℕ) : ∀ x y : ℤ, x ^ 2 + x * y + 2 * y ^ 2 = 2 ^ j → (x % 2 = 1 ∨ y % 2 = 1) →
    (x = ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).re ∧ y = ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im) ∨ (x = -((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).re ∧ y = -((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im) ∨ (x = ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).re + ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im ∧ y = -((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im) ∨
      (x = -(((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).re + ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im) ∧ y = ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ j).im) := by
  induction j with
  | zero =>
    intro x y h _
    have hy1 : y < 1 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy2 : -1 < y := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hy : y = 0 := by omega
    subst hy
    have hx : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · left
      rw [A_zero, B_zero]
      constructor <;> omega
    · right; left
      rw [A_zero, B_zero]
      constructor <;> omega
  | succ j ih =>
    intro x y h hodd
    have h' : x ^ 2 + x * y + 2 * y ^ 2 = 2 * 2 ^ j := by rw [h]; ring
    have hev : Even (x * (x + y)) := ⟨2 ^ j - y ^ 2, by linear_combination h'⟩
    rcases Int.even_mul.mp hev with ⟨c, hc⟩ | ⟨d, hd⟩
    · -- `x = 2c`, so `x + yω = ω (u + vω)` with `u = y + c`, `v = -c`
      have hN : (y + c) ^ 2 + (y + c) * (-c) + 2 * (-c) ^ 2 = 2 ^ j := by
        have h2 : 2 * ((y + c) ^ 2 + (y + c) * (-c) + 2 * (-c) ^ 2) = 2 * 2 ^ j := by
          rw [← h', hc]; ring
        linarith
      have hodd' : (y + c) % 2 = 1 ∨ (-c) % 2 = 1 := by omega
      rcases ih (y + c) (-c) hN hodd' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · left
        rw [A_succ, B_succ]
        constructor <;> omega
      · right; left
        rw [A_succ, B_succ]
        constructor <;> omega
      · cases j with
        | zero =>
          left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · cases j with
        | zero =>
          right; left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
    · -- `x + y = 2d`, so `x + yω = conj(ω) (u + vω)` with `u = -y`, `v = d`
      have hN : (-y) ^ 2 + (-y) * d + 2 * d ^ 2 = 2 ^ j := by
        have h2 : 2 * ((-y) ^ 2 + (-y) * d + 2 * d ^ 2) = 2 * 2 ^ j := by
          rw [← h']
          have hx : x = d + d - y := by linarith
          rw [hx]; ring
        linarith
      have hodd' : (-y) % 2 = 1 ∨ d % 2 = 1 := by omega
      rcases ih (-y) d hN hodd' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · cases j with
        | zero =>
          right; right; left
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · cases j with
        | zero =>
          right; right; right
          simp only [A_succ, B_succ, A_zero, B_zero] at hu hv ⊢
          constructor <;> omega
        | succ j =>
          exfalso
          rw [A_succ] at hu
          omega
      · right; right; left
        rw [A_succ, B_succ]
        constructor <;> omega
      · right; right; right
        rw [A_succ, B_succ]
        constructor <;> omega

theorem B_mod (i : ℕ) : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * i + 2)).im % 4 = 1 ∧ ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * i + 2 + 1)).im % 4 = 3 := by
  induction i with
  | zero => exact ⟨by decide, by decide⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * (i + 1) + 2)).im = -2 * ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * i + 2)).im + ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * i + 2 + 1)).im := by
      rw [show 2 * (i + 1) + 2 = 2 * i + 2 + 2 by ring]
      exact B_two_step _
    have e2 : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * (i + 1) + 2 + 1)).im = -2 * ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * i + 2 + 1)).im + ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * (i + 1) + 2)).im := by
      rw [show 2 * (i + 1) + 2 + 1 = 2 * i + 2 + 1 + 2 by ring, B_two_step,
        show 2 * i + 2 + 1 + 1 = 2 * (i + 1) + 2 by ring]
    rw [e2, e1]
    constructor <;> omega

theorem fS_succ (j : ℕ) : (if (j + 1) % 2 = 1 then (-7 : ℤ) ^ ((j + 1) / 2) else 0) = (if j % 2 = 0 then (-7 : ℤ) ^ (j / 2) else 0) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_pos (by omega), if_pos (by omega), show (2 * i + 1) / 2 = i by omega,
      show 2 * i / 2 = i by omega]
  · rw [if_neg (by omega), if_neg (by omega)]

theorem fT_succ (j : ℕ) : (if (j + 1) % 2 = 0 then (-7 : ℤ) ^ ((j + 1) / 2) else 0) = -7 * (if j % 2 = 1 then (-7 : ℤ) ^ (j / 2) else 0) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_pos (by omega), if_pos (by omega), show (2 * i + 1 + 1) / 2 = i + 1 by omega,
      show (2 * i + 1) / 2 = i by omega, pow_succ]
    ring

theorem pascal (f : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ range (k + 1 + 1), ((k + 1).choose j : ℤ) * f j =
      ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f j +
        ∑ j ∈ range (k + 1), (k.choose j : ℤ) * f (j + 1) := by
  rw [sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  have hlast : ((k.choose (k + 1) : ℕ) : ℤ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have e := sum_range_succ' (fun j => (k.choose j : ℤ) * f j) (k + 1)
  have e2 := sum_range_succ (fun j => (k.choose j : ℤ) * f j) (k + 1)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at e
  simp only [hlast, zero_mul, add_zero] at e2
  linarith

theorem S_succ (k : ℕ) : (∑ q7 ∈ range ((k + 1) + 1), (Nat.choose (k + 1) q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) = (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) + (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 0 then (-7 : ℤ) ^ (q7 / 2) else 0)) := by
  rw [pascal]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [fS_succ])

theorem T_succ (k : ℕ) : (∑ q7 ∈ range ((k + 1) + 1), (Nat.choose (k + 1) q7 : ℤ) * (if q7 % 2 = 0 then (-7 : ℤ) ^ (q7 / 2) else 0)) = (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 0 then (-7 : ℤ) ^ (q7 / 2) else 0)) - 7 * (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) := by
  rw [pascal, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [fT_succ]; ring)

theorem ST (k : ℕ) : (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 0 then (-7 : ℤ) ^ (q7 / 2) else 0)) - (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) = 2 ^ k * ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ k).re ∧ 2 * (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) = 2 ^ k * ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ k).im := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [S_succ, T_succ, A_succ, B_succ, pow_succ]
    constructor
    · linear_combination (-4 : ℤ) * h2
    · linear_combination 2 * h1 + 2 * h2

theorem choose_diff (k k0 j : ℕ) :
    ((k : ℤ) - (k0 : ℤ)) ∣ (j.factorial : ℤ) * ((k.choose j : ℤ) - (k0.choose j : ℤ)) := by
  have h := Polynomial.sub_dvd_eval_sub (k : ℤ) (k0 : ℤ) (descPochhammer ℤ j)
  rw [descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  rwa [mul_sub]

theorem seven_gain (v i : ℕ) (E : ℤ) (hi : 1 ≤ i)
    (h : (7 : ℤ) ^ v ∣ ((2 * i + 1).factorial : ℤ) * E) : (7 : ℤ) ^ (v + 1) ∣ (-7) ^ i * E := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  by_cases hE : E = 0
  · simp [hE]
  have hF : ((2 * i + 1).factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h' := (padicValInt_dvd_iff (p := 7) v (((2 * i + 1).factorial : ℤ) * E)).mp
    (by exact_mod_cast h)
  rcases h' with h0 | hle
  · exact absurd h0 (mul_ne_zero hF hE)
  rw [padicValInt.mul hF hE, padicValInt.of_nat] at hle
  have hfac : 6 * padicValNat 7 (2 * i + 1).factorial ≤ 2 * i + 1 := by
    have := sub_one_mul_padicValNat_factorial (p := 7) (2 * i + 1)
    omega
  have hne : ((-7 : ℤ) ^ i) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h7i : padicValInt 7 ((-7 : ℤ) ^ i) = i := by
    rw [padicValInt, Int.natAbs_pow]
    simp
  have goal := (padicValInt_dvd_iff (p := 7) (v + 1) ((-7 : ℤ) ^ i * E)).mpr
    (Or.inr (by rw [padicValInt.mul hne hE, h7i]; omega))
  exact_mod_cast goal

theorem eight_pow (v : ℕ) : (7 : ℤ) ^ (v + 1) ∣ 8 ^ (7 ^ v) - 1 := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    obtain ⟨q, hq⟩ := ih
    have hy0 : (8 : ℤ) ^ (7 ^ v) = 1 + 7 ^ (v + 1) * q := by linarith
    have hy : (8 : ℤ) ^ (7 ^ (v + 1)) = ((8 : ℤ) ^ (7 ^ v)) ^ 7 := by
      rw [← pow_mul, ← pow_succ]
    rw [hy, hy0]
    exact ⟨q * (1 + 3 * (7 ^ (v + 1) * q) + 5 * (7 ^ (v + 1) * q) ^ 2 + 5 * (7 ^ (v + 1) * q) ^ 3 +
      3 * (7 ^ (v + 1) * q) ^ 4 + (7 ^ (v + 1) * q) ^ 5 + 7 ^ (6 * v + 5) * q ^ 6), by ring⟩

theorem no_two (k0 k : ℕ) (hlt : k0 < k) (h3 : 3 ∣ k - k0) (hb0 : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ k0).im = -1) (hb : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ k).im = -1) :
    False := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  obtain ⟨s, hs⟩ := h3
  have hD0 : k - k0 ≠ 0 := by omega
  have hnd : ¬ 7 ^ (padicValNat 7 (k - k0) + 1) ∣ k - k0 := pow_succ_padicValNat_not_dvd hD0
  have hdD : 7 ^ padicValNat 7 (k - k0) ∣ k - k0 := pow_padicValNat_dvd
  set v := padicValNat 7 (k - k0) with hv
  have hds : 7 ^ v ∣ s := by
    have h3s : 7 ^ v ∣ 3 * s := hs ▸ hdD
    exact (Nat.Coprime.pow_left v (by norm_num : Nat.Coprime 7 3)).dvd_of_dvd_mul_left h3s
  have hDZ : ((k : ℤ) - (k0 : ℤ)) = ((k - k0 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le]
  -- `7^(v+1)` divides `(∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) - (∑ q7 ∈ range (k0 + 1), (Nat.choose k0 q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0))`
  have hA : (7 : ℤ) ^ (v + 1) ∣ (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) - (∑ q7 ∈ range (k0 + 1), (Nat.choose k0 q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) := by
    have e1 : 2 * ((∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) - (∑ q7 ∈ range (k0 + 1), (Nat.choose k0 q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0))) = -(2 ^ k0 * (8 ^ s - 1)) := by
      have h1 := (ST k).2
      have h2 := (ST k0).2
      rw [hb] at h1
      rw [hb0] at h2
      have hk : k = k0 + 3 * s := by omega
      have hpow : (2 : ℤ) ^ k = 2 ^ k0 * 8 ^ s := by
        rw [hk, pow_add, pow_mul]
        norm_num
      linear_combination h1 - h2 - hpow
    have h8 : (7 : ℤ) ^ (v + 1) ∣ 8 ^ s - 1 := by
      obtain ⟨t, ht⟩ := hds
      rw [ht, pow_mul]
      have := sub_dvd_pow_sub_pow ((8 : ℤ) ^ 7 ^ v) 1 t
      rw [one_pow] at this
      exact dvd_trans (eight_pow v) this
    have h2X : (7 : ℤ) ^ (v + 1) ∣ 2 * ((∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) - (∑ q7 ∈ range (k0 + 1), (Nat.choose k0 q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0))) := by
      rw [e1]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right h8 _)
    have hcop : IsCoprime ((7 : ℤ) ^ (v + 1)) 2 :=
      IsCoprime.pow_left ⟨1, -3, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left h2X
  -- `(∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) - (∑ q7 ∈ range (k0 + 1), (Nat.choose k0 q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) ≡ k - k0` modulo `7^(v+1)`
  have hB : (7 : ℤ) ^ (v + 1) ∣ ((∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) - (∑ q7 ∈ range (k0 + 1), (Nat.choose k0 q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0))) - ((k - k0 : ℕ) : ℤ) := by
    have hext : (∑ q7 ∈ range (k0 + 1), (Nat.choose k0 q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) = ∑ j ∈ range (k + 1), (k0.choose j : ℤ) * (if j % 2 = 1 then (-7 : ℤ) ^ (j / 2) else 0) := by
      apply sum_subset
      · intro j hj
        simp only [mem_range] at hj ⊢
        omega
      · intro j hj hj'
        simp only [mem_range] at hj hj'
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have hsum : (∑ q7 ∈ range (k + 1), (Nat.choose k q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) - (∑ q7 ∈ range (k0 + 1), (Nat.choose k0 q7 : ℤ) * (if q7 % 2 = 1 then (-7 : ℤ) ^ (q7 / 2) else 0)) =
        ∑ j ∈ range (k + 1), ((k.choose j : ℤ) - (k0.choose j : ℤ)) * (if j % 2 = 1 then (-7 : ℤ) ^ (j / 2) else 0) := by
      rw [hext]
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    have h1mem : 1 ∈ range (k + 1) := by
      simp only [mem_range]
      omega
    rw [hsum, ← add_sum_erase _ _ h1mem]
    have hf1 : (if 1 % 2 = 1 then (-7 : ℤ) ^ (1 / 2) else 0) = 1 := by decide
    rw [hf1, Nat.choose_one_right, Nat.choose_one_right, mul_one, hDZ, add_sub_cancel_left]
    apply dvd_sum
    intro j hj
    rw [mem_erase] at hj
    split_ifs with hodd
    · have hj2 : j = 2 * (j / 2) + 1 := by omega
      have hi : 1 ≤ j / 2 := by omega
      have hdiv : (7 : ℤ) ^ v ∣ ((2 * (j / 2) + 1).factorial : ℤ) *
          ((k.choose j : ℤ) - (k0.choose j : ℤ)) := by
        rw [← hj2]
        have h7 : ((7 ^ v : ℕ) : ℤ) ∣ ((k - k0 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdD
        push_cast at h7
        have hc := choose_diff k k0 j
        rw [hDZ] at hc
        exact dvd_trans h7 hc
      rw [mul_comm]
      exact seven_gain v (j / 2) _ hi hdiv
    · simp
  have hD : (7 : ℤ) ^ (v + 1) ∣ ((k - k0 : ℕ) : ℤ) := by
    have := dvd_sub hA hB
    simpa using this
  exact hnd (by exact_mod_cast hD)

theorem B_neg_one (k : ℕ) (h : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ k).im = -1) : k = 3 ∨ k = 5 ∨ k = 13 := by
  have hB3 : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ 3).im = -1 := by decide
  have hB5 : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ 5).im = -1 := by decide
  have hB13 : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ 13).im = -1 := by decide
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
  · rcases lt_trichotomy k 3 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inl heq
    · exact (no_two 3 k hgt (by omega) hB3 h).elim
  · rcases lt_trichotomy k 13 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inr (Or.inr heq)
    · exact (no_two 13 k hgt (by omega) hB13 h).elim
  · rcases lt_trichotomy k 5 with hlt | heq | hgt
    · interval_cases k <;> first | omega | (revert h; decide)
    · exact Or.inr (Or.inl heq)
    · exact (no_two 5 k hgt (by omega) hB5 h).elim

theorem ramanujan_nagell (x n : ℕ) (h : x ^ 2 + 7 = 2 ^ n) :
    x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 11 ∨ x = 181 := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hM : x ^ 2 + 7 = (2 ^ q) ^ 2 := by rw [h, ← pow_mul]; ring_nf
    have hpos : 0 < 2 ^ q := by positivity
    generalize 2 ^ q = M at hM hpos
    have hxM : x < M := by nlinarith
    have hx3 : x ≤ 3 := by nlinarith
    have hM4 : M ≤ 4 := by nlinarith
    interval_cases x <;> interval_cases M <;> simp_all
  · rcases Nat.even_or_odd' x with ⟨c, rfl | rfl⟩
    · exfalso
      have e : (2 * c) ^ 2 + 7 = 2 * (2 * c ^ 2 + 3) + 1 := by ring
      have e2 : (2 : ℕ) ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by ring
      rw [e, e2] at h
      omega
    · rcases q with _ | r
      · exfalso
        norm_num at h
        omega
      · have hk : (c : ℤ) ^ 2 + c * 1 + 2 * 1 ^ 2 = 2 ^ (2 * r + 1) := by
          have hz : ((2 * c + 1 : ℕ) : ℤ) ^ 2 + 7 = ((2 : ℕ) : ℤ) ^ (2 * (r + 1) + 1) := by
            exact_mod_cast h
          push_cast at hz
          have e : (2 : ℤ) ^ (2 * (r + 1) + 1) = 4 * 2 ^ (2 * r + 1) := by ring
          rw [e] at hz
          have h4 : 4 * ((c : ℤ) ^ 2 + c * 1 + 2 * 1 ^ 2) = 4 * 2 ^ (2 * r + 1) := by
            linear_combination hz
          linarith
        have hd := descent (2 * r + 1) (c : ℤ) 1 hk (Or.inr (by norm_num))
        have hB : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * r + 1)).im = 1 ∨ ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * r + 1)).im = -1 := by
          rcases hd with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
        rcases r with _ | r
        · -- `n = 3`
          left
          have : c = 0 := by norm_num at h; nlinarith
          omega
        · have hm := (B_mod r).2
          rw [show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by ring] at hB
          have hBm : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ^ (2 * r + 2 + 1)).im = -1 := by omega
          rcases B_neg_one _ hBm with h3 | h5 | h13
          · have hr : r = 0 := by omega
            subst hr
            norm_num at h
            right; right; left
            have h1 : 2 * c + 1 ≤ 5 := by nlinarith
            have h2 : 5 ≤ 2 * c + 1 := by nlinarith
            omega
          · have hr : r = 1 := by omega
            subst hr
            norm_num at h
            right; right; right; left
            have h1 : 2 * c + 1 ≤ 11 := by nlinarith
            have h2 : 11 ≤ 2 * c + 1 := by nlinarith
            omega
          · have hr : r = 5 := by omega
            subst hr
            norm_num at h
            right; right; right; right
            have h1 : 2 * c + 1 ≤ 181 := by nlinarith
            have h2 : 181 ≤ 2 * c + 1 := by nlinarith
            omega

end OMAGoormaghtighRN

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ x y k : ℕ, 3 ≤ y → y < x → (y ∣ x ∨ y ∣ x + 1) →
    (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * k + 13) → False

def H2 : Prop :=
  ∀ x y k : ℕ, 3 ≤ y → y < x → ¬ y ∣ x → ¬ y ∣ x + 1 →
    (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * k + 13) → False

lemma sum_form (x y n : ℕ) (hy : 2 ≤ y) (h : (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ n) :
    x ^ 2 + x + 1 = ∑ i ∈ Finset.range n, y ^ i := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have g := geom_sum_mul_add z n
  rw [Nat.add_sub_cancel] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < z) (by omega)

lemma not_sq_of_sqrt (X N : ℕ) (h : X ^ 2 = N) (hn : Nat.sqrt N ^ 2 ≠ N) : False := by
  subst h
  rw [Nat.sqrt_eq' X] at hn
  exact hn rfl

lemma squeeze (X Q N s : ℕ) (hX : (s * X) ^ 2 = N) (heven : s % 2 = 0) (hQ : Q % 2 = 1)
    (hlo : (Q - 1) ^ 2 < N) (hhi : N < (Q + 1) ^ 2) : False := by
  rw [← hX] at hlo hhi
  have h1 : Q - 1 < s * X := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hlo
  have h2 : s * X < Q + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hhi
  have h3 : s * X = Q := by omega
  have h4 : (s * X) % 2 = 0 := by rw [Nat.mul_mod, heven]; simp
  omega

lemma no5 (x y : ℕ) (hy : 3 ≤ y) (h : x ^ 2 + x + 1 = ∑ i ∈ Finset.range 5, y ^ i) : False := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  have hX : (2 * x + 1) ^ 2 + 3 = 4 * (1 + y + y ^ 2 + y ^ 3 + y ^ 4) := by
    rw [← h]; ring
  have hs : 3 ≤ y := hy
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have e : (4 * (2 * x + 1)) ^ 2 + 48 = 64 * (1 + (3 + t) + (3 + t) ^ 2 + (3 + t) ^ 3 + (3 + t) ^ 4) := by
    have := congrArg (16 * ·) hX
    linear_combination this
  have hlo : (8 * (3 + t) ^ 2 + 4 * (3 + t) ^ 1 + 2) ^ 2 + 48 < 64 * (1 + (3 + t) + (3 + t) ^ 2 + (3 + t) ^ 3 + (3 + t) ^ 4) := by
    ring_nf
    nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4)]
  have hhi : 64 * (1 + (3 + t) + (3 + t) ^ 2 + (3 + t) ^ 3 + (3 + t) ^ 4) < (8 * (3 + t) ^ 2 + 4 * (3 + t) ^ 1 + 4) ^ 2 + 48 := by
    ring_nf
    nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4)]
  rw [← e] at hlo hhi
  have hQ : (8 * (3 + t) ^ 2 + 4 * (3 + t) ^ 1 + 3) % 2 = 1 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have h1 : (8 * (3 + t) ^ 2 + 4 * (3 + t) ^ 1 + 3) - 1 = 8 * (3 + t) ^ 2 + 4 * (3 + t) ^ 1 + 2 := by omega
  have h2 : (8 * (3 + t) ^ 2 + 4 * (3 + t) ^ 1 + 3) + 1 = 8 * (3 + t) ^ 2 + 4 * (3 + t) ^ 1 + 4 := by omega
  refine squeeze (2 * x + 1) (8 * (3 + t) ^ 2 + 4 * (3 + t) ^ 1 + 3) _ 4 rfl (by norm_num) hQ ?_ ?_
  · rw [h1]; exact Nat.lt_of_add_lt_add_right hlo
  · rw [h2]; exact Nat.lt_of_add_lt_add_right hhi

lemma no7 (x y : ℕ) (hy : 3 ≤ y) (h : x ^ 2 + x + 1 = ∑ i ∈ Finset.range 7, y ^ i) : False := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  have hX : (2 * x + 1) ^ 2 + 3 = 4 * (1 + y + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6) := by
    rw [← h]; ring
  rcases lt_or_ge y 6 with hs | hs
  · interval_cases y <;> norm_num at hX <;>
      exact not_sq_of_sqrt (2 * x + 1) _ (Nat.add_right_cancel (m := 3) hX) (by norm_num)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have e : (8 * (2 * x + 1)) ^ 2 + 192 = 256 * (1 + (6 + t) + (6 + t) ^ 2 + (6 + t) ^ 3 + (6 + t) ^ 4 + (6 + t) ^ 5 + (6 + t) ^ 6) := by
    have := congrArg (64 * ·) hX
    linear_combination this
  have hlo : (16 * (6 + t) ^ 3 + 8 * (6 + t) ^ 2 + 6 * (6 + t) ^ 1 + 4) ^ 2 + 192 < 256 * (1 + (6 + t) + (6 + t) ^ 2 + (6 + t) ^ 3 + (6 + t) ^ 4 + (6 + t) ^ 5 + (6 + t) ^ 6) := by
    ring_nf
    nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5), Nat.zero_le (t ^ 6)]
  have hhi : 256 * (1 + (6 + t) + (6 + t) ^ 2 + (6 + t) ^ 3 + (6 + t) ^ 4 + (6 + t) ^ 5 + (6 + t) ^ 6) < (16 * (6 + t) ^ 3 + 8 * (6 + t) ^ 2 + 6 * (6 + t) ^ 1 + 6) ^ 2 + 192 := by
    ring_nf
    nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5), Nat.zero_le (t ^ 6)]
  rw [← e] at hlo hhi
  have hQ : (16 * (6 + t) ^ 3 + 8 * (6 + t) ^ 2 + 6 * (6 + t) ^ 1 + 5) % 2 = 1 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have h1 : (16 * (6 + t) ^ 3 + 8 * (6 + t) ^ 2 + 6 * (6 + t) ^ 1 + 5) - 1 = 16 * (6 + t) ^ 3 + 8 * (6 + t) ^ 2 + 6 * (6 + t) ^ 1 + 4 := by omega
  have h2 : (16 * (6 + t) ^ 3 + 8 * (6 + t) ^ 2 + 6 * (6 + t) ^ 1 + 5) + 1 = 16 * (6 + t) ^ 3 + 8 * (6 + t) ^ 2 + 6 * (6 + t) ^ 1 + 6 := by omega
  refine squeeze (2 * x + 1) (16 * (6 + t) ^ 3 + 8 * (6 + t) ^ 2 + 6 * (6 + t) ^ 1 + 5) _ 8 rfl (by norm_num) hQ ?_ ?_
  · rw [h1]; exact Nat.lt_of_add_lt_add_right hlo
  · rw [h2]; exact Nat.lt_of_add_lt_add_right hhi

lemma no9 (x y : ℕ) (hy : 3 ≤ y) (h : x ^ 2 + x + 1 = ∑ i ∈ Finset.range 9, y ^ i) : False := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  have hX : (2 * x + 1) ^ 2 + 3 = 4 * (1 + y + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 + y ^ 7 + y ^ 8) := by
    rw [← h]; ring
  rcases lt_or_ge y 33 with hs | hs
  · interval_cases y <;> norm_num at hX <;>
      exact not_sq_of_sqrt (2 * x + 1) _ (Nat.add_right_cancel (m := 3) hX) (by norm_num)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have e : (64 * (2 * x + 1)) ^ 2 + 12288 = 16384 * (1 + (33 + t) + (33 + t) ^ 2 + (33 + t) ^ 3 + (33 + t) ^ 4 + (33 + t) ^ 5 + (33 + t) ^ 6 + (33 + t) ^ 7 + (33 + t) ^ 8) := by
    have := congrArg (4096 * ·) hX
    linear_combination this
  have hlo : (128 * (33 + t) ^ 4 + 64 * (33 + t) ^ 3 + 48 * (33 + t) ^ 2 + 40 * (33 + t) ^ 1 + 34) ^ 2 + 12288 < 16384 * (1 + (33 + t) + (33 + t) ^ 2 + (33 + t) ^ 3 + (33 + t) ^ 4 + (33 + t) ^ 5 + (33 + t) ^ 6 + (33 + t) ^ 7 + (33 + t) ^ 8) := by
    ring_nf
    nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5), Nat.zero_le (t ^ 6), Nat.zero_le (t ^ 7), Nat.zero_le (t ^ 8)]
  have hhi : 16384 * (1 + (33 + t) + (33 + t) ^ 2 + (33 + t) ^ 3 + (33 + t) ^ 4 + (33 + t) ^ 5 + (33 + t) ^ 6 + (33 + t) ^ 7 + (33 + t) ^ 8) < (128 * (33 + t) ^ 4 + 64 * (33 + t) ^ 3 + 48 * (33 + t) ^ 2 + 40 * (33 + t) ^ 1 + 36) ^ 2 + 12288 := by
    ring_nf
    nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5), Nat.zero_le (t ^ 6), Nat.zero_le (t ^ 7), Nat.zero_le (t ^ 8)]
  rw [← e] at hlo hhi
  have hQ : (128 * (33 + t) ^ 4 + 64 * (33 + t) ^ 3 + 48 * (33 + t) ^ 2 + 40 * (33 + t) ^ 1 + 35) % 2 = 1 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have h1 : (128 * (33 + t) ^ 4 + 64 * (33 + t) ^ 3 + 48 * (33 + t) ^ 2 + 40 * (33 + t) ^ 1 + 35) - 1 = 128 * (33 + t) ^ 4 + 64 * (33 + t) ^ 3 + 48 * (33 + t) ^ 2 + 40 * (33 + t) ^ 1 + 34 := by omega
  have h2 : (128 * (33 + t) ^ 4 + 64 * (33 + t) ^ 3 + 48 * (33 + t) ^ 2 + 40 * (33 + t) ^ 1 + 35) + 1 = 128 * (33 + t) ^ 4 + 64 * (33 + t) ^ 3 + 48 * (33 + t) ^ 2 + 40 * (33 + t) ^ 1 + 36 := by omega
  refine squeeze (2 * x + 1) (128 * (33 + t) ^ 4 + 64 * (33 + t) ^ 3 + 48 * (33 + t) ^ 2 + 40 * (33 + t) ^ 1 + 35) _ 64 rfl (by norm_num) hQ ?_ ?_
  · rw [h1]; exact Nat.lt_of_add_lt_add_right hlo
  · rw [h2]; exact Nat.lt_of_add_lt_add_right hhi

lemma no11 (x y : ℕ) (hy : 3 ≤ y) (h : x ^ 2 + x + 1 = ∑ i ∈ Finset.range 11, y ^ i) : False := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  have hX : (2 * x + 1) ^ 2 + 3 = 4 * (1 + y + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5 + y ^ 6 + y ^ 7 + y ^ 8 + y ^ 9 + y ^ 10) := by
    rw [← h]; ring
  rcases lt_or_ge y 59 with hs | hs
  · interval_cases y <;> norm_num at hX <;>
      exact not_sq_of_sqrt (2 * x + 1) _ (Nat.add_right_cancel (m := 3) hX) (by norm_num)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have e : (128 * (2 * x + 1)) ^ 2 + 49152 = 65536 * (1 + (59 + t) + (59 + t) ^ 2 + (59 + t) ^ 3 + (59 + t) ^ 4 + (59 + t) ^ 5 + (59 + t) ^ 6 + (59 + t) ^ 7 + (59 + t) ^ 8 + (59 + t) ^ 9 + (59 + t) ^ 10) := by
    have := congrArg (16384 * ·) hX
    linear_combination this
  have hlo : (256 * (59 + t) ^ 5 + 128 * (59 + t) ^ 4 + 96 * (59 + t) ^ 3 + 80 * (59 + t) ^ 2 + 70 * (59 + t) ^ 1 + 62) ^ 2 + 49152 < 65536 * (1 + (59 + t) + (59 + t) ^ 2 + (59 + t) ^ 3 + (59 + t) ^ 4 + (59 + t) ^ 5 + (59 + t) ^ 6 + (59 + t) ^ 7 + (59 + t) ^ 8 + (59 + t) ^ 9 + (59 + t) ^ 10) := by
    ring_nf
    nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5), Nat.zero_le (t ^ 6), Nat.zero_le (t ^ 7), Nat.zero_le (t ^ 8), Nat.zero_le (t ^ 9), Nat.zero_le (t ^ 10)]
  have hhi : 65536 * (1 + (59 + t) + (59 + t) ^ 2 + (59 + t) ^ 3 + (59 + t) ^ 4 + (59 + t) ^ 5 + (59 + t) ^ 6 + (59 + t) ^ 7 + (59 + t) ^ 8 + (59 + t) ^ 9 + (59 + t) ^ 10) < (256 * (59 + t) ^ 5 + 128 * (59 + t) ^ 4 + 96 * (59 + t) ^ 3 + 80 * (59 + t) ^ 2 + 70 * (59 + t) ^ 1 + 64) ^ 2 + 49152 := by
    ring_nf
    nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 5), Nat.zero_le (t ^ 6), Nat.zero_le (t ^ 7), Nat.zero_le (t ^ 8), Nat.zero_le (t ^ 9), Nat.zero_le (t ^ 10)]
  rw [← e] at hlo hhi
  have hQ : (256 * (59 + t) ^ 5 + 128 * (59 + t) ^ 4 + 96 * (59 + t) ^ 3 + 80 * (59 + t) ^ 2 + 70 * (59 + t) ^ 1 + 63) % 2 = 1 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have h1 : (256 * (59 + t) ^ 5 + 128 * (59 + t) ^ 4 + 96 * (59 + t) ^ 3 + 80 * (59 + t) ^ 2 + 70 * (59 + t) ^ 1 + 63) - 1 = 256 * (59 + t) ^ 5 + 128 * (59 + t) ^ 4 + 96 * (59 + t) ^ 3 + 80 * (59 + t) ^ 2 + 70 * (59 + t) ^ 1 + 62 := by omega
  have h2 : (256 * (59 + t) ^ 5 + 128 * (59 + t) ^ 4 + 96 * (59 + t) ^ 3 + 80 * (59 + t) ^ 2 + 70 * (59 + t) ^ 1 + 63) + 1 = 256 * (59 + t) ^ 5 + 128 * (59 + t) ^ 4 + 96 * (59 + t) ^ 3 + 80 * (59 + t) ^ 2 + 70 * (59 + t) ^ 1 + 64 := by omega
  refine squeeze (2 * x + 1) (256 * (59 + t) ^ 5 + 128 * (59 + t) ^ 4 + 96 * (59 + t) ^ 3 + 80 * (59 + t) ^ 2 + 70 * (59 + t) ^ 1 + 63) _ 128 rfl (by norm_num) hQ ?_ ?_
  · rw [h1]; exact Nat.lt_of_add_lt_add_right hlo
  · rw [h2]; exact Nat.lt_of_add_lt_add_right hhi

lemma y_two (x k : ℕ) (hx : 2 < x) (h : (x ^ 2 + x + 1) * (2 - 1) + 1 = 2 ^ (2 * k + 5)) :
    x = 5 ∨ x = 90 := by
  have h2 : (2 * x + 1) ^ 2 + 7 = 2 ^ (2 * k + 7) := by
    have e : (2 : ℕ) ^ (2 * k + 7) = 4 * 2 ^ (2 * k + 5) := by ring
    rw [e, ← h]
    norm_num
    ring
  rcases OMAGoormaghtighRN.ramanujan_nagell _ _ h2 with h | h | h | h | h <;> omega

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 x y k hy hxy h
  rcases eq_or_lt_of_le hy with rfl | hy3
  · exact y_two x k hxy h
  exfalso
  have hy3 : 3 ≤ y := hy3
  have hs := sum_form x y _ hy h
  rcases lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact no5 x y hy3 hs
    · exact no7 x y hy3 hs
    · exact no9 x y hy3 hs
    · exact no11 x y hy3 hs
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have e : 2 * (j + 4) + 5 = 2 * j + 13 := by ring
  rw [e] at h
  by_cases ha : y ∣ x
  · exact h1 x y j hy3 hxy (Or.inl ha) h
  by_cases hb : y ∣ x + 1
  · exact h1 x y j hy3 hxy (Or.inr hb) h
  exact h2 x y j hy3 hxy ha hb h

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1_H2_R1
