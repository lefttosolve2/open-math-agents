import OMAStatements.S_oeis_a203775
import Mathlib



/-!
Proof of Yanev's formula, adapted from the proof for A203774. The last factor of v(2n+1) gives
v(2n+1) = v(2n) * n^2 * (prod_{m=1}^{n-1} (m^2 + n^2))^2 * 2 n^2, so
a(n) = n^2 * prod_{m=1}^{n-1} (m^2 + n^2). On the other side,
Gamma(z + n) = Gamma(z) prod (z + m) for z = in and z = -in, and the reflection formula with
sin(i pi n) = i sinh(pi n) gives Gamma(in) Gamma(-in) = pi / (n sinh(pi n)).
-/

namespace OMA.P_oeis_a203775
open OMA.S_oeis_a203775 Finset

theorem prod_half (c k : ℕ) :
    ∏ j ∈ Icc 1 (2 * k + 1), ((j / 2) ^ 2 + c) = c * (∏ m ∈ Ico 1 (k + 1), (m ^ 2 + c)) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by ring, prod_Icc_succ_top (by omega),
      prod_Icc_succ_top (by omega), ih, prod_Ico_succ_top (by omega : 1 ≤ k + 1),
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega]
    ring

theorem v_succ (n : ℕ) :
    v (2 * n + 1) = v (2 * n) * ∏ j ∈ Icc 1 (2 * n), ((j / 2) ^ 2 + n ^ 2) := by
  unfold v
  rw [prod_Icc_succ_top (by omega)]
  congr 1
  rw [show (2 * n + 1) / 2 = n by omega]
  rfl

theorem v_pos (m : ℕ) : 0 < v m := by
  unfold v
  apply prod_pos
  intro k hk
  apply prod_pos
  intro j hj
  have := (mem_Ico.mp hj)
  have : 1 ≤ k / 2 := by omega
  positivity

/-- `n * ∏_{m=1}^{n-1} (m^2 + n^2)`. -/
def P (n : ℕ) : ℕ := n * ∏ m ∈ Ico 1 n, (m ^ 2 + n ^ 2)

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = ((n * P n : ℕ) : ℝ) := by
  unfold a
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := v_succ (k + 1)
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, prod_Icc_succ_top (by omega), prod_half,
    show (2 * k + 1 + 1) / 2 = k + 1 by omega] at h
  rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, h, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  have hp : (0 : ℝ) < v (2 * k + 1 + 1) := by exact_mod_cast v_pos _
  unfold P
  set Q := ∏ m ∈ Ico 1 (k + 1), (m ^ 2 + (k + 1) ^ 2)
  have e : ((v (2 * k + 1 + 1) * ((k + 1) ^ 2 * Q ^ 2 * ((k + 1) ^ 2 + (k + 1) ^ 2)) : ℕ) : ℝ) /
      (2 * (v (2 * k + 1 + 1) : ℝ)) = ((((k + 1) * ((k + 1) * Q)) : ℕ) : ℝ) ^ 2 := by
    field_simp; push_cast; ring
  rw [e]
  exact Real.sqrt_sq (by positivity)

theorem Gamma_add_nat (z : ℂ) (hz : ∀ m : ℕ, z + m ≠ 0) (k : ℕ) :
    Complex.Gamma (z + k) = Complex.Gamma z * ∏ m ∈ range k, (z + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hz k), ih, prod_range_succ]
    ring

theorem rhs_eq (n : ℕ) (hn : 1 ≤ n) :
    Complex.Gamma ((1 - Complex.I) * (n : ℂ)) * Complex.Gamma ((1 + Complex.I) * (n : ℂ)) *
      Complex.sinh ((n : ℂ) * (Real.pi : ℂ)) / (Real.pi : ℂ) = (P n : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hI : ∀ (s : ℂ) (m : ℕ), s = 1 ∨ s = -1 → s * Complex.I * n + m ≠ 0 := by
    intro s m hs h
    have := congrArg Complex.im h
    rcases hs with rfl | rfl <;> simp at this <;> exact hn0 (by exact_mod_cast this)
  have e1 : (1 - Complex.I) * (n : ℂ) = (-1) * Complex.I * n + n := by ring
  have e2 : (1 + Complex.I) * (n : ℂ) = 1 * Complex.I * n + n := by ring
  rw [e1, e2, Gamma_add_nat _ (hI (-1) · (Or.inr rfl)), Gamma_add_nat _ (hI 1 · (Or.inl rfl))]
  -- reflection
  have hneg : (-1) * Complex.I * n ≠ 0 := by simpa using hI (-1) 0 (Or.inr rfl)
  have hg1 := Complex.Gamma_add_one _ hneg
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (1 * Complex.I * n)
  have hsin : Complex.sin (↑Real.pi * (1 * Complex.I * n)) =
      Complex.sinh (n * Real.pi) * Complex.I := by
    rw [show (↑Real.pi * (1 * Complex.I * n) : ℂ) = (n * Real.pi) * Complex.I by ring,
      Complex.sin_mul_I]
  have hsh : Complex.sinh ((n : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
    rw [show ((n : ℂ) * (Real.pi : ℂ)) = ((n * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sinh]
    have : 0 < Real.sinh (n * Real.pi) :=
      Real.sinh_pos_iff.mpr (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                positivity)
    exact_mod_cast this.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show (1 : ℂ) - 1 * Complex.I * n = (-1) * Complex.I * n + 1 by ring, hg1, hsin] at hrefl
  -- product of the two finite products
  have hprod : (∏ m ∈ range n, ((-1) * Complex.I * n + m)) * ∏ m ∈ range n, (1 * Complex.I * n + m)
      = ∏ m ∈ range n, ((m : ℂ) ^ 2 + (n : ℂ) ^ 2) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun m _ => ?_
    have : ((-1) * Complex.I * n + m) * (1 * Complex.I * n + m) =
        (m : ℂ) ^ 2 - Complex.I ^ 2 * (n : ℂ) ^ 2 := by ring
    rw [this, Complex.I_sq]; ring
  have hsplit : ∏ m ∈ range n, ((m : ℂ) ^ 2 + (n : ℂ) ^ 2) =
      (n : ℂ) ^ 2 * ∏ m ∈ Ico 1 n, ((m : ℂ) ^ 2 + (n : ℂ) ^ 2) := by
    rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot (by omega)]
    norm_num
  unfold P
  push_cast
  have key : Complex.Gamma ((-1) * Complex.I * n) * Complex.Gamma (1 * Complex.I * n) =
      Real.pi / (Complex.sinh (n * Real.pi) * n) := by
    field_simp
    field_simp at hrefl
    linear_combination hrefl + ((n : ℂ) * Complex.Gamma (-(Complex.I * n)) *
      Complex.Gamma (Complex.I * n) * Complex.sinh (n * Real.pi)) * Complex.I_sq
  calc Complex.Gamma ((-1) * Complex.I * n) * (∏ m ∈ range n, ((-1) * Complex.I * n + m)) *
        (Complex.Gamma (1 * Complex.I * n) * ∏ m ∈ range n, (1 * Complex.I * n + m)) *
        Complex.sinh (n * Real.pi) / Real.pi
      = (Complex.Gamma ((-1) * Complex.I * n) * Complex.Gamma (1 * Complex.I * n)) *
        ((∏ m ∈ range n, ((-1) * Complex.I * n + m)) * ∏ m ∈ range n, (1 * Complex.I * n + m)) *
        Complex.sinh (n * Real.pi) / Real.pi := by ring
    _ = _ := by
      rw [key, hprod, hsplit]
      have hsh' : Complex.sinh ((Real.pi : ℂ) * n) ≠ 0 := by rwa [mul_comm]
      field_simp

end OMA.P_oeis_a203775

theorem OMA.solution : type_of% @OMA.S_oeis_a203775.main := by
  intro n hn
  rw [OMA.P_oeis_a203775.a_eq n hn]
  have h := OMA.P_oeis_a203775.rhs_eq n hn
  push_cast
  rw [← h]
  ring
