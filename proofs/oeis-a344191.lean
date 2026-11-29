import OMAStatements.S_oeis_a344191
import Mathlib

/-!
# Proof of OEIS A344191

Counts linear intervals `[s, t]` in Pallo's comb poset on binary trees with `n` internal nodes.
Decomposing trees along their rightmost spine `rightSpine` and using additivity of node-plus-one
weights `weightSum`, we show that a non-singleton interval `[s, t]` can split only a single
subtree along the spine, giving exact recurrences for non-singleton intervals `N_nat n` and
left-root intervals `M_nat a`. Algebraic manipulation in `PowerSeries ℚ` yields
`(n + 2) * (catalan n + N_nat n) = catalan n * (n ^ 2 + 2)`.
-/

namespace OMA.A344191Proof

open OMA.S_oeis_a344191
open scoped BigOperators

/-! ### Part 1: Recurrences and Power Series Evaluation -/

private def M_nat : ℕ → ℕ
  | 0 => 0
  | a + 1 => (Finset.range (a + 1)).attach.sum fun i =>
      catalan i.1 * catalan (a - i.1) + M_nat i.1 * catalan (a - i.1) +
        catalan i.1 * M_nat (a - i.1)
termination_by a => a
decreasing_by
  all_goals have := Finset.mem_range.mp i.2; omega

private lemma M_nat_succ (a : ℕ) :
    M_nat (a + 1) = ∑ i ∈ Finset.range (a + 1),
      (catalan i * catalan (a - i) + M_nat i * catalan (a - i) + catalan i * M_nat (a - i)) := by
  rw [M_nat]
  exact Finset.sum_attach (Finset.range (a + 1)) fun i =>
    catalan i * catalan (a - i) + M_nat i * catalan (a - i) + catalan i * M_nat (a - i)

private def N_nat : ℕ → ℕ
  | 0 => 0
  | n + 1 => (Finset.range (n + 1)).attach.sum fun i =>
      catalan i.1 * N_nat (n - i.1) + M_nat i.1 * catalan (n - i.1)
termination_by n => n
decreasing_by
  have := Finset.mem_range.mp i.2; omega

private lemma N_nat_succ (n : ℕ) :
    N_nat (n + 1) = ∑ i ∈ Finset.range (n + 1),
      (catalan i * N_nat (n - i) + M_nat i * catalan (n - i)) := by
  rw [N_nat]
  exact Finset.sum_attach (Finset.range (n + 1)) fun i =>
    catalan i * N_nat (n - i) + M_nat i * catalan (n - i)

private lemma sum_antidiagonal_eq_range {α : Type*} [AddCommMonoid α]
    (n : ℕ) (f : ℕ → ℕ → α) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 ij.2 =
      ∑ i ∈ Finset.range (n + 1), f i (n - i) := by
  refine Finset.sum_bij (fun ij _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Finset.mem_range]
    omega
  · intro ij1 hij1 ij2 hij2 h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij1 hij2
    ext <;> omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨(i, n - i), ?_, rfl⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  · intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    congr 1
    omega

private lemma catalan_succ_range (n : ℕ) :
    catalan (n + 1) = ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i) := by
  rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n - i))]

private lemma coeff_X_mul_zero (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
  · rw [PowerSeries.coeff_X]; simp
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    exfalso; apply hne; ext <;> omega
  · intro hmem
    exfalso; apply hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rfl

private lemma coeff_X_mul_succ (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, n)]
  · rw [PowerSeries.coeff_X]; simp
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [PowerSeries.coeff_X]
    split_ifs with ha
    · exfalso; apply hne; ext <;> omega
    · simp
  · intro hmem
    exfalso; apply hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact add_comm 1 n

private lemma coeff_X_sq_mul (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff n f := by
  rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_succ]

private lemma deriv_sq (f : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (f ^ 2) = 2 * f * PowerSeries.derivative ℚ f := by
  rw [sq, Derivation.leibniz]
  ring

private lemma succ_mul_catalan (n : ℕ) : (n + 1) * catalan n = (2 * n).choose n := by
  have hd : n + 1 ∣ Nat.centralBinom n := Nat.succ_dvd_centralBinom n
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose] at *
  exact Nat.mul_div_cancel' hd

private lemma C_nat (m : ℕ) :
    PowerSeries.C (m : ℚ) = (m : PowerSeries ℚ) :=
  map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ) m

private lemma N_nat_formula (n : ℕ) :
    (n + 2) * (catalan n + N_nat n) = catalan n * (n ^ 2 + 2) := by
  let C : PowerSeries ℚ := PowerSeries.mk fun k => (catalan k : ℚ)
  let Mps : PowerSeries ℚ := PowerSeries.mk fun k => (M_nat k : ℚ)
  let Nps : PowerSeries ℚ := PowerSeries.mk fun k => (N_nat k : ℚ)
  have hC : C = 1 + PowerSeries.X * C ^ 2 := by
    ext k
    cases k with
    | zero => simp [C, PowerSeries.coeff_mk, PowerSeries.coeff_one, coeff_X_mul_zero]
    | succ k =>
      rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, coeff_X_mul_succ]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        sq, PowerSeries.coeff_mul]
      rw [sum_antidiagonal_eq_range k (fun a b => PowerSeries.coeff a C * PowerSeries.coeff b C)]
      simp only [C, PowerSeries.coeff_mk]
      push_cast [catalan_succ_range k]
      rfl
  let D : PowerSeries ℚ := 1 - 2 * PowerSeries.X * C
  have hD2 : D ^ 2 = 1 - 4 * PowerSeries.X := by
    have h1 : PowerSeries.X * C ^ 2 = C - 1 := by linear_combination -hC
    calc D ^ 2 = 1 - 4 * PowerSeries.X * (C - PowerSeries.X * C ^ 2) := by dsimp [D]; ring
      _ = 1 - 4 * PowerSeries.X := by rw [h1]; ring
  have hunitD : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff D = 1 := by
      have h0 := congr_arg (PowerSeries.coeff 0) (by rfl : D = 1 - 2 * PowerSeries.X * C)
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [D, map_sub, map_mul, PowerSeries.coeff_one, ↓reduceIte, mul_assoc,
        coeff_X_mul_zero, mul_zero, sub_zero]
      norm_num
    rw [hc]
    exact isUnit_one
  let B : PowerSeries ℚ := (hunitD.unit⁻¹ : (PowerSeries ℚ)ˣ)
  have hDB : D * B = 1 := hunitD.unit.mul_inv
  have hBD : B * D = 1 := hunitD.unit.inv_mul
  have hBderiv : (1 - 4 * PowerSeries.X) * PowerSeries.derivative ℚ B = 2 * B := by
    have hd1 : PowerSeries.derivative ℚ (D ^ 2) = PowerSeries.derivative ℚ (1 - 4 * PowerSeries.X) :=
      congr_arg (PowerSeries.derivative ℚ) hD2
    have hrhs : PowerSeries.derivative ℚ (1 - 4 * PowerSeries.X) = -4 := by
      have hc4 : PowerSeries.C (4 : ℚ) = 4 := by
        rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, C_nat]; norm_num
      rw [map_sub, Derivation.map_one_eq_zero,
        show (4 : PowerSeries ℚ) * PowerSeries.X = PowerSeries.C (4 : ℚ) * PowerSeries.X by rw [hc4],
        Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
        PowerSeries.derivative_X, smul_eq_mul, mul_one, zero_sub, hc4]
    rw [deriv_sq, hrhs] at hd1
    have hd2 : PowerSeries.derivative ℚ (D * B) = PowerSeries.derivative ℚ 1 :=
      congr_arg (PowerSeries.derivative ℚ) hDB
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hd2
    have hD_deriv : D * PowerSeries.derivative ℚ D = -2 := by
      have hmul := congr_arg (PowerSeries.C (1 / 2 : ℚ) * ·) hd1
      have hc2 : PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
        have h2 : PowerSeries.C (2 : ℚ) = 2 := by simpa using C_nat 2
        rw [← h2, ← map_mul]; norm_num
      have hc4 : PowerSeries.C (1 / 2 : ℚ) * (-4 : PowerSeries ℚ) = -2 := by
        have h4 : PowerSeries.C (-4 : ℚ) = -4 := by
          rw [show (-4 : ℚ) = -(4 : ℚ) by norm_num, map_neg]
          simpa using congr_arg Neg.neg (C_nat 4)
        rw [← h4, ← map_mul, show (1 / 2 : ℚ) * -4 = -(2 : ℚ) by norm_num, map_neg]
        simpa using congr_arg Neg.neg (C_nat 2)
      calc D * PowerSeries.derivative ℚ D
          = (PowerSeries.C (1 / 2 : ℚ) * 2) * (D * PowerSeries.derivative ℚ D) := by rw [hc2, one_mul]
        _ = PowerSeries.C (1 / 2 : ℚ) * (2 * D * PowerSeries.derivative ℚ D) := by ring
        _ = PowerSeries.C (1 / 2 : ℚ) * (-4) := hmul
        _ = -2 := hc4
    have hD2_deriv : D ^ 2 * PowerSeries.derivative ℚ B = 2 * B := by
      calc D ^ 2 * PowerSeries.derivative ℚ B
          = D * (D * PowerSeries.derivative ℚ B) := by ring
        _ = D * (- (B * PowerSeries.derivative ℚ D)) := by linear_combination D * hd2
        _ = - (D * PowerSeries.derivative ℚ D) * B := by ring
        _ = 2 * B := by rw [hD_deriv]; ring
    rwa [hD2] at hD2_deriv
  have hBcoeff : ∀ k : ℕ, PowerSeries.coeff k B = ((2 * k).choose k : ℚ) := by
    intro k
    induction k with
    | zero =>
      have h0 := congr_arg (PowerSeries.coeff 0) hDB
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 0), PowerSeries.coeff_one] at h0
      · have hD0 : PowerSeries.coeff 0 D = 1 := by
          simp only [D, map_sub, map_mul, PowerSeries.coeff_one, ↓reduceIte, mul_assoc,
            coeff_X_mul_zero, mul_zero, sub_zero]
          norm_num
        rw [hD0, one_mul] at h0
        simpa using h0
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        exfalso; apply hne; ext <;> omega
      · intro hmem
        exfalso; apply hmem
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        rfl
    | succ k ih =>
      have hk := congr_arg (PowerSeries.coeff k) hBderiv
      have hc2 : PowerSeries.C (2 : ℚ) = 2 := by
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, C_nat]; norm_num
      have hc4 : PowerSeries.C (4 : ℚ) = 4 := by
        rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, C_nat]; norm_num
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, ← hc2,
        PowerSeries.coeff_C_mul] at hk
      have hX : PowerSeries.coeff k (4 * PowerSeries.X * PowerSeries.derivative ℚ B) =
          4 * (k : ℚ) * PowerSeries.coeff k B := by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, zero_mul]
          rw [mul_assoc, ← hc4, PowerSeries.coeff_C_mul, coeff_X_mul_zero, mul_zero]
        | succ k' =>
          rw [mul_assoc, ← hc4, PowerSeries.coeff_C_mul, coeff_X_mul_succ, PowerSeries.coeff_derivative]
          push_cast
          ring
      rw [hX] at hk
      have hk' : ((k : ℚ) + 1) * PowerSeries.coeff (k + 1) B =
          (4 * k + 2) * PowerSeries.coeff k B := by linarith
      have hcb := Nat.succ_mul_centralBinom_succ k
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hcb
      have hcbq : ((k : ℚ) + 1) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) =
          (4 * k + 2) * (((2 * k).choose k : ℕ) : ℚ) := by
        have hcb' : ((k + 1 : ℕ) : ℚ) * ((2 * (k + 1)).choose (k + 1) : ℚ) =
            ((2 * (2 * k + 1) : ℕ) : ℚ) * ((2 * k).choose k : ℚ) := by
          exact_mod_cast hcb
        push_cast at hcb'
        linarith
      rw [ih] at hk'
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (hk'.trans hcbq.symm)
  have hMps : Mps = PowerSeries.X * C ^ 2 + 2 * PowerSeries.X * C * Mps := by
    have hc2 : PowerSeries.C (2 : ℚ) = 2 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, C_nat]; norm_num
    ext a
    cases a with
    | zero =>
      simp only [Mps, M_nat, Nat.cast_zero, PowerSeries.coeff_mk, map_add, coeff_X_mul_zero,
        zero_add, mul_assoc]
      rw [← hc2, PowerSeries.coeff_C_mul, coeff_X_mul_zero, mul_zero]
    | succ a =>
      rw [PowerSeries.coeff_mk, map_add, coeff_X_mul_succ,
        show 2 * PowerSeries.X * C * Mps = PowerSeries.C (2 : ℚ) * (PowerSeries.X * (C * Mps)) by
          rw [hc2]; ring,
        PowerSeries.coeff_C_mul, coeff_X_mul_succ, sq, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul,
        sum_antidiagonal_eq_range a (fun i j => PowerSeries.coeff i C * PowerSeries.coeff j C),
        sum_antidiagonal_eq_range a (fun i j => PowerSeries.coeff i C * PowerSeries.coeff j Mps),
        Finset.mul_sum]
      simp only [C, Mps, PowerSeries.coeff_mk, M_nat_succ]
      push_cast
      have hflip : ∑ i ∈ Finset.range (a + 1), (M_nat i : ℚ) * (catalan (a - i) : ℚ) =
          ∑ i ∈ Finset.range (a + 1), (catalan i : ℚ) * (M_nat (a - i) : ℚ) := by
        refine Finset.sum_bij (fun i _ => a - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 h; rw [Finset.mem_range] at hi1 hi2; omega
        · intro j hj; rw [Finset.mem_range] at hj; refine ⟨a - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi; rw [Finset.mem_range] at hi; rw [show a - (a - i) = i by omega, mul_comm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hflip, ← Finset.mul_sum]
      ring
  have hM_sol : Mps = (C - 1) * B := by
    have h1 : D * Mps = C - 1 := by
      have : D * Mps = PowerSeries.X * C ^ 2 := by
        dsimp [D]
        linear_combination hMps
      linear_combination this - hC
    calc Mps = (B * D) * Mps := by rw [hBD, one_mul]
      _ = B * (D * Mps) := by ring
      _ = (C - 1) * B := by rw [h1]; ring
  have hNps : Nps = PowerSeries.X * C * Nps + PowerSeries.X * Mps * C := by
    ext k
    cases k with
    | zero =>
      simp only [Nps, N_nat, Nat.cast_zero, PowerSeries.coeff_mk, map_add]
      rw [mul_assoc, coeff_X_mul_zero, mul_assoc, coeff_X_mul_zero, add_zero]
    | succ k =>
      rw [PowerSeries.coeff_mk, map_add, mul_assoc PowerSeries.X C Nps, coeff_X_mul_succ,
        mul_assoc PowerSeries.X Mps C, coeff_X_mul_succ, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul,
        sum_antidiagonal_eq_range k (fun i j => PowerSeries.coeff i C * PowerSeries.coeff j Nps),
        sum_antidiagonal_eq_range k (fun i j => PowerSeries.coeff i Mps * PowerSeries.coeff j C),
        ← Finset.sum_add_distrib]
      simp only [C, Mps, Nps, PowerSeries.coeff_mk, N_nat_succ]
      push_cast
      rfl
  have hN_sol : 4 * PowerSeries.X ^ 2 * Nps =
      (2 - 8 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * B - 2 * (1 - 2 * PowerSeries.X) := by
    have h1 : (1 - PowerSeries.X * C) * Nps = PowerSeries.X * C * Mps := by
      linear_combination hNps
    have hCinv : C * (1 - PowerSeries.X * C) = 1 := by
      linear_combination hC
    have hN_B : Nps = (C - 1) ^ 2 * B := by
      calc Nps = (C * (1 - PowerSeries.X * C)) * Nps := by rw [hCinv, one_mul]
        _ = C * ((1 - PowerSeries.X * C) * Nps) := by ring
        _ = (PowerSeries.X * C ^ 2) * Mps := by rw [h1]; ring
        _ = (C - 1) * ((C - 1) * B) := by
          rw [hM_sol, show PowerSeries.X * C ^ 2 = C - 1 from by linear_combination -hC]
        _ = (C - 1) ^ 2 * B := by ring
    have hXC : 2 * PowerSeries.X * (C - 1) = (1 - 2 * PowerSeries.X) - D := by
      dsimp [D]; ring
    calc 4 * PowerSeries.X ^ 2 * Nps
        = (2 * PowerSeries.X * (C - 1)) ^ 2 * B := by rw [hN_B]; ring
      _ = ((1 - 2 * PowerSeries.X) - D) ^ 2 * B := by rw [hXC]
      _ = ((1 - 2 * PowerSeries.X) ^ 2 + D ^ 2) * B -
            2 * (1 - 2 * PowerSeries.X) * (D * B) := by ring
      _ = (2 - 8 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * B -
            2 * (1 - 2 * PowerSeries.X) := by rw [hD2, hDB]; ring
  have hN_binom : 4 * (N_nat n : ℚ) =
      2 * ((2 * (n + 2)).choose (n + 2) : ℚ) -
        8 * ((2 * (n + 1)).choose (n + 1) : ℚ) + 4 * ((2 * n).choose n : ℚ) := by
    have hk := congr_arg (PowerSeries.coeff (n + 2)) hN_sol
    have hlhs : PowerSeries.coeff (n + 2) (4 * PowerSeries.X ^ 2 * Nps) = 4 * (N_nat n : ℚ) := by
      rw [mul_assoc (4 : PowerSeries ℚ) (PowerSeries.X ^ 2) Nps,
        show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) by
          rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, C_nat]; norm_num,
        PowerSeries.coeff_C_mul, coeff_X_sq_mul]
      simp [Nps, PowerSeries.coeff_mk]
    have hr2 : PowerSeries.coeff (n + 2) ((2 * (1 - 2 * PowerSeries.X)) : PowerSeries ℚ) = 0 := by
      have hc2 : PowerSeries.C (2 : ℚ) = 2 := by simpa using C_nat 2
      rw [← hc2, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp
    have hr1 : PowerSeries.coeff (n + 2) ((2 - 8 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * B) =
        2 * ((2 * (n + 2)).choose (n + 2) : ℚ) -
          8 * ((2 * (n + 1)).choose (n + 1) : ℚ) + 4 * ((2 * n).choose n : ℚ) := by
      rw [add_mul, sub_mul, map_add, map_sub,
        show (2 : PowerSeries ℚ) * B = PowerSeries.C (2 : ℚ) * B by
          rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, C_nat]; norm_num,
        PowerSeries.coeff_C_mul,
        mul_assoc (8 : PowerSeries ℚ) PowerSeries.X B,
        show (8 : PowerSeries ℚ) = PowerSeries.C (8 : ℚ) by
          rw [show (8 : ℚ) = ((8 : ℕ) : ℚ) by norm_num, C_nat]; norm_num,
        PowerSeries.coeff_C_mul, coeff_X_mul_succ,
        mul_assoc (4 : PowerSeries ℚ) (PowerSeries.X ^ 2) B,
        show (4 : PowerSeries ℚ) = PowerSeries.C (4 : ℚ) by
          rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, C_nat]; norm_num,
        PowerSeries.coeff_C_mul, coeff_X_sq_mul, hBcoeff, hBcoeff, hBcoeff]
    rw [hlhs, map_sub, hr2, sub_zero, hr1] at hk
    exact hk
  have hcb1 : ((n : ℚ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℚ) =
      (4 * n + 2) * ((2 * n).choose n : ℚ) := by
    have h := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have hq : ((n + 1 : ℕ) : ℚ) * ((2 * (n + 1)).choose (n + 1) : ℚ) =
        ((2 * (2 * n + 1) : ℕ) : ℚ) * ((2 * n).choose n : ℚ) := by exact_mod_cast h
    push_cast at hq
    linarith
  have hcb2 : ((n : ℚ) + 2) * ((2 * (n + 2)).choose (n + 2) : ℚ) =
      (4 * n + 6) * ((2 * (n + 1)).choose (n + 1) : ℚ) := by
    have h := Nat.succ_mul_centralBinom_succ (n + 1)
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have hq : ((n + 1 + 1 : ℕ) : ℚ) * ((2 * (n + 2)).choose (n + 2) : ℚ) =
        ((2 * (2 * (n + 1) + 1) : ℕ) : ℚ) * ((2 * (n + 1)).choose (n + 1) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith
  have hcat : ((n : ℚ) + 1) * (catalan n : ℚ) = ((2 * n).choose n : ℚ) := by
    exact_mod_cast succ_mul_catalan n
  have hmain_q : ((n : ℚ) + 2) * ((catalan n : ℚ) + N_nat n) =
      (catalan n : ℚ) * ((n : ℚ) ^ 2 + 2) := by
    have h1 : 4 * ((n : ℚ) + 1) * ((n : ℚ) + 2) * (N_nat n : ℚ) =
        4 * ((n : ℚ) + 1) * (n ^ 2 - n) * (catalan n : ℚ) := by
      linear_combination ((n : ℚ) + 1) * ((n : ℚ) + 2) * hN_binom +
        2 * ((n : ℚ) + 1) * hcb2 - 4 * hcb1 - 4 * (n ^ 2 - n) * hcat
    have hne : 4 * ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 2) * (N_nat n : ℚ) = (n ^ 2 - n) * (catalan n : ℚ) :=
      mul_left_cancel₀ hne (by linear_combination h1)
    linear_combination h2
  exact_mod_cast hmain_q

/-! ### Part 2: Finite Enumeration of Binary Trees -/

private def trees : ℕ → Finset (BinaryTree Unit)
  | 0 => {.nil}
  | n + 1 => (Finset.range (n + 1)).attach.biUnion fun i =>
      (trees i.1 ×ˢ trees (n - i.1)).image fun p => .node () p.1 p.2
termination_by n => n
decreasing_by
  all_goals have := Finset.mem_range.mp i.2; omega

private lemma trees_succ (n : ℕ) :
    trees (n + 1) = (Finset.range (n + 1)).biUnion fun i =>
      (trees i ×ˢ trees (n - i)).image fun p => .node () p.1 p.2 := by
  rw [trees]
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
  constructor <;> rintro ⟨a, ha, h⟩ <;> exact ⟨a, ha, h⟩

private lemma mem_trees : ∀ (n : ℕ) (t : BinaryTree Unit), t ∈ trees n ↔ t.numNodes = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t
    cases n with
    | zero =>
      cases t <;> simp [trees, BinaryTree.numNodes]
    | succ n =>
      cases t with
      | nil => simp [trees_succ, BinaryTree.numNodes]
      | node u l r =>
        cases u
        simp only [trees_succ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_product, BinaryTree.numNodes]
        constructor
        · rintro ⟨i, hi, ⟨l', r'⟩, ⟨hl', hr'⟩, h⟩
          injection h with _ hl hr
          subst hl; subst hr
          rw [(ih i (by omega) l').mp hl', (ih (n - i) (by omega) r').mp hr']
          omega
        · intro hsum
          refine ⟨l.numNodes, by omega, (l, r), ⟨(ih l.numNodes (by omega) l).mpr rfl,
            (ih (n - l.numNodes) (by omega) r).mpr (by omega)⟩, rfl⟩

private lemma card_trees (n : ℕ) : (trees n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [trees]
    | succ n =>
      rw [trees_succ, Finset.card_biUnion]
      · rw [catalan_succ_range]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have him : ((trees i ×ˢ trees (n - i)).image
            (fun p : BinaryTree Unit × BinaryTree Unit => BinaryTree.node () p.1 p.2)).card =
            (trees i).card * (trees (n - i)).card := by
          rw [← Finset.card_product]
          refine Finset.card_image_of_injOn ?_
          rintro ⟨l1, r1⟩ _ ⟨l2, r2⟩ _ heq
          injection heq with _ hl hr
          exact Prod.ext hl hr
        rw [him, ih i (by omega), ih (n - i) (by omega)]
      · intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_image, Finset.mem_product] at ht1 ht2
        rcases ht1 with ⟨⟨l1, r1⟩, ⟨hl1, _⟩, rfl⟩
        rcases ht2 with ⟨⟨l2, r2⟩, ⟨hl2, _⟩, h⟩
        injection h with _ hl _
        dsimp only at hl
        have h1 := (mem_trees i l1).mp hl1
        have h2 := (mem_trees j l2).mp hl2
        have hl_n : l1.numNodes = l2.numNodes := congr_arg BinaryTree.numNodes hl.symm
        omega

/-! ### Part 3: Right-Spine Decomposition and Linear Intervals -/

private def rightSpine : BinaryTree Unit → List (BinaryTree Unit)
  | .nil => []
  | .node _ l r => l :: rightSpine r

private def ofSpine : List (BinaryTree Unit) → BinaryTree Unit
  | [] => .nil
  | l :: ls => .node () l (ofSpine ls)

private lemma ofSpine_rightSpine (t : BinaryTree Unit) : ofSpine (rightSpine t) = t := by
  induction t with
  | nil => rfl
  | node u l r _ ihr =>
    cases u
    simp only [rightSpine, ofSpine, ihr]

private lemma rightSpine_ofSpine (ls : List (BinaryTree Unit)) :
    rightSpine (ofSpine ls) = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [ofSpine, rightSpine, ih]

private lemma ofSpine_inj {ls1 ls2 : List (BinaryTree Unit)}
    (h : ofSpine ls1 = ofSpine ls2) : ls1 = ls2 := by
  have := congr_arg rightSpine h
  rwa [rightSpine_ofSpine, rightSpine_ofSpine] at this

private def weightSum (ls : List (BinaryTree Unit)) : ℕ :=
  (ls.map fun w => w.numNodes + 1).sum

private lemma weightSum_append (ls1 ls2 : List (BinaryTree Unit)) :
    weightSum (ls1 ++ ls2) = weightSum ls1 + weightSum ls2 := by
  simp [weightSum, List.map_append, List.sum_append]

private lemma numNodes_ofSpine (ls : List (BinaryTree Unit)) :
    (ofSpine ls).numNodes = weightSum ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [ofSpine, BinaryTree.numNodes, weightSum, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma append_eq_of_weightSum_eq {ms1 ms2 ms1' ms2' : List (BinaryTree Unit)}
    (happ : ms1 ++ ms2 = ms1' ++ ms2') (hw : weightSum ms1 = weightSum ms1') :
    ms1 = ms1' ∧ ms2 = ms2' := by
  induction ms1 generalizing ms1' with
  | nil =>
    cases ms1' with
    | nil => exact ⟨rfl, happ⟩
    | cons a as =>
      simp only [weightSum, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at hw
      omega
  | cons x xs ih =>
    cases ms1' with
    | nil =>
      simp only [weightSum, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at hw
      omega
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at happ
      rcases happ with ⟨rfl, happ'⟩
      simp only [weightSum, List.map_cons, List.sum_cons] at hw
      obtain ⟨hxs, hms⟩ := ih happ' (by dsimp only [weightSum] at hw ⊢; omega)
      exact ⟨congr_arg (x :: ·) hxs, hms⟩

private lemma rightArmRotation_length {s t : BinaryTree Unit} (h : RightArmRotation s t) :
    (rightSpine t).length = (rightSpine s).length + 1 := by
  induction h with
  | root x y z => simp [rightSpine]
  | right left _ ih => simp [rightSpine, ih]

private lemma rightArmRotation_numNodes {s t : BinaryTree Unit} (h : RightArmRotation s t) :
    t.numNodes = s.numNodes := by
  induction h with
  | root x y z => simp [BinaryTree.numNodes]; omega
  | right left _ ih => simp [BinaryTree.numNodes, ih]

private lemma below_length_le {s t : BinaryTree Unit} (h : Below s t) :
    (rightSpine s).length ≤ (rightSpine t).length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => rw [rightArmRotation_length hstep]; omega

private lemma below_eq_of_length_eq {s t : BinaryTree Unit} (h : Below s t)
    (hlen : (rightSpine s).length = (rightSpine t).length) : s = t := by
  rcases Relation.ReflTransGen.cases_head h with heq | ⟨m, hm, hmt⟩
  · exact heq
  · have h1 := rightArmRotation_length hm
    have h2 := below_length_le hmt
    omega

private lemma below_antisymm {s t : BinaryTree Unit} (h1 : Below s t) (h2 : Below t s) :
    s = t :=
  below_eq_of_length_eq h1 (le_antisymm (below_length_le h1) (below_length_le h2))

private lemma below_numNodes {s t : BinaryTree Unit} (h : Below s t) :
    t.numNodes = s.numNodes := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [rightArmRotation_numNodes hstep, ih]

private lemma below_right {l : BinaryTree Unit} {r r' : BinaryTree Unit} (h : Below r r') :
    Below (.node () l r) (.node () l r') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (RightArmRotation.right l hstep)

private lemma below_node_nil_or_split (l r t : BinaryTree Unit) (h : Below (.node () l r) t) :
    (∃ r', Below r r' ∧ t = .node () l r') ∨
      (∃ x y, l = .node () x y ∧ Below (.node () x (.node () y r)) t) := by
  have hgen : ∀ s, Below s t → ∀ l r, s = .node () l r →
      (∃ r', Below r r' ∧ t = .node () l r') ∨
        (∃ x y, l = .node () x y ∧ Below (.node () x (.node () y r)) t) := by
    intro s hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro l r heq
      cases heq
      left
      exact ⟨r, Relation.ReflTransGen.refl, rfl⟩
    | head hstep hm ih =>
      intro l r heq
      subst heq
      cases hstep with
      | root x y z =>
        right
        exact ⟨x, y, rfl, hm⟩
      | right _ hr =>
        rcases ih l _ rfl with ⟨r', hr', rfl⟩ | ⟨x, y, hl, hsub⟩
        · left
          exact ⟨r', Relation.ReflTransGen.head hr hr', rfl⟩
        · right
          refine ⟨x, y, hl, Relation.ReflTransGen.trans ?_ hsub⟩
          exact below_right (below_right (Relation.ReflTransGen.single hr))
  exact hgen (.node () l r) h l r rfl

private lemma rightArmRotation_ofSpine_append (ls1 ls2 : List (BinaryTree Unit))
    {m : BinaryTree Unit} (h : RightArmRotation (ofSpine (ls1 ++ ls2)) m) :
    (∃ ls1', RightArmRotation (ofSpine ls1) (ofSpine ls1') ∧ m = ofSpine (ls1' ++ ls2)) ∨
      (∃ ls2', RightArmRotation (ofSpine ls2) (ofSpine ls2') ∧ m = ofSpine (ls1 ++ ls2')) := by
  induction ls1 generalizing m with
  | nil =>
    right
    refine ⟨rightSpine m, ?_, (ofSpine_rightSpine m).symm⟩
    simpa [ofSpine, ofSpine_rightSpine] using h
  | cons l ls1 ih =>
    simp only [List.cons_append, ofSpine] at h
    cases h with
    | root x y z =>
      left
      refine ⟨x :: y :: ls1, RightArmRotation.root x y (ofSpine ls1), ?_⟩
      simp only [List.cons_append, ofSpine]
    | right _ htail =>
      rcases ih htail with ⟨ls1', h1, hm⟩ | ⟨ls2', h2, hm⟩
      · left
        refine ⟨l :: ls1', RightArmRotation.right l h1, ?_⟩
        simp only [List.cons_append, ofSpine, hm]
      · right
        refine ⟨ls2', h2, ?_⟩
        simp only [List.cons_append, ofSpine, hm]

private lemma below_ofSpine_append_left (ls1 ms1 ls2 : List (BinaryTree Unit))
    (h : Below (ofSpine ls1) (ofSpine ms1)) :
    Below (ofSpine (ls1 ++ ls2)) (ofSpine (ms1 ++ ls2)) := by
  have hstep : ∀ s t, RightArmRotation s t →
      Below (ofSpine (rightSpine s ++ ls2)) (ofSpine (rightSpine t ++ ls2)) := by
    intro s t hst
    induction hst with
    | root x y z =>
      simp only [rightSpine, List.cons_append, ofSpine]
      exact Relation.ReflTransGen.single (RightArmRotation.root x y _)
    | right left _ ih =>
      simp only [rightSpine, List.cons_append, ofSpine]
      exact below_right ih
  have hgen : ∀ s t, Below s t →
      Below (ofSpine (rightSpine s ++ ls2)) (ofSpine (rightSpine t ++ ls2)) := by
    intro s t hst
    induction hst with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hr ih => exact Relation.ReflTransGen.trans ih (hstep _ _ hr)
  simpa [rightSpine_ofSpine] using hgen (ofSpine ls1) (ofSpine ms1) h

private lemma below_ofSpine_append_right (ls1 ls2 ms2 : List (BinaryTree Unit))
    (h : Below (ofSpine ls2) (ofSpine ms2)) :
    Below (ofSpine (ls1 ++ ls2)) (ofSpine (ls1 ++ ms2)) := by
  induction ls1 with
  | nil => exact h
  | cons l ls1 ih => exact below_right ih

private lemma below_ofSpine_append_iff (ls1 ls2 : List (BinaryTree Unit)) (t : BinaryTree Unit) :
    Below (ofSpine (ls1 ++ ls2)) t ↔
      ∃ ms1 ms2, Below (ofSpine ls1) (ofSpine ms1) ∧
        Below (ofSpine ls2) (ofSpine ms2) ∧ t = ofSpine (ms1 ++ ms2) := by
  constructor
  · intro h
    have hgen : ∀ s, Below s t → ∀ a b, s = ofSpine (a ++ b) →
        ∃ ms1 ms2, Below (ofSpine a) (ofSpine ms1) ∧
          Below (ofSpine b) (ofSpine ms2) ∧ t = ofSpine (ms1 ++ ms2) := by
      intro s hs
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro a b heq
        exact ⟨a, b, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, heq⟩
      | head hstep _ ih =>
        intro a b heq
        subst heq
        rcases rightArmRotation_ofSpine_append a b hstep with
          ⟨a', ha', hm⟩ | ⟨b', hb', hm⟩
        · rcases ih a' b hm with ⟨ms1, ms2, h1, h2, ht⟩
          exact ⟨ms1, ms2, Relation.ReflTransGen.head ha' h1, h2, ht⟩
        · rcases ih a b' hm with ⟨ms1, ms2, h1, h2, ht⟩
          exact ⟨ms1, ms2, h1, Relation.ReflTransGen.head hb' h2, ht⟩
    exact hgen (ofSpine (ls1 ++ ls2)) h ls1 ls2 rfl
  · rintro ⟨ms1, ms2, h1, h2, rfl⟩
    exact Relation.ReflTransGen.trans (below_ofSpine_append_left ls1 ms1 ls2 h1)
      (below_ofSpine_append_right ms1 ls2 ms2 h2)

private lemma interval_ofSpine_append_left (ls1 ms1 ls2 : List (BinaryTree Unit))
    (h1 : Below (ofSpine ls1) (ofSpine ms1)) (u : BinaryTree Unit)
    (hsu : Below (ofSpine (ls1 ++ ls2)) u) (hut : Below u (ofSpine (ms1 ++ ls2))) :
    ∃ us1, Below (ofSpine ls1) (ofSpine us1) ∧ Below (ofSpine us1) (ofSpine ms1) ∧
      u = ofSpine (us1 ++ ls2) := by
  rw [below_ofSpine_append_iff] at hsu
  rcases hsu with ⟨us1, us2, hu1, hu2, rfl⟩
  rw [below_ofSpine_append_iff] at hut
  rcases hut with ⟨vs1, vs2, hv1, hv2, happ⟩
  have hls : ms1 ++ ls2 = vs1 ++ vs2 := ofSpine_inj happ
  have hw1 : weightSum ms1 = weightSum ls1 := by
    rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact below_numNodes h1
  have hw2 : weightSum vs1 = weightSum us1 := by
    rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact below_numNodes hv1
  have hw3 : weightSum us1 = weightSum ls1 := by
    rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact below_numNodes hu1
  obtain ⟨rfl, hvs2⟩ := append_eq_of_weightSum_eq hls (by omega)
  have hus2 : ofSpine us2 = ofSpine ls2 := by
    apply below_antisymm
    · rw [← hvs2] at hv2; exact hv2
    · exact hu2
  obtain rfl := ofSpine_inj hus2
  exact ⟨us1, hu1, hv1, rfl⟩

private lemma interval_ofSpine_append_right (ls1 ls2 ms2 : List (BinaryTree Unit))
    (h2 : Below (ofSpine ls2) (ofSpine ms2)) (u : BinaryTree Unit)
    (hsu : Below (ofSpine (ls1 ++ ls2)) u) (hut : Below u (ofSpine (ls1 ++ ms2))) :
    ∃ us2, Below (ofSpine ls2) (ofSpine us2) ∧ Below (ofSpine us2) (ofSpine ms2) ∧
      u = ofSpine (ls1 ++ us2) := by
  rw [below_ofSpine_append_iff] at hsu
  rcases hsu with ⟨us1, us2, hu1, hu2, rfl⟩
  rw [below_ofSpine_append_iff] at hut
  rcases hut with ⟨vs1, vs2, hv1, hv2, happ⟩
  have hls : ls1 ++ ms2 = vs1 ++ vs2 := ofSpine_inj happ
  have hw1 : weightSum ls1 = weightSum us1 := by
    rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact (below_numNodes hu1).symm
  have hw2 : weightSum vs1 = weightSum us1 := by
    rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact below_numNodes hv1
  obtain ⟨rfl, hvs2⟩ := append_eq_of_weightSum_eq hls (by omega)
  have hus1 : ofSpine us1 = ofSpine ls1 := below_antisymm hv1 hu1
  obtain rfl := ofSpine_inj hus1
  rw [← hvs2] at hv2
  exact ⟨us2, hu2, hv2, rfl⟩

private lemma isLinearInterval_ofSpine_append (ls1 ls2 ms1 ms2 : List (BinaryTree Unit))
    (h1 : Below (ofSpine ls1) (ofSpine ms1)) (h2 : Below (ofSpine ls2) (ofSpine ms2)) :
    IsLinearInterval (ofSpine (ls1 ++ ls2)) (ofSpine (ms1 ++ ms2)) ↔
      (ms1 = ls1 ∧ IsLinearInterval (ofSpine ls2) (ofSpine ms2)) ∨
        (ms2 = ls2 ∧ IsLinearInterval (ofSpine ls1) (ofSpine ms1)) := by
  constructor
  · intro hlin
    by_cases hm1 : ms1 = ls1
    · left
      refine ⟨hm1, ?_⟩
      rw [hm1] at h1 hlin
      refine ⟨h2, ?_⟩
      intro u v hsu hut hsv hvt
      have hcomp := hlin.2 (ofSpine (ls1 ++ rightSpine u)) (ofSpine (ls1 ++ rightSpine v))
        (below_ofSpine_append_right ls1 ls2 (rightSpine u) (by simpa [ofSpine_rightSpine]))
        (below_ofSpine_append_right ls1 (rightSpine u) ms2 (by simpa [ofSpine_rightSpine]))
        (below_ofSpine_append_right ls1 ls2 (rightSpine v) (by simpa [ofSpine_rightSpine]))
        (below_ofSpine_append_right ls1 (rightSpine v) ms2 (by simpa [ofSpine_rightSpine]))
      rcases hcomp with huv | hvu
      · left
        rw [below_ofSpine_append_iff] at huv
        rcases huv with ⟨a, b, ha, hb, heq'⟩
        have happ := ofSpine_inj heq'
        have hw_a : weightSum a = weightSum ls1 := by
          rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact below_numNodes ha
        obtain ⟨rfl, hb'⟩ := append_eq_of_weightSum_eq happ hw_a.symm
        rw [← hb'] at hb
        simp only [ofSpine_rightSpine] at hb
        exact hb
      · right
        rw [below_ofSpine_append_iff] at hvu
        rcases hvu with ⟨a, b, ha, hb, heq'⟩
        have happ := ofSpine_inj heq'
        have hw_a : weightSum a = weightSum ls1 := by
          rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact below_numNodes ha
        obtain ⟨rfl, hb'⟩ := append_eq_of_weightSum_eq happ hw_a.symm
        rw [← hb'] at hb
        simp only [ofSpine_rightSpine] at hb
        exact hb
    · by_cases hm2 : ms2 = ls2
      · right
        refine ⟨hm2, ?_⟩
        rw [hm2] at h2 hlin
        refine ⟨h1, ?_⟩
        intro u v hsu hut hsv hvt
        have hcomp := hlin.2 (ofSpine (rightSpine u ++ ls2)) (ofSpine (rightSpine v ++ ls2))
          (below_ofSpine_append_left ls1 (rightSpine u) ls2 (by simpa [ofSpine_rightSpine]))
          (below_ofSpine_append_left (rightSpine u) ms1 ls2 (by simpa [ofSpine_rightSpine]))
          (below_ofSpine_append_left ls1 (rightSpine v) ls2 (by simpa [ofSpine_rightSpine]))
          (below_ofSpine_append_left (rightSpine v) ms1 ls2 (by simpa [ofSpine_rightSpine]))
        rcases hcomp with huv | hvu
        · left
          rw [below_ofSpine_append_iff] at huv
          rcases huv with ⟨a, b, ha, hb, heq'⟩
          have happ := ofSpine_inj heq'
          have hwa : weightSum a = weightSum (rightSpine u) := by
            rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact below_numNodes ha
          have hw1 : weightSum (rightSpine u) = weightSum ls1 := by
            rw [← numNodes_ofSpine, ← numNodes_ofSpine, ofSpine_rightSpine]; exact below_numNodes hsu
          have hw2 : weightSum (rightSpine v) = weightSum ls1 := by
            rw [← numNodes_ofSpine, ← numNodes_ofSpine, ofSpine_rightSpine]; exact below_numNodes hsv
          obtain ⟨ha', _⟩ := append_eq_of_weightSum_eq happ (by omega)
          rw [← ha'] at ha
          simp only [ofSpine_rightSpine] at ha
          exact ha
        · right
          rw [below_ofSpine_append_iff] at hvu
          rcases hvu with ⟨a, b, ha, hb, heq'⟩
          have happ := ofSpine_inj heq'
          have hwa : weightSum a = weightSum (rightSpine v) := by
            rw [← numNodes_ofSpine, ← numNodes_ofSpine]; exact below_numNodes ha
          have hw1 : weightSum (rightSpine u) = weightSum ls1 := by
            rw [← numNodes_ofSpine, ← numNodes_ofSpine, ofSpine_rightSpine]; exact below_numNodes hsu
          have hw2 : weightSum (rightSpine v) = weightSum ls1 := by
            rw [← numNodes_ofSpine, ← numNodes_ofSpine, ofSpine_rightSpine]; exact below_numNodes hsv
          obtain ⟨ha', _⟩ := append_eq_of_weightSum_eq happ (by omega)
          rw [← ha'] at ha
          simp only [ofSpine_rightSpine] at ha
          exact ha
      · exfalso
        have hne1 : ofSpine ls1 ≠ ofSpine ms1 := fun h => hm1 (ofSpine_inj h).symm
        have hne2 : ofSpine ls2 ≠ ofSpine ms2 := fun h => hm2 (ofSpine_inj h).symm
        rcases Relation.ReflTransGen.cases_head h1 with heq | ⟨m1, hm1', hmt1⟩
        · exact hne1 heq
        · rcases Relation.ReflTransGen.cases_head h2 with heq | ⟨m2, hm2', hmt2⟩
          · exact hne2 heq
          · let u := ofSpine (rightSpine m1 ++ ls2)
            let v := ofSpine (ls1 ++ rightSpine m2)
            have hsu : Below (ofSpine (ls1 ++ ls2)) u :=
              below_ofSpine_append_left ls1 (rightSpine m1) ls2
                (by show Below (ofSpine ls1) (ofSpine (rightSpine m1)); rw [ofSpine_rightSpine]
                    exact Relation.ReflTransGen.single hm1')
            have hut : Below u (ofSpine (ms1 ++ ms2)) := by
              refine Relation.ReflTransGen.trans
                (below_ofSpine_append_left (rightSpine m1) ms1 ls2
                  (by rw [ofSpine_rightSpine]; exact hmt1))
                (below_ofSpine_append_right ms1 ls2 ms2 h2)
            have hsv : Below (ofSpine (ls1 ++ ls2)) v :=
              below_ofSpine_append_right ls1 ls2 (rightSpine m2)
                (by show Below (ofSpine ls2) (ofSpine (rightSpine m2)); rw [ofSpine_rightSpine]
                    exact Relation.ReflTransGen.single hm2')
            have hvt : Below v (ofSpine (ms1 ++ ms2)) := by
              refine Relation.ReflTransGen.trans
                (below_ofSpine_append_left ls1 ms1 (rightSpine m2) h1)
                (below_ofSpine_append_right ms1 (rightSpine m2) ms2
                  (by rw [ofSpine_rightSpine]; exact hmt2))
            have hlenu : (rightSpine u).length = (ls1 ++ ls2).length + 1 := by
              dsimp [u]
              rw [rightSpine_ofSpine, List.length_append, List.length_append,
                rightArmRotation_length hm1', rightSpine_ofSpine]
              omega
            have hlenv : (rightSpine v).length = (ls1 ++ ls2).length + 1 := by
              dsimp [v]
              rw [rightSpine_ofSpine, List.length_append, List.length_append,
                rightArmRotation_length hm2', rightSpine_ofSpine]
              omega
            have huv_eq : u = v := by
              rcases hlin.2 u v hsu hut hsv hvt with huv | hvu
              · exact below_eq_of_length_eq huv (by omega)
              · exact (below_eq_of_length_eq hvu (by omega)).symm
            have happ := ofSpine_inj huv_eq
            have hwa : weightSum (rightSpine m1) = weightSum ls1 := by
              rw [← numNodes_ofSpine, ← numNodes_ofSpine, ofSpine_rightSpine]
              exact rightArmRotation_numNodes hm1'
            obtain ⟨h_eq1, _⟩ := append_eq_of_weightSum_eq happ hwa
            have hlen1 := congr_arg List.length h_eq1
            rw [rightArmRotation_length hm1', rightSpine_ofSpine] at hlen1
            omega
  · rintro (⟨hm1, hlin2⟩ | ⟨hm2, hlin1⟩)
    · rw [hm1] at h1 ⊢
      refine ⟨below_ofSpine_append_right ls1 ls2 ms2 h2, ?_⟩
      intro u v hsu hut hsv hvt
      obtain ⟨us2, hus2, hus2', rfl⟩ := interval_ofSpine_append_right ls1 ls2 ms2 h2 u hsu hut
      obtain ⟨vs2, hvs2, hvs2', rfl⟩ := interval_ofSpine_append_right ls1 ls2 ms2 h2 v hsv hvt
      rcases hlin2.2 (ofSpine us2) (ofSpine vs2) hus2 hus2' hvs2 hvs2' with huv | hvu
      · left; exact below_ofSpine_append_right ls1 us2 vs2 huv
      · right; exact below_ofSpine_append_right ls1 vs2 us2 hvu
    · rw [hm2] at h2 ⊢
      refine ⟨below_ofSpine_append_left ls1 ms1 ls2 h1, ?_⟩
      intro u v hsu hut hsv hvt
      obtain ⟨us1, hus1, hus1', rfl⟩ := interval_ofSpine_append_left ls1 ms1 ls2 h1 u hsu hut
      obtain ⟨vs1, hvs1, hvs1', rfl⟩ := interval_ofSpine_append_left ls1 ms1 ls2 h1 v hsv hvt
      rcases hlin1.2 (ofSpine us1) (ofSpine vs1) hus1 hus1' hvs1 hvs1' with huv | hvu
      · left; exact below_ofSpine_append_left us1 vs1 ls2 huv
      · right; exact below_ofSpine_append_left vs1 us1 ls2 hvu

private lemma isLinearInterval_root_step (x y t : BinaryTree Unit)
    (h : Below (.node () x (.node () y .nil)) t) :
    IsLinearInterval (.node () (.node () x y) .nil) t ↔
      IsLinearInterval (.node () x (.node () y .nil)) t := by
  let s := BinaryTree.node () (BinaryTree.node () x y) .nil
  let u1 := BinaryTree.node () x (BinaryTree.node () y .nil)
  have hsu1 : Below s u1 := Relation.ReflTransGen.single (RightArmRotation.root x y .nil)
  constructor
  · intro hlin
    refine ⟨h, ?_⟩
    intro u v hsu hut hsv hvt
    exact hlin.2 u v (Relation.ReflTransGen.trans hsu1 hsu) hut
      (Relation.ReflTransGen.trans hsu1 hsv) hvt
  · intro hlin
    refine ⟨Relation.ReflTransGen.trans hsu1 h, ?_⟩
    have hsplit : ∀ w, Below s w → w = s ∨ Below u1 w := by
      intro w hsw
      rcases below_node_nil_or_split (.node () x y) .nil w hsw with ⟨r', hr', rfl⟩ | ⟨x', y', heq, hw⟩
      · left
        have : r' = .nil := by
          rcases Relation.ReflTransGen.cases_head hr' with h0 | ⟨m, hm, _⟩
          · exact h0.symm
          · cases hm
        subst this; rfl
      · right
        injection heq with _ hx hy
        subst hx; subst hy
        exact hw
    intro u v hsu hut hsv hvt
    rcases hsplit u hsu with rfl | hu
    · left; exact hsv
    · rcases hsplit v hsv with rfl | hv
      · right; exact hsu
      · exact hlin.2 u v hu hut hv hvt

private lemma isLinearInterval_refl (t : BinaryTree Unit) : IsLinearInterval t t := by
  refine ⟨Relation.ReflTransGen.refl, ?_⟩
  intro u v hsu hut hsv hvt
  have := below_antisymm hsu hut
  have := below_antisymm hsv hvt
  subst_vars
  left
  exact Relation.ReflTransGen.refl

open Classical in
private noncomputable def nonSingLin (n : ℕ) : Finset (BinaryTree Unit × BinaryTree Unit) :=
  (trees n ×ˢ trees n).filter fun p => p.1 ≠ p.2 ∧ IsLinearInterval p.1 p.2

open Classical in
private noncomputable def rootLin (a : ℕ) : Finset (BinaryTree Unit × BinaryTree Unit) :=
  (trees a ×ˢ trees (a + 1)).filter fun p =>
    .node () p.1 .nil ≠ p.2 ∧ IsLinearInterval (.node () p.1 .nil) p.2

private lemma card_rootLin (a : ℕ) : (rootLin a).card = M_nat a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    cases a with
    | zero =>
      have hempty : rootLin 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨l, t⟩ hmem
        simp only [rootLin, Finset.mem_filter, Finset.mem_product] at hmem
        have hl : l = .nil := by
          have := (mem_trees 0 l).mp hmem.1.1
          cases l <;> simp_all [BinaryTree.numNodes]
        subst hl
        rcases hmem with ⟨_, hne, hlin⟩
        rcases below_node_nil_or_split .nil .nil t hlin.1 with ⟨r', hr', rfl⟩ | ⟨_, _, heq, _⟩
        · have : r' = .nil := by
            rcases Relation.ReflTransGen.cases_head hr' with h0 | ⟨m, hm, _⟩
            · exact h0.symm
            · cases hm
          subst this; exact hne rfl
        · cases heq
      rw [hempty, Finset.card_empty, M_nat]
    | succ a =>
      let P1 (i : ℕ) := (trees i ×ˢ trees (a - i)).image
        fun xy => (BinaryTree.node () xy.1 xy.2, BinaryTree.node () xy.1 (.node () xy.2 .nil))
      let P2 (i : ℕ) := (trees i ×ˢ rootLin (a - i)).image
        fun xt => (BinaryTree.node () xt.1 xt.2.1, BinaryTree.node () xt.1 xt.2.2)
      let P3 (i : ℕ) := (rootLin i ×ˢ trees (a - i)).image
        fun ty => (BinaryTree.node () ty.1.1 ty.2, ofSpine (rightSpine ty.1.2 ++ [ty.2]))
      have hP1_card : ∀ i : ℕ, (P1 i).card = (trees i).card * (trees (a - i)).card := by
        intro i
        rw [← Finset.card_product]
        refine Finset.card_image_of_injOn ?_
        rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
        injection (Prod.mk.inj heq).1 with _ hx hy
        exact Prod.ext hx hy
      have hP2_card : ∀ i : ℕ, (P2 i).card = (trees i).card * (rootLin (a - i)).card := by
        intro i
        rw [← Finset.card_product]
        refine Finset.card_image_of_injOn ?_
        rintro ⟨x1, y1, t1⟩ _ ⟨x2, y2, t2⟩ _ heq
        injection (Prod.mk.inj heq).1 with _ hx hy
        injection (Prod.mk.inj heq).2 with _ _ ht
        exact Prod.ext hx (Prod.ext hy ht)
      have hP3_card : ∀ i : ℕ, (P3 i).card = (rootLin i).card * (trees (a - i)).card := by
        intro i
        rw [← Finset.card_product]
        refine Finset.card_image_of_injOn ?_
        rintro ⟨⟨x1, t1⟩, y1⟩ _ ⟨⟨x2, t2⟩, y2⟩ _ heq
        have hfst := (Prod.mk.inj heq).1
        have hx : x1 = x2 := by injection hfst
        have hy : y1 = y2 := by injection hfst
        have happ := ofSpine_inj (Prod.mk.inj heq).2
        have hlast : ∀ (ls1 ls2 : List (BinaryTree Unit)) (z1 z2 : BinaryTree Unit),
            ls1 ++ [z1] = ls2 ++ [z2] → ls1 = ls2 ∧ z1 = z2 := by
          intro ls1 ls2 z1 z2 heq'
          have hlen : ls1.length = ls2.length := by
            have := congr_arg List.length heq'
            simp only [List.length_append, List.length_singleton] at this
            omega
          have h_app := List.append_inj heq' hlen
          exact ⟨h_app.1, (List.cons.inj h_app.2).1⟩
        dsimp only at happ
        obtain ⟨ht, _⟩ := hlast _ _ _ _ happ
        have ht_eq : t1 = t2 := by
          rw [← ofSpine_rightSpine t1, ← ofSpine_rightSpine t2, ht]
        exact Prod.ext (Prod.ext hx ht_eq) hy
      have hpart : rootLin (a + 1) = (Finset.range (a + 1)).biUnion fun i =>
          (P1 i ∪ P2 i) ∪ P3 i := by
        ext ⟨l, t⟩
        simp only [rootLin, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_union, P1, P2, P3, Finset.mem_image]
        constructor
        · rintro ⟨⟨hl_mem, ht_mem⟩, hne, hlin⟩
          have hl_num := (mem_trees (a + 1) l).mp hl_mem
          have ht_num := (mem_trees (a + 2) t).mp ht_mem
          cases l with
          | nil => simp [BinaryTree.numNodes] at hl_num
          | node u x y =>
            cases u
            simp only [BinaryTree.numNodes] at hl_num
            have hx_mem : x ∈ trees x.numNodes := (mem_trees x.numNodes x).mpr rfl
            have hy_mem : y ∈ trees (a - x.numNodes) := (mem_trees (a - x.numNodes) y).mpr (by omega)
            have hstep : Below (.node () x (.node () y .nil)) t := by
              rcases below_node_nil_or_split (.node () x y) .nil t hlin.1 with
                ⟨r', hr', rfl⟩ | ⟨x', y', heq, hw⟩
              · have : r' = .nil := by
                  rcases Relation.ReflTransGen.cases_head hr' with h0 | ⟨m, hm, _⟩
                  · exact h0.symm
                  · cases hm
                subst this; exact absurd rfl hne
              · injection heq with _ hx' hy'
                subst hx'; subst hy'; exact hw
            have hlin' : IsLinearInterval (.node () x (.node () y .nil)) t :=
              (isLinearInterval_root_step x y t hstep).mp hlin
            have hstep_app : Below (ofSpine ([x] ++ [y])) t := by simpa [ofSpine] using hstep
            rw [below_ofSpine_append_iff] at hstep_app
            rcases hstep_app with ⟨ms1, ms2, hms1, hms2, rfl⟩
            have hlin_app : IsLinearInterval (ofSpine ([x] ++ [y])) (ofSpine (ms1 ++ ms2)) := by
              simpa [ofSpine] using hlin'
            rw [isLinearInterval_ofSpine_append [x] [y] ms1 ms2 hms1 hms2] at hlin_app
            refine ⟨x.numNodes, by omega, ?_⟩
            rcases hlin_app with ⟨rfl, hlin2⟩ | ⟨rfl, hlin1⟩
            · by_cases hms2_eq : ms2 = [y]
              · subst hms2_eq
                left; left
                exact ⟨(x, y), ⟨hx_mem, hy_mem⟩, rfl⟩
              · left; right
                have ht2_mem : ofSpine ms2 ∈ trees (a - x.numNodes + 1) := by
                  rw [mem_trees, below_numNodes hms2]
                  simp [ofSpine, BinaryTree.numNodes]
                  omega
                refine ⟨(x, y, ofSpine ms2), ⟨hx_mem, ⟨⟨hy_mem, ht2_mem⟩,
                  fun h => hms2_eq (ofSpine_inj (by simpa [ofSpine] using h.symm)),
                  by simpa [ofSpine] using hlin2⟩⟩, rfl⟩
            · by_cases hms1_eq : ms1 = [x]
              · subst hms1_eq
                left; left
                exact ⟨(x, y), ⟨hx_mem, hy_mem⟩, rfl⟩
              · right
                have ht1_mem : ofSpine ms1 ∈ trees (x.numNodes + 1) := by
                  rw [mem_trees, below_numNodes hms1]
                  simp [ofSpine, BinaryTree.numNodes]
                refine ⟨((x, ofSpine ms1), y), ⟨⟨⟨hx_mem, ht1_mem⟩,
                  fun h => hms1_eq (ofSpine_inj (by simpa [ofSpine] using h.symm)),
                  by simpa [ofSpine] using hlin1⟩, hy_mem⟩, ?_⟩
                simp only [rightSpine_ofSpine]
        · rintro ⟨i, hi, (⟨⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ | ⟨⟨x, y, ty⟩, ⟨hx, ⟨⟨hy, hty⟩, hne, hlin⟩⟩, h⟩⟩ |
              ⟨⟨⟨x, tx⟩, y⟩, ⟨⟨⟨hx, htx⟩, hne, hlin⟩, hy⟩, h⟩)⟩
          · obtain ⟨rfl, rfl⟩ := h
            have hx_n := (mem_trees i x).mp hx
            have hy_n := (mem_trees (a - i) y).mp hy
            refine ⟨⟨(mem_trees (a + 1) _).mpr (by simp [BinaryTree.numNodes]; omega),
              (mem_trees (a + 2) _).mpr (by simp [BinaryTree.numNodes]; omega)⟩, ?_, ?_⟩
            · intro heq; injection heq with _ h1; cases h1
            · have hstep : Below (.node () x (.node () y .nil)) (.node () x (.node () y .nil)) :=
                Relation.ReflTransGen.refl
              exact (isLinearInterval_root_step x y _ hstep).mpr (isLinearInterval_refl _)
          · obtain ⟨rfl, rfl⟩ := h
            dsimp only at hx hy hty hne hlin ⊢
            have hx_n := (mem_trees i x).mp hx
            have hy_n := (mem_trees (a - i) y).mp hy
            have hty_n := (mem_trees (a - i + 1) ty).mp hty
            refine ⟨⟨(mem_trees (a + 1) _).mpr (by simp [BinaryTree.numNodes]; omega),
              (mem_trees (a + 2) _).mpr (by simp [BinaryTree.numNodes]; omega)⟩, ?_, ?_⟩
            · intro heq
              injection heq with _ h1 _
              have : (BinaryTree.node () x y).numNodes = x.numNodes := by rw [h1]
              simp [BinaryTree.numNodes] at this; omega
            · have hstep : Below (ofSpine ([x] ++ [y])) (ofSpine ([x] ++ rightSpine ty)) :=
                below_ofSpine_append_right [x] [y] (rightSpine ty)
                  (by simpa [ofSpine, ofSpine_rightSpine] using hlin.1)
              have hlin' : IsLinearInterval (ofSpine ([x] ++ [y])) (ofSpine ([x] ++ rightSpine ty)) :=
                (isLinearInterval_ofSpine_append [x] [y] [x] (rightSpine ty)
                  Relation.ReflTransGen.refl (by simpa [ofSpine, ofSpine_rightSpine] using hlin.1)).mpr
                  (Or.inl ⟨rfl, by simpa [ofSpine, ofSpine_rightSpine] using hlin⟩)
              simp only [List.nil_append, List.cons_append, ofSpine, ofSpine_rightSpine] at hstep hlin'
              exact (isLinearInterval_root_step x y (.node () x ty) hstep).mpr hlin'
          · obtain ⟨rfl, rfl⟩ := h
            have hx_n := (mem_trees i x).mp hx
            have hy_n := (mem_trees (a - i) y).mp hy
            have htx_n := (mem_trees (i + 1) tx).mp htx
            refine ⟨⟨(mem_trees (a + 1) _).mpr (by simp [BinaryTree.numNodes]; omega),
              (mem_trees (a + 2) _).mpr ?_⟩, ?_, ?_⟩
            · rw [numNodes_ofSpine, weightSum_append, ← numNodes_ofSpine, ofSpine_rightSpine]
              simp [weightSum, BinaryTree.numNodes]; omega
            · intro heq
              have hlen := congr_arg (fun z => (rightSpine z).length) heq
              simp only [rightSpine, List.length_cons, List.length_nil, rightSpine_ofSpine,
                List.length_append, List.length_singleton] at hlen
              have htx_len : 1 ≤ (rightSpine tx).length := by
                cases tx with
                | nil => simp [BinaryTree.numNodes] at htx_n
                | node _ _ _ => simp [rightSpine]
              have : 2 ≤ (rightSpine tx).length := by
                have hlen_le := below_length_le hlin.1
                simp only [rightSpine] at hlen_le
                by_cases h1 : (rightSpine tx).length = 1
                · have htx_eq := below_eq_of_length_eq hlin.1 (by simp [rightSpine, h1])
                  exact absurd htx_eq hne
                · omega
              omega
            · have hstep : Below (ofSpine ([x] ++ [y])) (ofSpine (rightSpine tx ++ [y])) :=
                below_ofSpine_append_left [x] (rightSpine tx) [y]
                  (by simpa [ofSpine, ofSpine_rightSpine] using hlin.1)
              have hlin' : IsLinearInterval (ofSpine ([x] ++ [y])) (ofSpine (rightSpine tx ++ [y])) :=
                (isLinearInterval_ofSpine_append [x] [y] (rightSpine tx) [y]
                  (by simpa [ofSpine, ofSpine_rightSpine] using hlin.1) Relation.ReflTransGen.refl).mpr
                  (Or.inr ⟨rfl, by simpa [ofSpine, ofSpine_rightSpine] using hlin⟩)
              simp only [List.cons_append, ofSpine] at hstep hlin'
              exact (isLinearInterval_root_step x y (ofSpine (rightSpine tx ++ [y])) hstep).mpr hlin'
      rw [hpart, Finset.card_biUnion]
      · rw [M_nat_succ]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hd12 : Disjoint (P1 i) (P2 i) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [P1, P2, rootLin, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hp1 hp2
          rcases hp1 with ⟨⟨x1, y1⟩, _, rfl⟩
          rcases hp2 with ⟨⟨x2, y2, t2⟩, ⟨_, ⟨_, hne, _⟩⟩, h⟩
          dsimp only at h hne
          injection (Prod.mk.inj h).1 with _ _ hy
          injection (Prod.mk.inj h).2 with _ _ h2
          rw [← hy] at h2
          exact hne h2.symm
        have hd123 : Disjoint (P1 i ∪ P2 i) (P3 i) := by
          rw [Finset.disjoint_left]
          intro p hp12 hp3
          simp only [Finset.mem_union, P1, P2, P3, rootLin, Finset.mem_image, Finset.mem_product,
            Finset.mem_filter] at hp12 hp3
          rcases hp3 with ⟨⟨⟨x3, t3⟩, y3⟩, ⟨⟨_, hne3, hlin3⟩, _⟩, h3⟩
          rcases hp12 with ⟨⟨x1, y1⟩, _, h1⟩ | ⟨⟨x2, y2, t2⟩, _, h2⟩
          · have h1' := (Prod.mk.inj (h1.trans h3.symm))
            dsimp only at h1'
            have happ := ofSpine_inj (show ofSpine [x1, y1] = ofSpine (rightSpine t3 ++ [y3]) from h1'.2)
            have hlen3 : 2 ≤ (rightSpine t3).length := by
              have hlen_le := below_length_le hlin3.1
              simp only [rightSpine, List.length_singleton] at hlen_le
              by_cases hl : (rightSpine t3).length = 1
              · exact absurd (below_eq_of_length_eq hlin3.1 (by simp [rightSpine, hl])) hne3
              · omega
            have hlen := congr_arg List.length happ
            simp only [List.length_cons, List.length_nil, List.length_append,
              List.length_singleton] at hlen
            omega
          · have h2' := (Prod.mk.inj (h2.trans h3.symm))
            dsimp only at h2'
            injection h2'.1 with _ hx _
            subst hx
            have happ := ofSpine_inj (show ofSpine (x2 :: rightSpine t2) = ofSpine (rightSpine t3 ++ [y3]) by
              simpa [ofSpine, ofSpine_rightSpine] using h2'.2)
            have hwt3 : weightSum (rightSpine t3) = x2.numNodes + 1 := by
              rw [← numNodes_ofSpine, ofSpine_rightSpine, below_numNodes hlin3.1]
              simp [BinaryTree.numNodes]
            have hlen3 : 2 ≤ (rightSpine t3).length := by
              have hlen_le := below_length_le hlin3.1
              simp only [rightSpine, List.length_singleton] at hlen_le
              by_cases hl : (rightSpine t3).length = 1
              · exact absurd (below_eq_of_length_eq hlin3.1 (by simp [rightSpine, hl])) hne3
              · omega
            have hsplit_eq : [x2] ++ rightSpine t2 = rightSpine t3 ++ [y3] := by simpa using happ
            obtain ⟨hs1, _⟩ := append_eq_of_weightSum_eq hsplit_eq (by
              simp only [weightSum, List.map_singleton, List.sum_singleton]
              exact hwt3.symm)
            have := congr_arg List.length hs1
            simp only [List.length_singleton] at this
            omega
        rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
          hP1_card, hP2_card, hP3_card, card_trees, card_trees,
          ih i (by omega), ih (a - i) (by omega)]
        ring
      · intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        have get_left_num : ∀ (k : ℕ) (q : BinaryTree Unit × BinaryTree Unit),
            q ∈ (P1 k ∪ P2 k) ∪ P3 k →
              ∃ x y, q.1 = .node () x y ∧ x.numNodes = k := by
          intro k q hq
          simp only [Finset.mem_union, P1, P2, P3, rootLin, Finset.mem_image, Finset.mem_product,
            Finset.mem_filter] at hq
          rcases hq with (⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩ | ⟨⟨x, y, _⟩, ⟨hx, _⟩, rfl⟩) |
            ⟨⟨⟨x, _⟩, y⟩, ⟨⟨⟨hx, _⟩, _⟩, _⟩, rfl⟩
          · exact ⟨x, y, rfl, (mem_trees k x).mp hx⟩
          · exact ⟨x, y, rfl, (mem_trees k x).mp hx⟩
          · exact ⟨x, y, rfl, (mem_trees k x).mp hx⟩
        obtain ⟨x1, y1, hp1_eq, hx1⟩ := get_left_num i p hp1
        obtain ⟨x2, y2, hp2_eq, hx2⟩ := get_left_num j p hp2
        rw [hp1_eq] at hp2_eq
        injection hp2_eq with _ hx _
        have hx_n : x1.numNodes = x2.numNodes := congr_arg BinaryTree.numNodes hx
        omega

private lemma card_nonSingLin (n : ℕ) : (nonSingLin n).card = N_nat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hempty : nonSingLin 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨s, t⟩ hmem
        simp only [nonSingLin, Finset.mem_filter, Finset.mem_product] at hmem
        have hs : s = .nil := by
          have := (mem_trees 0 s).mp hmem.1.1
          cases s <;> simp_all [BinaryTree.numNodes]
        have ht : t = .nil := by
          have := (mem_trees 0 t).mp hmem.1.2
          cases t <;> simp_all [BinaryTree.numNodes]
        exact hmem.2.1 (by rw [hs, ht])
      rw [hempty, Finset.card_empty, N_nat]
    | succ n =>
      let Q1 (i : ℕ) := (trees i ×ˢ nonSingLin (n - i)).image
        fun lt => (BinaryTree.node () lt.1 lt.2.1, BinaryTree.node () lt.1 lt.2.2)
      have hQ1_card : ∀ i : ℕ, (Q1 i).card = (trees i).card * (nonSingLin (n - i)).card := by
        intro i
        rw [← Finset.card_product]
        refine Finset.card_image_of_injOn ?_
        rintro ⟨l1, r1, r1'⟩ _ ⟨l2, r2, r2'⟩ _ heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        injection h1 with _ hl hr1
        injection h2 with _ _ hr2
        exact Prod.ext hl (Prod.ext hr1 hr2)
      let Q2 (i : ℕ) := (rootLin i ×ˢ trees (n - i)).image
        fun tr => (BinaryTree.node () tr.1.1 tr.2, ofSpine (rightSpine tr.1.2 ++ rightSpine tr.2))
      have hQ2_card : ∀ i : ℕ, (Q2 i).card = (rootLin i).card * (trees (n - i)).card := by
        intro i
        rw [← Finset.card_product]
        refine Finset.card_image_of_injOn ?_
        rintro ⟨⟨l1, t1⟩, r1⟩ h1 ⟨⟨l2, t2⟩, r2⟩ h2 heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, rootLin,
          Finset.mem_filter, Finset.mem_product] at h1 h2
        have hfst := (Prod.mk.inj heq).1
        have hl : l1 = l2 := by injection hfst
        have hr : r1 = r2 := by injection hfst
        have happ := ofSpine_inj (Prod.mk.inj heq).2
        dsimp only at happ
        have hw1 : weightSum (rightSpine t1) = i + 1 := by
          rw [← numNodes_ofSpine, ofSpine_rightSpine]
          exact (mem_trees (i + 1) t1).mp h1.1.1.2
        have hw2 : weightSum (rightSpine t2) = i + 1 := by
          rw [← numNodes_ofSpine, ofSpine_rightSpine]
          exact (mem_trees (i + 1) t2).mp h2.1.1.2
        obtain ⟨ht, _⟩ := append_eq_of_weightSum_eq happ (by omega)
        have ht_eq : t1 = t2 := by
          rw [← ofSpine_rightSpine t1, ← ofSpine_rightSpine t2, ht]
        exact Prod.ext (Prod.ext hl ht_eq) hr
      have hpart : nonSingLin (n + 1) = (Finset.range (n + 1)).biUnion fun i => Q1 i ∪ Q2 i := by
        ext ⟨s, t⟩
        simp only [nonSingLin, rootLin, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_union, Q1, Q2, Finset.mem_image]
        constructor
        · rintro ⟨⟨hs_mem, ht_mem⟩, hne, hlin⟩
          have hs_num := (mem_trees (n + 1) s).mp hs_mem
          cases s with
          | nil => simp [BinaryTree.numNodes] at hs_num
          | node u l r =>
            cases u
            simp only [BinaryTree.numNodes] at hs_num
            have hl_mem : l ∈ trees l.numNodes := (mem_trees l.numNodes l).mpr rfl
            have hr_mem : r ∈ trees (n - l.numNodes) := (mem_trees (n - l.numNodes) r).mpr (by omega)
            have hstep_app : Below (ofSpine ([l] ++ rightSpine r)) t := by
              simpa [ofSpine, ofSpine_rightSpine] using hlin.1
            rw [below_ofSpine_append_iff] at hstep_app
            rcases hstep_app with ⟨ms1, ms2, hms1, hms2, rfl⟩
            have hlin_app : IsLinearInterval (ofSpine ([l] ++ rightSpine r)) (ofSpine (ms1 ++ ms2)) := by
              simpa [ofSpine, ofSpine_rightSpine] using hlin
            rw [isLinearInterval_ofSpine_append [l] (rightSpine r) ms1 ms2 hms1 hms2] at hlin_app
            refine ⟨l.numNodes, by omega, ?_⟩
            rcases hlin_app with ⟨rfl, hlin2⟩ | ⟨rfl, hlin1⟩
            · left
              have hr'_mem : ofSpine ms2 ∈ trees (n - l.numNodes) := by
                rw [mem_trees, below_numNodes hms2, ofSpine_rightSpine]
                omega
              have hne_r : r ≠ ofSpine ms2 := fun h => hne (by simp [ofSpine, h])
              refine ⟨(l, r, ofSpine ms2), ⟨hl_mem, ⟨⟨hr_mem, hr'_mem⟩, hne_r,
                by simpa [ofSpine_rightSpine] using hlin2⟩⟩, ?_⟩
              simp [ofSpine]
            · right
              have hms1_ne : ms1 ≠ [l] := by
                intro heq
                subst heq
                exact hne (by simp [ofSpine, ofSpine_rightSpine])
              have ht1_mem : ofSpine ms1 ∈ trees (l.numNodes + 1) := by
                rw [mem_trees, below_numNodes hms1]
                simp [ofSpine, BinaryTree.numNodes]
              refine ⟨((l, ofSpine ms1), r), ⟨⟨⟨hl_mem, ht1_mem⟩,
                fun h => hms1_ne (ofSpine_inj (by simpa [ofSpine] using h.symm)),
                by simpa [ofSpine] using hlin1⟩, hr_mem⟩, ?_⟩
              simp [ofSpine, rightSpine_ofSpine]
        · rintro ⟨i, hi, ⟨⟨l, r, r'⟩, ⟨hl, ⟨⟨hr, hr'⟩, hne_r, hlin_r⟩⟩, h⟩ |
              ⟨⟨⟨l, t1⟩, r⟩, ⟨⟨⟨hl, ht1⟩, hne1, hlin1⟩, hr⟩, h⟩⟩
          · obtain ⟨rfl, rfl⟩ := h
            have hl_n := (mem_trees i l).mp hl
            have hr_n := (mem_trees (n - i) r).mp hr
            have hr'_n := (mem_trees (n - i) r').mp hr'
            refine ⟨⟨(mem_trees (n + 1) _).mpr (by simp [BinaryTree.numNodes]; omega),
              (mem_trees (n + 1) _).mpr (by simp [BinaryTree.numNodes]; omega)⟩, ?_, ?_⟩
            · intro heq; injection heq with _ _ hr_eq; exact hne_r hr_eq
            · have hlin' : IsLinearInterval (ofSpine ([l] ++ rightSpine r))
                  (ofSpine ([l] ++ rightSpine r')) :=
                (isLinearInterval_ofSpine_append [l] (rightSpine r) [l] (rightSpine r')
                  Relation.ReflTransGen.refl
                  (by simpa [ofSpine_rightSpine] using hlin_r.1)).mpr
                  (Or.inl ⟨rfl, by simpa [ofSpine_rightSpine] using hlin_r⟩)
              simpa [ofSpine, ofSpine_rightSpine] using hlin'
          · obtain ⟨rfl, rfl⟩ := h
            have hl_n := (mem_trees i l).mp hl
            have ht1_n := (mem_trees (i + 1) t1).mp ht1
            have hr_n := (mem_trees (n - i) r).mp hr
            refine ⟨⟨(mem_trees (n + 1) _).mpr (by simp [BinaryTree.numNodes]; omega),
              (mem_trees (n + 1) _).mpr ?_⟩, ?_, ?_⟩
            · rw [numNodes_ofSpine, weightSum_append, ← numNodes_ofSpine, ← numNodes_ofSpine,
                ofSpine_rightSpine, ofSpine_rightSpine]
              simp [BinaryTree.numNodes]; omega
            · intro heq
              have hlen := congr_arg (fun z => (rightSpine z).length) heq
              simp only [rightSpine, List.length_cons, rightSpine_ofSpine, List.length_append] at hlen
              have hlen_le := below_length_le hlin1.1
              simp only [rightSpine] at hlen_le
              have : 2 ≤ (rightSpine t1).length := by
                by_cases h1 : (rightSpine t1).length = 1
                · exact absurd (below_eq_of_length_eq hlin1.1 (by simp [rightSpine, h1])) hne1
                · omega
              omega
            · have hlin' : IsLinearInterval (ofSpine ([l] ++ rightSpine r))
                  (ofSpine (rightSpine t1 ++ rightSpine r)) :=
                (isLinearInterval_ofSpine_append [l] (rightSpine r) (rightSpine t1) (rightSpine r)
                  (by simpa [ofSpine, ofSpine_rightSpine] using hlin1.1)
                  Relation.ReflTransGen.refl).mpr
                  (Or.inr ⟨rfl, by simpa [ofSpine, ofSpine_rightSpine] using hlin1⟩)
              simpa [ofSpine, ofSpine_rightSpine] using hlin'
      rw [hpart, Finset.card_biUnion]
      · rw [N_nat_succ]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hdisj : Disjoint (Q1 i) (Q2 i) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Q1, Q2, rootLin, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hp1 hp2
          rcases hp1 with ⟨⟨l1, r1, r1'⟩, ⟨hl1, _⟩, h1⟩
          rcases hp2 with ⟨⟨⟨l2, t2⟩, r2⟩, ⟨⟨⟨hl2, _⟩, hne2, hlin2⟩, _⟩, h2⟩
          have h' := h1.trans h2.symm
          dsimp only at h'
          injection (Prod.mk.inj h').1 with _ hl hr
          have hl1_n : l1.numNodes = i := (mem_trees i l1).mp hl1
          have hl2_n : l2.numNodes = i := (mem_trees i l2).mp hl2
          have happ := ofSpine_inj (show ofSpine (l1 :: rightSpine r1') = ofSpine (rightSpine t2 ++ rightSpine r2) by
            simpa [ofSpine, ofSpine_rightSpine] using (Prod.mk.inj h').2)
          have hwt2 : weightSum (rightSpine t2) = l1.numNodes + 1 := by
            rw [← numNodes_ofSpine, ofSpine_rightSpine, below_numNodes hlin2.1, hl]
            simp [BinaryTree.numNodes]
          have hsplit_eq : [l1] ++ rightSpine r1' = rightSpine t2 ++ rightSpine r2 := by simpa using happ
          obtain ⟨hs1, _⟩ := append_eq_of_weightSum_eq hsplit_eq (by
            simp only [weightSum, List.map_singleton, List.sum_singleton]
            exact hwt2.symm)
          have hlen_le := below_length_le hlin2.1
          simp only [rightSpine, List.length_singleton] at hlen_le
          have h2le : 2 ≤ (rightSpine t2).length := by
            by_cases h1' : (rightSpine t2).length = 1
            · exact absurd (below_eq_of_length_eq hlin2.1 (by simp [rightSpine, h1'])) hne2
            · omega
          have hlen_s := congr_arg List.length hs1
          simp only [List.length_singleton] at hlen_s
          omega
        rw [Finset.card_union_of_disjoint hdisj, hQ1_card, hQ2_card, card_trees, card_trees,
          card_rootLin, ih (n - i) (by omega)]
      · intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        have get_l_num : ∀ (k : ℕ) (q : BinaryTree Unit × BinaryTree Unit),
            q ∈ Q1 k ∪ Q2 k → ∃ l r, q.1 = .node () l r ∧ l.numNodes = k := by
          intro k q hq
          simp only [Finset.mem_union, Q1, Q2, rootLin, Finset.mem_image, Finset.mem_product,
            Finset.mem_filter] at hq
          rcases hq with ⟨⟨l, r, _⟩, ⟨hl, _⟩, rfl⟩ | ⟨⟨⟨l, _⟩, r⟩, ⟨⟨⟨hl, _⟩, _⟩, _⟩, rfl⟩
          · exact ⟨l, r, rfl, (mem_trees k l).mp hl⟩
          · exact ⟨l, r, rfl, (mem_trees k l).mp hl⟩
        obtain ⟨l1, r1, hq1, hl1⟩ := get_l_num i p hp1
        obtain ⟨l2, r2, hq2, hl2⟩ := get_l_num j p hp2
        rw [hq1] at hq2
        injection hq2 with _ hl _
        have hl_n : l1.numNodes = l2.numNodes := congr_arg BinaryTree.numNodes hl
        omega

end OMA.A344191Proof

open Classical OMA.S_oeis_a344191 OMA.A344191Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a344191.main := by
  intro n
  have hlin_eq : linearIntervals n =
      ↑((trees n ×ˢ trees n).filter fun p => IsLinearInterval p.1 p.2) := by
    ext ⟨s, t⟩
    simp only [linearIntervals, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, mem_trees]
    tauto
  have hpart : (trees n ×ˢ trees n).filter (fun p => IsLinearInterval p.1 p.2) =
      ((trees n).image fun t => (t, t)) ∪ nonSingLin n := by
    ext ⟨s, t⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image,
      nonSingLin]
    constructor
    · rintro ⟨⟨hs, ht⟩, hlin⟩
      by_cases hst : s = t
      · subst hst; left; exact ⟨s, hs, rfl⟩
      · right; exact ⟨⟨hs, ht⟩, hst, hlin⟩
    · rintro (⟨u, hu, h⟩ | ⟨⟨hs, ht⟩, _, hlin⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨⟨hu, hu⟩, isLinearInterval_refl u⟩
      · exact ⟨⟨hs, ht⟩, hlin⟩
  have hdisj : Disjoint ((trees n).image fun t => (t, t)) (nonSingLin n) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_image, nonSingLin, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨u, _, rfl⟩
    exact h2.2.1 rfl
  have hdiag : ((trees n).image fun t => (t, t)).card = (trees n).card := by
    refine Finset.card_image_of_injOn ?_
    intro x _ y _ h
    exact (Prod.mk.inj h).1
  rw [hlin_eq, Set.ncard_coe_finset, hpart, Finset.card_union_of_disjoint hdisj,
    hdiag, card_trees, card_nonSingLin]
  exact N_nat_formula n
