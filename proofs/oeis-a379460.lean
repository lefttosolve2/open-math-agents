import OMAStatements.S_oeis_a379460
import Mathlib

/-!
# Proof of OEIS A379460 conjecture: A(n, 0) = A006351(n + 1)

We prove `A379460 n 0 = a (n + 1)` for all `n : ℕ` using formal power series over `ℚ`.
Defining row generating functions `H n = ∑ k, A379460 n k * X^k` and the derivation
`D f = H 0 * (1 + X) * f'`, we show `B (n + 1) := D^[n + 1] X = (1 + X) * H n`,
so `constantCoeff (B (n + 1)) = A379460 n 0`. Applying `D^[n + 1]` via the Leibniz rule
to `(1 - X) * B 1 = 1 + X` and taking constant coefficients yields the defining recurrence
of `a` (A006351).
-/

namespace OMA.A379460Proof

open OMA.S_oeis_a379460 PowerSeries

private noncomputable def H (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (A379460 n k : ℚ)

private lemma coeff_H (n k : ℕ) : coeff k (H n) = (A379460 n k : ℚ) := by
  simp [H]

private lemma constantCoeff_H (n : ℕ) : constantCoeff (H n) = (A379460 n 0 : ℚ) := by
  simp [H]

private lemma one_sub_X_mul_H_zero : (1 - X) * H 0 = 1 := by
  ext k
  cases k with
  | zero =>
    simp [sub_mul, constantCoeff_H, A379460]
  | succ k =>
    simp [sub_mul, coeff_succ_X_mul, coeff_H, A379460]

private lemma one_sub_X_mul_H_succ (n : ℕ) :
    (1 - X) * H (n + 1) = derivative ℚ ((1 + X) * H n) := by
  ext k
  cases k with
  | zero =>
    simp [sub_mul, add_mul, constantCoeff_H, A379460]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, coeff_H]
    simp
    ring
  | succ k =>
    simp [sub_mul, add_mul, coeff_derivative, coeff_succ_X_mul, coeff_H, A379460]
    ring

private noncomputable def D (f : PowerSeries ℚ) : PowerSeries ℚ :=
  H 0 * (1 + X) * derivative ℚ f

private lemma D_zero : D 0 = 0 := by
  simp [D]

private lemma D_one : D 1 = 0 := by
  simp [D]

private lemma D_add (f g : PowerSeries ℚ) : D (f + g) = D f + D g := by
  simp [D, mul_add]

private lemma D_sub (f g : PowerSeries ℚ) : D (f - g) = D f - D g := by
  simp [D, mul_sub]

private lemma D_neg (f : PowerSeries ℚ) : D (-f) = -D f := by
  simp [D]

private lemma D_smul (c : ℚ) (f : PowerSeries ℚ) : D (c • f) = c • D f := by
  simp [D]

private lemma D_mul (f g : PowerSeries ℚ) : D (f * g) = D f * g + f * D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

private lemma D_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, D_add, ih]

private lemma D_iter_neg (n : ℕ) (f : PowerSeries ℚ) : D^[n] (-f) = -D^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, D_neg]

private lemma D_iter_mul (n : ℕ) (f g : PowerSeries ℚ) :
    D^[n] (f * g) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) • (D^[k] f * D^[n - k] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, D_sum]
    have hstep :
        ∑ k ∈ Finset.range (n + 1), D ((n.choose k : ℚ) • (D^[k] f * D^[n - k] g)) =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) • (D^[k + 1] f * D^[n - k] g)) +
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) • (D^[k] f * D^[n - k + 1] g)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [D_smul, D_mul, smul_add, ← Function.iterate_succ_apply' D k f,
          ← Function.iterate_succ_apply' D (n - k) g]
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid :
        (∑ k ∈ Finset.range n, (n.choose k : ℚ) • (D^[k + 1] f * D^[n - k] g)) +
        (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℚ) • (D^[k + 1] f * D^[n - (k + 1) + 1] g)) =
        ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℚ) • (D^[k + 1] f * D^[n - k] g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) + 1 = n - k := by omega
      rw [hsub, ← add_smul, ← Nat.cast_add, ← Nat.choose_succ_succ]
    have hrhs :
        ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℚ) • (D^[k] f * D^[n + 1 - k] g) =
        (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℚ) • (D^[k + 1] f * D^[n - k] g)) +
        ((n + 1).choose (n + 1) : ℚ) • (D^[n + 1] f * D^[0] g) +
        ((n + 1).choose 0 : ℚ) • (D^[0] f * D^[n + 1] g) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, Nat.sub_zero]
    rw [hrhs]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero] at hmid ⊢
    rw [← hmid]
    abel

private noncomputable def B (n : ℕ) : PowerSeries ℚ :=
  D^[n] X

private lemma B_succ (n : ℕ) : B (n + 1) = (1 + X) * H n := by
  induction n with
  | zero =>
    simp [B, D, mul_comm]
  | succ n ih =>
    change D^[n + 2] X = (1 + X) * H (n + 1)
    rw [Function.iterate_succ_apply']
    change D (B (n + 1)) = (1 + X) * H (n + 1)
    rw [ih, D, ← one_sub_X_mul_H_succ]
    have hmul : H 0 * (1 - X) = 1 := by
      rw [mul_comm]
      exact one_sub_X_mul_H_zero
    calc
      H 0 * (1 + X) * ((1 - X) * H (n + 1))
          = (H 0 * (1 - X)) * ((1 + X) * H (n + 1)) := by ring
      _ = 1 * ((1 + X) * H (n + 1)) := by rw [hmul]
      _ = (1 + X) * H (n + 1) := one_mul _

private lemma constantCoeff_B_succ (n : ℕ) :
    constantCoeff (B (n + 1)) = (A379460 n 0 : ℚ) := by
  rw [B_succ]
  simp [map_mul, map_add, constantCoeff_H]

private lemma one_sub_X_mul_B_one : (1 - X) * B 1 = 1 + X := by
  rw [B_succ]
  calc
    (1 - X) * ((1 + X) * H 0) = ((1 - X) * H 0) * (1 + X) := by ring
    _ = 1 * (1 + X) := by rw [one_sub_X_mul_H_zero]
    _ = 1 + X := one_mul _

private lemma D_iter_one_add_X (n : ℕ) : D^[n + 1] (1 + X) = B (n + 1) := by
  rw [Function.iterate_succ_apply, D_add, D_one, zero_add]
  rfl

private lemma D_iter_one_sub_X (n : ℕ) : D^[n + 1] (1 - X) = -B (n + 1) := by
  rw [Function.iterate_succ_apply, D_sub, D_one, zero_sub, D_iter_neg]
  rfl

private lemma D_iter_B_one (n : ℕ) : D^[n] (B 1) = B (n + 1) := by
  simp only [B, ← Function.iterate_add_apply]

private lemma constantCoeff_B_rec (n : ℕ) :
    constantCoeff (B (n + 2)) =
      constantCoeff (B (n + 1)) +
      ∑ k : Fin (n + 1),
        ((n + 1).choose (k.val + 1) : ℚ) *
          constantCoeff (B (k.val + 1)) *
          constantCoeff (B (n + 1 - k.val)) := by
  have h := congrArg (fun f => D^[n + 1] f) one_sub_X_mul_B_one
  rw [D_iter_mul, D_iter_one_add_X, Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.sub_zero, Function.iterate_zero_apply, one_smul,
    Nat.cast_one, D_iter_B_one] at h
  have hcc := congrArg constantCoeff h
  simp only [map_add, map_sum, map_mul, map_sub, map_one, constantCoeff_X, sub_zero, one_mul] at hcc
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
        constantCoeff (((n + 1).choose (k + 1) : ℚ) • (D^[k + 1] (1 - X) * B (n + 1 - (k + 1) + 1))) =
      -(∑ k : Fin (n + 1),
        ((n + 1).choose (k.val + 1) : ℚ) *
          constantCoeff (B (k.val + 1)) *
          constantCoeff (B (n + 1 - k.val))) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : n + 1 - (k.val + 1) + 1 = n + 1 - k.val := by omega
    rw [D_iter_one_sub_X, hsub]
    simp [map_mul, map_neg, smul_eq_mul]
    ring
  rw [hsum] at hcc
  linarith

private lemma constantCoeff_B_eq_a : ∀ m : ℕ, constantCoeff (B m) = (a m : ℚ) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      simp [B, a]
    | 1 =>
      rw [constantCoeff_B_succ]
      simp [A379460, a]
    | n + 2 =>
      rw [constantCoeff_B_rec]
      simp only [a, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      rw [ih (n + 1) (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih (k.val + 1) (by omega), ih (n + 1 - k.val) (by omega)]

theorem main_proof : ∀ n : ℕ, A379460 n 0 = a (n + 1) := by
  intro n
  have h : (A379460 n 0 : ℚ) = (a (n + 1) : ℚ) := by
    rw [← constantCoeff_B_succ, constantCoeff_B_eq_a]
  exact Nat.cast_injective h

end OMA.A379460Proof

open OMA.A379460Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a379460.main :=
  main_proof
