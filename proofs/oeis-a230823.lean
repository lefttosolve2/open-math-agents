import OMAStatements.S_oeis_a230823
import Mathlib

namespace OMA.A230823Proof

open OMA.S_oeis_a230823
open scoped BigOperators
open Finset PowerSeries

-- ============================================================
-- Piece 3: Scalar ballot / Catalan substitution identity
-- ============================================================

def ballotCoeff (m k : ℕ) : ℚ :=
  (if k ≤ m then (Nat.choose (2 * m) (m - k) : ℚ) else 0) -
    (if k + 1 ≤ m then (Nat.choose (2 * m) (m - k - 1) : ℚ) else 0)

noncomputable def catalanQ : PowerSeries ℚ :=
  PowerSeries.catalanSeries.map (algebraMap ℕ ℚ)

lemma catalanQ_eq : catalanQ = 1 + X * catalanQ ^ 2 := by
  have h : PowerSeries.catalanSeries ^ 2 * X + 1 = PowerSeries.catalanSeries :=
    PowerSeries.catalanSeries_sq_mul_X_add_one
  have hm := congrArg (PowerSeries.map (algebraMap ℕ ℚ)) h
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at hm
  change catalanQ ^ 2 * X + 1 = catalanQ at hm
  calc catalanQ = catalanQ ^ 2 * X + 1 := hm.symm
    _ = 1 + X * catalanQ ^ 2 := by ring

lemma constantCoeff_catalanQ : constantCoeff catalanQ = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, catalanQ, coeff_map, catalanSeries_coeff, catalan_zero]
  simp

lemma coeff_catalanQ (n : ℕ) : coeff n catalanQ = (catalan n : ℚ) := by
  simp [catalanQ]

lemma derivative_X_mul_catalanQ :
    d⁄dX ℚ (X * catalanQ) = PowerSeries.mk fun n => (Nat.centralBinom n : ℚ) := by
  ext n
  rw [coeff_derivative, coeff_mk, mul_comm X catalanQ, coeff_succ_mul_X, coeff_catalanQ]
  norm_cast
  rw [mul_comm, _root_.succ_mul_catalan_eq_centralBinom]

lemma one_sub_two_X_catalanQ_mul_central :
    (1 - 2 * X * catalanQ) * PowerSeries.mk (fun n => (Nat.centralBinom n : ℚ)) = 1 := by
  rw [← derivative_X_mul_catalanQ]
  have hc : d⁄dX ℚ catalanQ = catalanQ ^ 2 + 2 * X * catalanQ * d⁄dX ℚ catalanQ := by
    have h1 := congrArg (d⁄dX ℚ) catalanQ_eq
    simp only [map_add, derivative_one, zero_add, Derivation.leibniz, derivative_X,
      PowerSeries.derivative_pow] at h1
    ring_nf at h1 ⊢
    exact h1
  have hd : d⁄dX ℚ (X * catalanQ) = catalanQ + X * d⁄dX ℚ catalanQ := by
    simp [Derivation.leibniz, mul_comm]
  rw [hd]
  have h1 : (1 - 2 * X * catalanQ) * d⁄dX ℚ catalanQ = catalanQ ^ 2 := by
    linear_combination hc
  calc (1 - 2 * X * catalanQ) * (catalanQ + X * d⁄dX ℚ catalanQ)
      = catalanQ - 2 * X * catalanQ ^ 2 + X * ((1 - 2 * X * catalanQ) * d⁄dX ℚ catalanQ) := by ring
    _ = catalanQ - X * catalanQ ^ 2 := by rw [h1]; ring
    _ = 1 := by linear_combination catalanQ_eq

lemma one_sub_X_mul_inv : (1 - X : PowerSeries ℚ) * (1 - X : PowerSeries ℚ)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel (1 - X : PowerSeries ℚ) (by simp)

lemma subst_catalanQ_one_sub :
    (catalanQ.subst (X * (1 - X) : PowerSeries ℚ) : PowerSeries ℚ) =
      (1 - X : PowerSeries ℚ)⁻¹ := by
  have hs : HasSubst (X * (1 - X) : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  set D : PowerSeries ℚ := catalanQ.subst (X * (1 - X) : PowerSeries ℚ)
  set I : PowerSeries ℚ := (1 - X : PowerSeries ℚ)⁻¹
  have hI_mul : (1 - X : PowerSeries ℚ) * I = 1 := one_sub_X_mul_inv
  have hD_eq : D = 1 + X * (1 - X) * D ^ 2 := by
    have h := congrArg (PowerSeries.substAlgHom hs) catalanQ_eq
    simp only [map_add, map_one, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at h
    exact h
  have hI_eq : I = 1 + X * (1 - X) * I ^ 2 := by
    calc I = (1 - X) * I + X * I := by ring
      _ = 1 + X * I * ((1 - X) * I) := by rw [hI_mul, mul_one]
      _ = 1 + X * (1 - X) * I ^ 2 := by ring
  have hdiff : (D - I) * (1 - X * (1 - X) * (D + I)) = 0 := by
    linear_combination hD_eq - hI_eq
  have hunit : IsUnit (1 - X * (1 - X) * (D + I)) :=
    (PowerSeries.isUnit_iff_constantCoeff).mpr (by simp)
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hdiff)

lemma subst_central_one_sub :
    ((PowerSeries.mk fun n => (Nat.centralBinom n : ℚ)).subst
      (X * (1 - X) : PowerSeries ℚ) : PowerSeries ℚ) * (1 - 2 * X : PowerSeries ℚ) = 1 := by
  have hs : HasSubst (X * (1 - X) : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have h := congrArg (PowerSeries.substAlgHom hs) one_sub_two_X_catalanQ_mul_central
  simp only [map_mul, map_sub, map_one, map_ofNat, substAlgHom_X, coe_substAlgHom] at h
  rw [subst_catalanQ_one_sub] at h
  have hsimp : (1 - 2 * (X * (1 - X)) * (1 - X)⁻¹ : PowerSeries ℚ) = 1 - 2 * X := by
    linear_combination -2 * X * one_sub_X_mul_inv
  rw [hsimp] at h
  simpa [mul_comm] using h

lemma subst_choose_two_add (r : ℕ) :
    ((PowerSeries.mk fun m => (Nat.choose (2 * m + r) m : ℚ)).subst
      (X * (1 - X) : PowerSeries ℚ) : PowerSeries ℚ) *
      ((1 - X : PowerSeries ℚ) ^ r * (1 - 2 * X : PowerSeries ℚ)) = 1 := by
  have hs : HasSubst (X * (1 - X) : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  let f (k : ℕ) : PowerSeries ℚ :=
    (PowerSeries.mk fun m => (Nat.choose (2 * m + k) m : ℚ)).subst (X * (1 - X) : PowerSeries ℚ)
  change f r * ((1 - X) ^ r * (1 - 2 * X)) = 1
  have hf0 : f 0 * (1 - 2 * X) = 1 := by
    simpa [f, Nat.centralBinom_eq_two_mul_choose] using subst_central_one_sub
  have hf1 : f 1 * ((1 - X) * (1 - 2 * X)) = 1 := by
    have hrel : 2 * X * PowerSeries.mk (fun m => (Nat.choose (2 * m + 1) m : ℚ)) =
        PowerSeries.mk (fun m => (Nat.centralBinom m : ℚ)) - 1 := by
      ext n
      cases n with
      | zero => simp [Nat.centralBinom_zero]
      | succ n =>
        rw [map_sub, coeff_one, if_neg n.succ_ne_zero, sub_zero,
          show (2 : ℚ⟦X⟧) * X * PowerSeries.mk (fun m => (Nat.choose (2 * m + 1) m : ℚ)) =
            C (2 : ℚ) * (PowerSeries.mk (fun m => (Nat.choose (2 * m + 1) m : ℚ)) * X) by
            rw [map_ofNat]; ring,
          coeff_C_mul, coeff_succ_mul_X, coeff_mk, coeff_mk, Nat.centralBinom_eq_two_mul_choose]
        norm_cast
        have hch : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
            (2 * n + 2) * Nat.choose (2 * n + 1) n := by
          have h0 := Nat.choose_mul_succ_eq (2 * n + 1) n
          have h1 := Nat.choose_succ_right_eq (2 * n + 2) n
          rw [show 2 * n + 2 - n = n + 2 by omega] at h1
          rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, show 2 * n + 2 - n = n + 2 by omega] at h0
          rw [show 2 * (n + 1) = 2 * n + 2 by ring]
          calc (n + 1) * Nat.choose (2 * n + 2) (n + 1)
              = Nat.choose (2 * n + 2) (n + 1) * (n + 1) := mul_comm _ _
            _ = Nat.choose (2 * n + 2) n * (n + 2) := h1
            _ = Nat.choose (2 * n + 1) n * (2 * n + 2) := h0.symm
            _ = (2 * n + 2) * Nat.choose (2 * n + 1) n := mul_comm _ _
        have h1 : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
            (n + 1) * (2 * Nat.choose (2 * n + 1) n) := by
          rw [hch]; ring
        exact (Nat.mul_left_cancel (Nat.succ_pos n) h1).symm
    have hsub := congrArg (PowerSeries.substAlgHom hs) hrel
    simp only [map_mul, map_ofNat, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hsub
    change 2 * (X * (1 - X)) * f 1 = f 0 - 1 at hsub
    have h2 : 2 * X * (f 1 * ((1 - X) * (1 - 2 * X))) = (f 0 - 1) * (1 - 2 * X) := by
      linear_combination (1 - 2 * X) * hsub
    have h3 : (f 0 - 1) * (1 - 2 * X) = 2 * X := by
      linear_combination hf0
    rw [h3] at h2
    have hX : (2 * X : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have := congrArg (coeff 1) hz
      rw [show (2 : ℚ⟦X⟧) * X = C 2 * X by rw [map_ofNat]] at this
      simp at this
    exact mul_left_cancel₀ hX (by rw [h2, mul_one])
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | _ | r
    · simpa using hf0
    · simpa using hf1
    · have hrec : PowerSeries.mk (fun m => (Nat.choose (2 * m + (r + 1)) m : ℚ)) =
          PowerSeries.mk (fun m => (Nat.choose (2 * m + r) m : ℚ)) +
            X * PowerSeries.mk (fun m => (Nat.choose (2 * m + (r + 2)) m : ℚ)) := by
        ext m
        cases m with
        | zero => simp
        | succ m =>
          rw [map_add, mul_comm X _, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_mk]
          norm_cast
          rw [show 2 * (m + 1) + (r + 1) = (2 * m + r + 2) + 1 by ring,
              show 2 * (m + 1) + r = 2 * m + r + 2 by ring,
              show 2 * m + (r + 2) = 2 * m + r + 2 by ring,
              Nat.choose_succ_succ (2 * m + r + 2) m, add_comm]
      have hsub := congrArg (PowerSeries.substAlgHom hs) hrec
      simp only [map_add, map_mul, substAlgHom_X, coe_substAlgHom] at hsub
      change f (r + 1) = f r + X * (1 - X) * f (r + 2) at hsub
      have ihr := ih r (by omega)
      have ihr1 := ih (r + 1) (by omega)
      have hmul : X * (1 - X) * (f (r + 2) * ((1 - X) ^ (r + 2) * (1 - 2 * X))) =
          X * (1 - X) := by
        calc X * (1 - X) * (f (r + 2) * ((1 - X) ^ (r + 2) * (1 - 2 * X)))
            = (X * (1 - X) * f (r + 2)) * ((1 - X) ^ (r + 2) * (1 - 2 * X)) := by ring
          _ = (f (r + 1) - f r) * ((1 - X) ^ (r + 2) * (1 - 2 * X)) := by
              rw [show X * (1 - X) * f (r + 2) = f (r + 1) - f r by linear_combination -hsub]
          _ = (1 - X) * (f (r + 1) * ((1 - X) ^ (r + 1) * (1 - 2 * X))) -
                (1 - X) ^ 2 * (f r * ((1 - X) ^ r * (1 - 2 * X))) := by ring
          _ = (1 - X) * 1 - (1 - X) ^ 2 * 1 := by rw [ihr1, ihr]
          _ = X * (1 - X) := by ring
      have hs_ne : (X * (1 - X) : PowerSeries ℚ) ≠ 0 := by
        intro hz
        have := congrArg (coeff 1) hz
        simp [sub_eq_add_neg] at this
      exact mul_left_cancel₀ hs_ne (by simpa using hmul)

lemma ballot_subst_mul_one_sub_pow (k : ℕ) :
    ((PowerSeries.mk fun m => ballotCoeff m k).subst (X * (1 - X) : PowerSeries ℚ) :
      PowerSeries ℚ) * (1 - X : PowerSeries ℚ) ^ (k + 1) = X ^ k := by
  have hs : HasSubst (X * (1 - X) : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hdecomp : (PowerSeries.mk fun m => ballotCoeff m k) =
      X ^ k * PowerSeries.mk (fun j => (Nat.choose (2 * j + 2 * k) j : ℚ)) -
        X ^ (k + 1) * PowerSeries.mk (fun j => (Nat.choose (2 * j + (2 * k + 2)) j : ℚ)) := by
    ext m
    simp only [map_sub, coeff_mk, coeff_X_pow_mul']
    by_cases h1 : k ≤ m
    · by_cases h2 : k + 1 ≤ m
      · rw [if_pos h1, if_pos h2]
        simp only [ballotCoeff, h1, h2, ↓reduceIte]
        have he1 : 2 * (m - k) + 2 * k = 2 * m := by omega
        have he2 : 2 * (m - (k + 1)) + (2 * k + 2) = 2 * m := by omega
        have he3 : m - (k + 1) = m - k - 1 := by omega
        rw [he1, he2, he3]
      · have hm : m = k := by omega
        subst hm
        simp [ballotCoeff]
    · rw [if_neg h1, if_neg (by omega)]
      simp [ballotCoeff, h1, show ¬(k + 1 ≤ m) by omega]
  have hsub := congrArg (PowerSeries.substAlgHom hs) hdecomp
  simp only [map_sub, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at hsub
  have h1 := subst_choose_two_add (2 * k)
  have h2 := subst_choose_two_add (2 * k + 2)
  set A : PowerSeries ℚ :=
    (PowerSeries.mk fun j => (Nat.choose (2 * j + 2 * k) j : ℚ)).subst (X * (1 - X) : PowerSeries ℚ)
  set B : PowerSeries ℚ :=
    (PowerSeries.mk fun j => (Nat.choose (2 * j + (2 * k + 2)) j : ℚ)).subst
      (X * (1 - X) : PowerSeries ℚ)
  have hm : ((X * (1 - X)) ^ k * A - (X * (1 - X)) ^ (k + 1) * B) *
      (1 - X) ^ (k + 1) * (1 - 2 * X) = X ^ k * (1 - 2 * X) := by
    rw [mul_pow, mul_pow]
    calc (X ^ k * (1 - X) ^ k * A - X ^ (k + 1) * (1 - X) ^ (k + 1) * B) *
          (1 - X) ^ (k + 1) * (1 - 2 * X)
        = X ^ k * (1 - X) * (A * ((1 - X) ^ (2 * k) * (1 - 2 * X))) -
            X ^ (k + 1) * (B * ((1 - X) ^ (2 * k + 2) * (1 - 2 * X))) := by ring
      _ = X ^ k * (1 - X) * 1 - X ^ (k + 1) * 1 := by rw [h1, h2]
      _ = X ^ k * (1 - 2 * X) := by ring
  rw [hsub]
  have hne : (1 - 2 * X : PowerSeries ℚ) ≠ 0 := by
    intro hz
    have := congrArg constantCoeff hz
    simp at this
  exact mul_right_cancel₀ hne hm

lemma ballot_subst_general {R : Type*} [CommRing R] [Algebra ℚ R] {g : PowerSeries R}
    (hg : constantCoeff g = 0) (k : ℕ) :
    ((PowerSeries.mk fun m => ballotCoeff m k).subst (g * (1 - g)) : PowerSeries R) *
      (1 - g) ^ (k + 1) = g ^ k := by
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have hs : HasSubst (X * (1 - X) : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have h := congrArg (PowerSeries.substAlgHom (R := ℚ) (S := R) (τ := Unit) hgs)
    (ballot_subst_mul_one_sub_pow k)
  simp only [map_mul, map_pow, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h
  rw [subst_comp_subst_apply hs hgs] at h
  have hsub : (PowerSeries.subst (R := ℚ) (S := R) (τ := Unit) g (X * (1 - X) : PowerSeries ℚ) :
      PowerSeries R) = g * (1 - g) := by
    have h1 := map_mul (PowerSeries.substAlgHom (R := ℚ) (S := R) (τ := Unit) hgs)
      (X : PowerSeries ℚ) (1 - X : PowerSeries ℚ)
    simp only [map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h1
    exact h1
  rw [hsub] at h
  exact h

-- ============================================================
-- Piece 4: Wd(n+1, 1)⁻¹ via q-binomial U_M r
-- ============================================================


lemma constantCoeff_Wd (d k : ℕ) : constantCoeff (Wd d k) = 1 := by
  induction d generalizing k with
  | zero => simp [Wd]
  | succ d ih =>
    simp only [Wd, map_sub, map_one, map_mul, map_sum, map_pow, constantCoeff_X]
    have hs : (∑ x ∈ Icc 1 k, (0 : ℚ) ^ x) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : i ≠ 0 := by simp only [mem_Icc] at hi; omega
      simp [zero_pow hi1]
    rw [hs, zero_mul, sub_zero]

noncomputable def qbin : ℕ → ℕ → Polynomial ℚ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Polynomial.X ^ (k + 1) * qbin n (k + 1) + qbin n k

@[simp] lemma qbin_zero_right (n : ℕ) : qbin n 0 = 1 := by cases n <;> rfl
@[simp] lemma qbin_zero_succ (k : ℕ) : qbin 0 (k + 1) = 0 := rfl

lemma qbin_eq_zero_of_lt {n k : ℕ} (h : n < k) : qbin n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [qbin, @ih (k + 1) (by omega), @ih k (by omega)]

lemma qbin_self (n : ℕ) : qbin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qbin, qbin_eq_zero_of_lt (by omega : n < n + 1), ih]

lemma qbin_pascal_alt (n k : ℕ) (hk : k ≤ n) :
    qbin (n + 1) (k + 1) = qbin n (k + 1) + Polynomial.X ^ (n - k) * qbin n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp [qbin]
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [qbin_self, qbin_eq_zero_of_lt (by omega : n + 1 < n + 2)]
    · cases k with
      | zero =>
        have ih0 := ih 0 (Nat.zero_le n)
        simp only [Nat.sub_zero, qbin_zero_right, mul_one] at ih0 ⊢
        calc qbin (n + 2) 1
            = Polynomial.X ^ 1 * qbin (n + 1) 1 + qbin (n + 1) 0 := rfl
          _ = Polynomial.X ^ 1 * (qbin n 1 + Polynomial.X ^ n) + 1 := by
              rw [qbin_zero_right, ih0]
          _ = (Polynomial.X ^ 1 * qbin n 1 + qbin n 0) + Polynomial.X ^ (n + 1) := by
              rw [qbin_zero_right]; ring
          _ = qbin (n + 1) 1 + Polynomial.X ^ (n + 1) := rfl
      | succ k =>
        have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := by omega
        have ih1 := ih (k + 1) hk1
        have ih0 := ih k hk0
        calc qbin (n + 2) (k + 2)
            = Polynomial.X ^ (k + 2) * qbin (n + 1) (k + 2) + qbin (n + 1) (k + 1) := rfl
          _ = Polynomial.X ^ (k + 2) * (qbin n (k + 2) + Polynomial.X ^ (n - (k + 1)) * qbin n (k + 1)) +
                (qbin n (k + 1) + Polynomial.X ^ (n - k) * qbin n k) := by rw [ih1, ih0]
          _ = (Polynomial.X ^ (k + 2) * qbin n (k + 2) + qbin n (k + 1)) +
                Polynomial.X ^ (n + 1 - (k + 1)) * (Polynomial.X ^ (k + 1) * qbin n (k + 1) + qbin n k) := by
              have h1 : (Polynomial.X : Polynomial ℚ) ^ (k + 2) * Polynomial.X ^ (n - (k + 1)) =
                  Polynomial.X ^ (n + 1 - (k + 1)) * Polynomial.X ^ (k + 1) := by
                rw [← pow_add, ← pow_add]
                congr 1
                omega
              have h2 : n + 1 - (k + 1) = n - k := by omega
              rw [h2] at h1 ⊢
              linear_combination (qbin n (k + 1)) * h1
          _ = qbin (n + 1) (k + 2) + Polynomial.X ^ (n + 1 - (k + 1)) * qbin (n + 1) (k + 1) := rfl

lemma qbin_ratio (n k : ℕ) (hk : k ≤ n) :
    (1 - Polynomial.X ^ (n + 1 - k)) * qbin (n + 1) k =
      (1 - Polynomial.X ^ (n + 1)) * qbin n k := by
  cases k with
  | zero => simp
  | succ k =>
    have hdef : qbin (n + 1) (k + 1) =
        Polynomial.X ^ (k + 1) * qbin n (k + 1) + qbin n k := rfl
    have halt := qbin_pascal_alt n k (by omega)
    have hexp : (Polynomial.X : Polynomial ℚ) ^ (n + 1 - (k + 1)) * Polynomial.X ^ (k + 1) =
        Polynomial.X ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    have hsub : n - k = n + 1 - (k + 1) := by omega
    rw [hsub] at halt
    linear_combination halt - Polynomial.X ^ (n + 1 - (k + 1)) * hdef - (qbin n (k + 1)) * hexp

noncomputable def zSer : PowerSeries ℚ := X * (1 - X : PowerSeries ℚ)⁻¹

lemma constantCoeff_zSer : constantCoeff zSer = 0 := by simp [zSer]

lemma X_dvd_zSer : X ∣ zSer := ⟨(1 - X)⁻¹, rfl⟩

noncomputable def uSer : PowerSeries ℚ :=
  (catalanQ - 1).subst zSer

lemma uSer_constantCoeff : constantCoeff uSer = 0 := by
  rw [uSer]
  exact constantCoeff_subst_eq_zero constantCoeff_zSer _ (by simp [constantCoeff_catalanQ])

lemma uSer_eq : uSer = zSer * (1 + uSer) ^ 2 := by
  have hQmul : catalanQ - 1 = X * (1 + (catalanQ - 1)) ^ 2 := by
    have h := catalanQ_eq
    linear_combination h
  have hz : HasSubst zSer := HasSubst.of_constantCoeff_zero' constantCoeff_zSer
  have h2 := congrArg (PowerSeries.substAlgHom hz) hQmul
  simp only [map_sub, map_mul, map_pow, map_add, map_one, substAlgHom_X, coe_substAlgHom] at h2
  rw [uSer, subst_sub hz, show (1 : PowerSeries ℚ) = C 1 from rfl, subst_C]
  exact h2

lemma X_dvd_uSer : X ∣ uSer := by
  rw [PowerSeries.X_dvd_iff, uSer_constantCoeff]

noncomputable def UPoly (M r : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range (M + 1), (-1) ^ k * X ^ (k * (k + 1) / 2) *
    ((qbin (k + r - 1) k : Polynomial ℚ) : PowerSeries ℚ) * uSer ^ k

lemma UPoly_zero (M : ℕ) : UPoly M 0 = 1 := by
  rw [UPoly, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    have hlt : k + 0 - 1 < k := by omega
    rw [qbin_eq_zero_of_lt hlt]
    simp
  · simp

lemma constantCoeff_UPoly (M r : ℕ) : constantCoeff (UPoly M r) = 1 := by
  rw [UPoly, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [uSer_constantCoeff, hk]
  · simp

lemma sum_Icc_X_eq (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, (X : PowerSeries ℚ) ^ i) = (1 - X ^ k) * zSer := by
  have h : (∑ i ∈ Finset.Icc 1 k, (X : PowerSeries ℚ) ^ i) * (1 - X) = X * (1 - X ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), add_mul, ih]
      ring
  calc (∑ i ∈ Finset.Icc 1 k, (X : PowerSeries ℚ) ^ i)
      = ((∑ i ∈ Finset.Icc 1 k, (X : PowerSeries ℚ) ^ i) * (1 - X)) * (1 - X)⁻¹ := by
        rw [mul_assoc, one_sub_X_mul_inv, mul_one]
    _ = (1 - X ^ k) * (X * (1 - X)⁻¹) := by rw [h]; ring
    _ = (1 - X ^ k) * zSer := rfl

lemma UPoly_recurrence (M r : ℕ) (hr : 1 ≤ r) :
    X ^ (M + 1) ∣
      UPoly M (r - 1) - ((1 + uSer) * UPoly M r - (1 - X ^ r) * uSer * UPoly M (r + 1)) := by
  have hdvd : X ^ (M + 1) ∣ uSer ^ (M + 1) := pow_dvd_pow_of_dvd X_dvd_uSer (M + 1)
  set c := fun k s => (-1 : PowerSeries ℚ) ^ k * X ^ (k * (k + 1) / 2) *
    ((qbin (k + s - 1) k : Polynomial ℚ) : PowerSeries ℚ)
  have hcoeff0 : c 0 (r - 1) = c 0 r := by simp [c]
  have hcoeff : ∀ k : ℕ,
      c (k + 1) (r - 1) - c (k + 1) r =
        c k r - (1 - X ^ r) * c k (r + 1) := by
    intro k
    simp only [c]
    have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [show k + 1 + 1 = k + 2 by rfl, this, Nat.add_mul_div_left _ _ (by omega)]
    have hl1 : qbin (k + r) (k + 1) - qbin (k + r - 1) (k + 1) =
        Polynomial.X ^ (r - 1) * qbin (k + r - 1) k := by
      have hp := qbin_pascal_alt (k + r - 1) k (by omega)
      rw [show k + r - 1 + 1 = k + r by omega, show k + r - 1 - k = r - 1 by omega] at hp
      linear_combination hp
    have hl2 : (1 - Polynomial.X ^ r) * qbin (k + r) k =
        (1 - Polynomial.X ^ (k + r)) * qbin (k + r - 1) k := by
      have hrat := qbin_ratio (k + r - 1) k (by omega)
      rw [show k + r - 1 + 1 = k + r by omega, show k + r - k = r by omega] at hrat
      exact hrat
    have hl1' : ((qbin (k + r) (k + 1) : Polynomial ℚ) : PowerSeries ℚ) -
        ((qbin (k + r - 1) (k + 1) : Polynomial ℚ) : PowerSeries ℚ) =
        (X : PowerSeries ℚ) ^ (r - 1) * ((qbin (k + r - 1) k : Polynomial ℚ) : PowerSeries ℚ) := by
      have h := congrArg Polynomial.coeToPowerSeries.ringHom hl1
      simpa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using h
    have hl2' : (1 - (X : PowerSeries ℚ) ^ r) * ((qbin (k + r) k : Polynomial ℚ) : PowerSeries ℚ) =
        (1 - (X : PowerSeries ℚ) ^ (k + r)) * ((qbin (k + r - 1) k : Polynomial ℚ) : PowerSeries ℚ) := by
      have h := congrArg Polynomial.coeToPowerSeries.ringHom hl2
      simpa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using h
    have hr1 : k + 1 + (r - 1) - 1 = k + r - 1 := by omega
    have hr2 : k + 1 + r - 1 = k + r := by omega
    have hr4 : k + (r + 1) - 1 = k + r := by omega
    rw [hr1, hr2, hr4, htri]
    have hpow : (X : PowerSeries ℚ) ^ (k * (k + 1) / 2 + (k + 1)) =
        X ^ (k * (k + 1) / 2) * X ^ (k + 1) := pow_add _ _ _
    have hpow2 : (X : PowerSeries ℚ) ^ (k + 1) * X ^ (r - 1) = X ^ (k + r) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, pow_succ']
    generalize ((qbin (k + r - 1) (k + 1) : Polynomial ℚ) : PowerSeries ℚ) = A at hl1' ⊢
    generalize ((qbin (k + r) (k + 1) : Polynomial ℚ) : PowerSeries ℚ) = B at hl1' ⊢
    generalize ((qbin (k + r - 1) k : Polynomial ℚ) : PowerSeries ℚ) = Cq at hl1' hl2' ⊢
    generalize ((qbin (k + r) k : Polynomial ℚ) : PowerSeries ℚ) = D at hl2' ⊢
    linear_combination ((-1 : PowerSeries ℚ) ^ k * X ^ (k * (k + 1) / 2)) *
      (X ^ (k + 1) * hl1' + hl2' + Cq * hpow2)
  have hsum : UPoly M (r - 1) - ((1 + uSer) * UPoly M r - (1 - X ^ r) * uSer * UPoly M (r + 1)) =
      -(c M r - (1 - X ^ r) * c M (r + 1)) * uSer ^ (M + 1) := by
    have hU : ∀ s, UPoly M s = ∑ k ∈ range (M + 1), c k s * uSer ^ k := fun _ => rfl
    rw [hU (r - 1), hU r, hU (r + 1)]
    have h0 : ∑ k ∈ range (M + 1), (c k (r - 1) - c k r) * uSer ^ k =
        ∑ k ∈ range M, (c (k + 1) (r - 1) - c (k + 1) r) * uSer ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [hcoeff0]
    have h1 : (1 + uSer) * ∑ k ∈ range (M + 1), c k r * uSer ^ k =
        (∑ k ∈ range (M + 1), c k r * uSer ^ k) +
          ∑ k ∈ range (M + 1), c k r * uSer ^ (k + 1) := by
      rw [add_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c]
      rw [pow_succ']
      ring
    have h2 : (1 - X ^ r) * uSer * ∑ k ∈ range (M + 1), c k (r + 1) * uSer ^ k =
        ∑ k ∈ range (M + 1), ((1 - X ^ r) * c k (r + 1)) * uSer ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']; ring
    rw [h1, h2]
    have h3 : (∑ k ∈ range (M + 1), c k r * uSer ^ k + ∑ k ∈ range (M + 1), c k r * uSer ^ (k + 1)) -
          ∑ k ∈ range (M + 1), (1 - X ^ r) * c k (r + 1) * uSer ^ (k + 1) =
        ∑ k ∈ range (M + 1), c k r * uSer ^ k +
          ∑ k ∈ range (M + 1), (c k r - (1 - X ^ r) * c k (r + 1)) * uSer ^ (k + 1) := by
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h3, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    rw [h0, Finset.sum_range_succ]
    have hcongr : ∑ k ∈ range M, (c (k + 1) (r - 1) - c (k + 1) r) * uSer ^ (k + 1) =
        ∑ k ∈ range M, (c k r - (1 - X ^ r) * c k (r + 1)) * uSer ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [hcoeff k]
    rw [hcongr]
    ring
  rw [hsum]
  exact dvd_mul_of_dvd_right hdvd _

lemma Wd_invariant (M d k : ℕ) (hd : d ≤ M) (hk : 1 ≤ k) :
    X ^ (d + 1) ∣ Wd d k * ((1 + uSer) * UPoly M k) - UPoly M (k - 1) := by
  induction d generalizing k with
  | zero =>
    rw [pow_one, PowerSeries.X_dvd_iff, Wd, one_mul, map_sub, map_mul, map_add, map_one,
      uSer_constantCoeff, constantCoeff_UPoly, constantCoeff_UPoly]
    ring
  | succ d ih =>
    have ih' := ih (k + 1) (by omega) (by omega)
    have hrec := UPoly_recurrence M k hk
    have hrec' : X ^ (d + 2) ∣
        UPoly M (k - 1) - ((1 + uSer) * UPoly M k - (1 - X ^ k) * uSer * UPoly M (k + 1)) :=
      dvd_trans (pow_dvd_pow X (by omega)) hrec
    have hWdMul : Wd d (k + 1) * (Wd d (k + 1))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_Wd]; exact one_ne_zero)
    have hWdMul' : (Wd d (k + 1))⁻¹ * Wd d (k + 1) = 1 := by rw [mul_comm, hWdMul]
    have h1puMul : (1 + uSer) * (1 + uSer)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [uSer_constantCoeff])
    have hzu : zSer * (1 + uSer) = uSer * (1 + uSer)⁻¹ := by
      calc zSer * (1 + uSer) = zSer * (1 + uSer) * ((1 + uSer) * (1 + uSer)⁻¹) := by
            rw [h1puMul, mul_one]
        _ = (zSer * (1 + uSer) ^ 2) * (1 + uSer)⁻¹ := by ring
        _ = uSer * (1 + uSer)⁻¹ := by rw [← uSer_eq]
    have hprod : Wd d (k + 1) * (Wd (d + 1) k * ((1 + uSer) * UPoly M k) - UPoly M (k - 1)) =
        (1 - X ^ k) * uSer * (1 + uSer)⁻¹ *
          (Wd d (k + 1) * ((1 + uSer) * UPoly M (k + 1)) - UPoly M k) +
        Wd d (k + 1) *
          ((1 + uSer) * UPoly M k - (1 - X ^ k) * uSer * UPoly M (k + 1) - UPoly M (k - 1)) := by
      have hz : (∑ i ∈ Finset.Icc 1 k, (X : PowerSeries ℚ) ^ i) = (1 - X ^ k) * zSer :=
        sum_Icc_X_eq k
      rw [Wd, hz]
      calc Wd d (k + 1) * ((1 - (1 - X ^ k) * zSer * (Wd d (k + 1))⁻¹) *
            ((1 + uSer) * UPoly M k) - UPoly M (k - 1))
          = Wd d (k + 1) * ((1 + uSer) * UPoly M k - UPoly M (k - 1)) -
              (Wd d (k + 1) * (Wd d (k + 1))⁻¹) * (1 - X ^ k) * (zSer * (1 + uSer)) * UPoly M k := by
            ring
        _ = Wd d (k + 1) * ((1 + uSer) * UPoly M k - UPoly M (k - 1)) -
              (1 - X ^ k) * (uSer * (1 + uSer)⁻¹) * UPoly M k := by
            rw [hWdMul, one_mul, hzu]
        _ = (1 - X ^ k) * uSer * (1 + uSer)⁻¹ *
              (Wd d (k + 1) * ((1 + uSer) * UPoly M (k + 1)) - UPoly M k) +
            Wd d (k + 1) *
              ((1 + uSer) * UPoly M k - (1 - X ^ k) * uSer * UPoly M (k + 1) - UPoly M (k - 1)) := by
            have h1pu : (1 + uSer)⁻¹ * (1 + uSer) = 1 := by rw [mul_comm, h1puMul]
            calc Wd d (k + 1) * ((1 + uSer) * UPoly M k - UPoly M (k - 1)) -
                  (1 - X ^ k) * (uSer * (1 + uSer)⁻¹) * UPoly M k
                = (1 - X ^ k) * uSer * ((1 + uSer)⁻¹ * (1 + uSer)) * Wd d (k + 1) * UPoly M (k + 1) -
                    (1 - X ^ k) * uSer * Wd d (k + 1) * UPoly M (k + 1) +
                    Wd d (k + 1) * ((1 + uSer) * UPoly M k - UPoly M (k - 1)) -
                    (1 - X ^ k) * (uSer * (1 + uSer)⁻¹) * UPoly M k := by
                  rw [h1pu]; ring
              _ = (1 - X ^ k) * uSer * (1 + uSer)⁻¹ *
                    (Wd d (k + 1) * ((1 + uSer) * UPoly M (k + 1)) - UPoly M k) +
                  Wd d (k + 1) *
                    ((1 + uSer) * UPoly M k - (1 - X ^ k) * uSer * UPoly M (k + 1) - UPoly M (k - 1)) := by
                  ring
    have hdvd1 : X ^ (d + 2) ∣ (1 - X ^ k) * uSer * (1 + uSer)⁻¹ *
        (Wd d (k + 1) * ((1 + uSer) * UPoly M (k + 1)) - UPoly M k) := by
      rw [show X ^ (d + 2) = X * X ^ (d + 1) by ring]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right X_dvd_uSer _) _) ih'
    have hdvd2 : X ^ (d + 2) ∣ Wd d (k + 1) *
        ((1 + uSer) * UPoly M k - (1 - X ^ k) * uSer * UPoly M (k + 1) - UPoly M (k - 1)) := by
      have hneg := dvd_neg.mpr hrec'
      rw [show -(UPoly M (k - 1) - ((1 + uSer) * UPoly M k - (1 - X ^ k) * uSer * UPoly M (k + 1))) =
          (1 + uSer) * UPoly M k - (1 - X ^ k) * uSer * UPoly M (k + 1) - UPoly M (k - 1) by ring] at hneg
      exact dvd_mul_of_dvd_right hneg _
    have hdvdProd : X ^ (d + 2) ∣
        Wd d (k + 1) * (Wd (d + 1) k * ((1 + uSer) * UPoly M k) - UPoly M (k - 1)) := by
      rw [hprod]
      exact dvd_add hdvd1 hdvd2
    calc X ^ (d + 2) ∣ (Wd d (k + 1))⁻¹ *
          (Wd d (k + 1) * (Wd (d + 1) k * ((1 + uSer) * UPoly M k) - UPoly M (k - 1))) :=
        dvd_mul_of_dvd_right hdvdProd _
      _ = Wd (d + 1) k * ((1 + uSer) * UPoly M k) - UPoly M (k - 1) := by
        rw [← mul_assoc, hWdMul', one_mul]

lemma coeff_Wd_inv_eq_TR (n : ℕ) :
    coeff n ((Wd (n + 1) 1)⁻¹) =
      coeff n (∑ m ∈ range (n + 1), zSer ^ m *
        ∑ k ∈ range (m + 1), (-1 : PowerSeries ℚ) ^ k * (C (ballotCoeff m k)) * X ^ (k * (k + 1) / 2)) := by
  have hinv := Wd_invariant (n + 1) (n + 1) 1 le_rfl le_rfl
  rw [Nat.sub_self, UPoly_zero] at hinv
  have hWmul : (Wd (n + 1) 1)⁻¹ * Wd (n + 1) 1 = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_Wd]; exact one_ne_zero)
  have hdvd : X ^ (n + 2) ∣ (1 + uSer) * UPoly (n + 1) 1 - (Wd (n + 1) 1)⁻¹ := by
    have h1 := dvd_mul_of_dvd_right hinv ((Wd (n + 1) 1)⁻¹)
    have h2 : (Wd (n + 1) 1)⁻¹ * (Wd (n + 1) 1 * ((1 + uSer) * UPoly (n + 1) 1) - 1) =
        (1 + uSer) * UPoly (n + 1) 1 - (Wd (n + 1) 1)⁻¹ := by
      rw [mul_sub, ← mul_assoc, hWmul, one_mul, mul_one]
    rwa [h2] at h1
  rw [PowerSeries.X_pow_dvd_iff] at hdvd
  have hcoeff_Wd : coeff n ((Wd (n + 1) 1)⁻¹) = coeff n ((1 + uSer) * UPoly (n + 1) 1) := by
    have h0 := hdvd n (by omega)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  rw [hcoeff_Wd]
  have hUP : UPoly (n + 1) 1 =
      ∑ k ∈ range (n + 2), (-1 : PowerSeries ℚ) ^ k * X ^ (k * (k + 1) / 2) * uSer ^ k := by
    rw [UPoly]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [qbin_self]
  rw [hUP]
  have hdrop : coeff n ((1 + uSer) *
        ∑ k ∈ range (n + 2), (-1 : PowerSeries ℚ) ^ k * X ^ (k * (k + 1) / 2) * uSer ^ k) =
      ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k *
        coeff n (X ^ (k * (k + 1) / 2) * ((1 + uSer) * uSer ^ k)) := by
    rw [Finset.mul_sum, map_sum, Finset.sum_range_succ, add_eq_left.mpr ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hC : (-1 : PowerSeries ℚ) ^ k = C ((-1 : ℚ) ^ k) := by simp
      rw [show (1 + uSer) * ((-1 : PowerSeries ℚ) ^ k * X ^ (k * (k + 1) / 2) * uSer ^ k) =
          C ((-1 : ℚ) ^ k) * (X ^ (k * (k + 1) / 2) * ((1 + uSer) * uSer ^ k)) by
        rw [← hC]; ring, coeff_C_mul]
    · have htri : n + 1 ≤ (n + 1) * (n + 1 + 1) / 2 :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have hdvdn : X ^ (n + 1) ∣
          (1 + uSer) * ((-1 : PowerSeries ℚ) ^ (n + 1) * X ^ ((n + 1) * (n + 1 + 1) / 2) * uSer ^ (n + 1)) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X htri) _) _) _
      exact (PowerSeries.X_pow_dvd_iff.mp hdvdn) n (Nat.lt_succ_self n)
  rw [hdrop]
  have h1pu_inv : (1 + uSer) * (1 + uSer)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [uSer_constantCoeff])
  have hball : ∀ k ∈ range (n + 1),
      (1 + uSer) * uSer ^ k =
        (PowerSeries.mk fun m => ballotCoeff m k).subst zSer := by
    intro k _
    set g : PowerSeries ℚ := uSer * (1 + uSer)⁻¹
    have hg0 : constantCoeff g = 0 := by simp [g, uSer_constantCoeff]
    have h1mg : 1 - g = (1 + uSer)⁻¹ := by
      calc 1 - g = (1 + uSer) * (1 + uSer)⁻¹ - uSer * (1 + uSer)⁻¹ := by rw [h1pu_inv]
        _ = (1 + uSer)⁻¹ := by ring
    have hg_prod : g * (1 - g) = zSer := by
      rw [h1mg]
      calc uSer * (1 + uSer)⁻¹ * (1 + uSer)⁻¹
          = (zSer * (1 + uSer) ^ 2) * ((1 + uSer)⁻¹) ^ 2 := by rw [← uSer_eq]; ring
        _ = zSer * ((1 + uSer) * (1 + uSer)⁻¹) ^ 2 := by ring
        _ = zSer := by rw [h1pu_inv, one_pow, mul_one]
    have hbg := ballot_subst_general hg0 k
    rw [hg_prod, h1mg] at hbg
    have hpow : ((PowerSeries.mk fun m => ballotCoeff m k).subst zSer : PowerSeries ℚ) *
          ((1 + uSer)⁻¹) ^ (k + 1) * (1 + uSer) ^ (k + 1) =
        g ^ k * (1 + uSer) ^ (k + 1) := by
      rw [hbg]
    have hleft : ((1 + uSer)⁻¹) ^ (k + 1) * (1 + uSer) ^ (k + 1) = 1 := by
      rw [← mul_pow, mul_comm, h1pu_inv, one_pow]
    have hright : g ^ k * (1 + uSer) ^ (k + 1) = (1 + uSer) * uSer ^ k := by
      dsimp [g]
      rw [mul_pow]
      calc uSer ^ k * (1 + uSer)⁻¹ ^ k * (1 + uSer) ^ (k + 1)
          = (1 + uSer) * uSer ^ k * (((1 + uSer)⁻¹ * (1 + uSer)) ^ k) := by
            rw [mul_pow]; ring
        _ = (1 + uSer) * uSer ^ k := by rw [mul_comm (1 + uSer)⁻¹, h1pu_inv, one_pow, mul_one]
    calc (1 + uSer) * uSer ^ k = g ^ k * (1 + uSer) ^ (k + 1) := hright.symm
      _ = ((PowerSeries.mk fun m => ballotCoeff m k).subst zSer : PowerSeries ℚ) *
            (((1 + uSer)⁻¹) ^ (k + 1) * (1 + uSer) ^ (k + 1)) := by rw [← hpow]; ring
      _ = (PowerSeries.mk fun m => ballotCoeff m k).subst zSer := by rw [hleft, mul_one]
  have hz_subst : ∀ k ∈ range (n + 1),
      coeff n (X ^ (k * (k + 1) / 2) * ((1 + uSer) * uSer ^ k)) =
        coeff n (X ^ (k * (k + 1) / 2) *
          ∑ m ∈ range (n + 1), C (ballotCoeff m k) * zSer ^ m) := by
    intro k hk
    rw [hball k hk]
    have hzdvd : X ^ (n + 1) ∣
        ((PowerSeries.mk fun m => ballotCoeff m k).subst zSer : PowerSeries ℚ) -
          ∑ m ∈ range (n + 1), C (ballotCoeff m k) * zSer ^ m := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      rw [map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' constantCoeff_zSer),
        map_sum, sub_eq_zero]
      have hfin : (∑ᶠ d, coeff d (PowerSeries.mk fun m => ballotCoeff m k) • coeff j (zSer ^ d)) =
          ∑ d ∈ range (n + 1), coeff d (PowerSeries.mk fun m => ballotCoeff m k) • coeff j (zSer ^ d) := by
        apply finsum_eq_sum_of_support_subset
        intro d hd
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        have hlt : j < d := by omega
        have hdvd : X ^ d ∣ zSer ^ d := pow_dvd_pow_of_dvd X_dvd_zSer d
        have h0 : coeff j (zSer ^ d) = 0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) j hlt
        simp [h0] at hd
      rw [hfin]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [coeff_mk, coeff_C_mul, smul_eq_mul]
    have hmul := dvd_mul_of_dvd_right hzdvd (X ^ (k * (k + 1) / 2))
    rw [mul_sub] at hmul
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hmul) n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at h0
  calc ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k *
          coeff n (X ^ (k * (k + 1) / 2) * ((1 + uSer) * uSer ^ k))
      = ∑ k ∈ range (n + 1),
          coeff n ((-1 : PowerSeries ℚ) ^ k * X ^ (k * (k + 1) / 2) *
            ∑ m ∈ range (n + 1), C (ballotCoeff m k) * zSer ^ m) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hz_subst k hk]
        have hC : (-1 : PowerSeries ℚ) ^ k = C ((-1 : ℚ) ^ k) := by simp
        rw [← coeff_C_mul, ← hC, mul_assoc]
    _ = coeff n (∑ m ∈ range (n + 1), zSer ^ m *
          ∑ k ∈ range (n + 1), (-1 : PowerSeries ℚ) ^ k * C (ballotCoeff m k) * X ^ (k * (k + 1) / 2)) := by
        rw [← map_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
    _ = coeff n (∑ m ∈ range (n + 1), zSer ^ m *
          ∑ k ∈ range (m + 1), (-1 : PowerSeries ℚ) ^ k * C (ballotCoeff m k) * X ^ (k * (k + 1) / 2)) := by
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m + 1 ≤ n + 1 := by simp only [mem_range] at hm; omega
        congr 1
        rw [← Finset.sum_range_add_sum_Ico _ hm']
        have hz0 : ∑ k ∈ Ico (m + 1) (n + 1),
            (-1 : PowerSeries ℚ) ^ k * C (ballotCoeff m k) * X ^ (k * (k + 1) / 2) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          simp only [mem_Ico] at hk
          have : ballotCoeff m k = 0 := by
            simp [ballotCoeff, show ¬(k ≤ m) by omega, show ¬(k + 1 ≤ m) by omega]
          simp [this]
        rw [hz0, add_zero]

-- ============================================================
-- Piece 2: b-sequence polynomials F i b = TRPoly via kernel identity
-- ============================================================

noncomputable def F : ℕ → ℤ → Polynomial ℚ
  | 0, b => if b = 0 then 1 else 0
  | i + 1, b =>
    if b.natAbs ≤ i + 1 then
      ∑ bp ∈ Finset.Icc (-(i : ℤ)) i, Polynomial.X ^ (b - bp).toNat * F i bp
    else 0

lemma F_eq_zero_of_lt {i : ℕ} {b : ℤ} (h : i < b.natAbs) : F i b = 0 := by
  cases i with
  | zero =>
    have hb : b ≠ 0 := by omega
    simp [F, hb]
  | succ i =>
    have hb : ¬ (b.natAbs ≤ i + 1) := by omega
    simp [F, hb]

lemma F_symm (i : ℕ) (b : ℤ) (hb : 0 ≤ b) :
    F i b = Polynomial.X ^ b.toNat * F i (-b) := by
  induction i generalizing b with
  | zero =>
    by_cases h0 : b = 0
    · subst h0; simp [F]
    · have hm : -b ≠ 0 := by omega
      simp [F, h0, hm]
  | succ i ih =>
    by_cases hle : b.natAbs ≤ i + 1
    · have hle_neg : (-b).natAbs ≤ i + 1 := by simpa [Int.natAbs_neg] using hle
      simp only [F, hle, hle_neg, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_bij (fun bp _ => -bp) ?_ ?_ ?_ ?_
      · intro bp hbp
        simp only [Finset.mem_Icc] at hbp ⊢
        omega
      · intro bp1 _ bp2 _ h
        omega
      · intro y hy
        refine ⟨-y, ?_, by simp⟩
        simp only [Finset.mem_Icc] at hy ⊢
        omega
      · intro bp _
        by_cases hbp : 0 ≤ bp
        · rw [ih bp hbp]
          rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          rw [show (b - bp).toNat + bp.toNat = b.toNat + (-b - -bp).toNat by omega]
        · have hnegbp : 0 ≤ -bp := by omega
          have ihneg := ih (-bp) hnegbp
          rw [neg_neg] at ihneg
          rw [ihneg]
          rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          rw [show (b - bp).toNat = (b.toNat + (-b - -bp).toNat) + (-bp).toNat by omega]
    · have hle_neg : ¬ ((-b).natAbs ≤ i + 1) := by simpa [Int.natAbs_neg] using hle
      simp [F, hle]

lemma F_neg_edge (i : ℕ) :
    F (i + 1) (-(i + 1 : ℤ)) = ∑ bp ∈ Finset.Icc (-(i : ℤ)) i, F i bp := by
  have hle : (-(i + 1 : ℤ)).natAbs ≤ i + 1 := by omega
  simp only [F, hle, ↓reduceIte]
  refine Finset.sum_congr rfl fun bp hbp => ?_
  simp only [Finset.mem_Icc] at hbp
  rw [show (-(i + 1 : ℤ) - bp).toNat = 0 by omega, pow_zero, one_mul]

lemma F_diff (i : ℕ) (b : ℤ) (hb1 : -(i : ℤ) ≤ b) (hb2 : b ≤ i + 1) :
    F (i + 1) b - Polynomial.X * F (i + 1) (b - 1) =
      (1 - Polynomial.X) * ∑ bp ∈ Finset.Icc b (i : ℤ), F i bp := by
  have ha1 : b.natAbs ≤ i + 1 := by omega
  have ha2 : (b - 1).natAbs ≤ i + 1 := by omega
  simp only [F, ha1, ha2, ↓reduceIte, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsplit : Finset.Icc (-(i : ℤ)) (i : ℤ) =
      Finset.Icc (-(i : ℤ)) (b - 1) ∪ Finset.Icc b (i : ℤ) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (-(i : ℤ)) (b - 1)) (Finset.Icc b (i : ℤ)) := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    simp only [Finset.mem_Icc] at hx hy
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ bp ∈ Finset.Icc (-(i : ℤ)) (b - 1),
      (Polynomial.X ^ (b - bp).toNat * F i bp - Polynomial.X * (Polynomial.X ^ (b - 1 - bp).toNat * F i bp)) = 0 := by
    refine Finset.sum_eq_zero fun bp hbp => ?_
    simp only [Finset.mem_Icc] at hbp
    rw [show (b - bp).toNat = (b - 1 - bp).toNat + 1 by omega, pow_succ']
    ring
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun bp hbp => ?_
  simp only [Finset.mem_Icc] at hbp
  rw [show (b - bp).toNat = 0 by omega, show (b - 1 - bp).toNat = 0 by omega, pow_zero, one_mul]
  ring

noncomputable def PFun (i : ℕ) (z : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  ∑ j ∈ range (2 * i + 1), C (F i ((j : ℤ) - i)) * z ^ j

lemma PFun_recurrence (i : ℕ) (z : PowerSeries (Polynomial ℚ)) :
    (1 - z) * (1 - C Polynomial.X * z) * PFun (i + 1) z +
      (1 - C Polynomial.X) * z ^ 2 * PFun i z =
    ((1 - C Polynomial.X * z) - (1 - z) * (C Polynomial.X) ^ (i + 2) * z ^ (2 * i + 3)) *
      C (F (i + 1) (-(i + 1 : ℤ))) := by
  let x : PowerSeries (Polynomial ℚ) := C Polynomial.X
  have hP1 : (1 - x * z) * PFun (i + 1) z =
      C (F (i + 1) (-(i + 1 : ℤ))) +
        (∑ j ∈ range (2 * i + 2),
          C (F (i + 1) ((j : ℤ) - i) - Polynomial.X * F (i + 1) ((j : ℤ) - i - 1)) * z ^ (j + 1)) -
        x ^ (i + 2) * z ^ (2 * i + 3) * C (F (i + 1) (-(i + 1 : ℤ))) := by
    rw [PFun, show 2 * (i + 1) + 1 = (2 * i + 2) + 1 by omega, one_sub_mul]
    have hfirst : ∑ j ∈ range (2 * i + 2 + 1), C (F (i + 1) ((j : ℤ) - ↑(i + 1))) * z ^ j =
        C (F (i + 1) (-(i + 1 : ℤ))) +
          ∑ j ∈ range (2 * i + 2), C (F (i + 1) ((j : ℤ) - i)) * z ^ (j + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [pow_zero, mul_one, show ((0 : ℕ) : ℤ) - ↑(i + 1) = -(i + 1 : ℤ) by omega]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ((j + 1 : ℕ) : ℤ) - ↑(i + 1) = (j : ℤ) - i by omega]
    have hsecond : x * z * ∑ j ∈ range (2 * i + 2 + 1), C (F (i + 1) ((j : ℤ) - ↑(i + 1))) * z ^ j =
        (∑ j ∈ range (2 * i + 2), C (Polynomial.X * F (i + 1) ((j : ℤ) - i - 1)) * z ^ (j + 1)) +
          x ^ (i + 2) * z ^ (2 * i + 3) * C (F (i + 1) (-(i + 1 : ℤ))) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (j : ℤ) - ↑(i + 1) = (j : ℤ) - i - 1 := by omega
        rw [hj, map_mul]
        have hx : C Polynomial.X = x := rfl
        rw [hx]
        generalize C (F (i + 1) ((j : ℤ) - i - 1)) = fjj
        rw [pow_succ']
        ring
      · have hsym := F_symm (i + 1) (i + 1 : ℤ) (by omega)
        have heq : ((2 * i + 2 : ℕ) : ℤ) - ↑(i + 1) = (i + 1 : ℤ) := by omega
        rw [heq, hsym, show (i + 1 : ℤ).toNat = i + 1 by omega, map_mul, map_pow]
        have hx : C Polynomial.X = x := rfl
        rw [hx, show 2 * i + 2 + 1 = 2 * i + 3 by omega]
        generalize C (F (i + 1) (-(i + 1 : ℤ))) = fn
        rw [show x ^ (i + 2) = x * x ^ (i + 1) by ring, show z ^ (2 * i + 3) = z * z ^ (2 * i + 2) by ring]
        ring
    rw [hsecond, hfirst]
    have hdiff_sum : ∑ j ∈ range (2 * i + 2), C (F (i + 1) ((j : ℤ) - i)) * z ^ (j + 1) -
          ∑ j ∈ range (2 * i + 2), C (Polynomial.X * F (i + 1) ((j : ℤ) - i - 1)) * z ^ (j + 1) =
        ∑ j ∈ range (2 * i + 2),
          C (F (i + 1) ((j : ℤ) - i) - Polynomial.X * F (i + 1) ((j : ℤ) - i - 1)) * z ^ (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, sub_mul]
    generalize C (F (i + 1) (-(i + 1 : ℤ))) = f0
    generalize ∑ j ∈ range (2 * i + 2), C (F (i + 1) ((j : ℤ) - i)) * z ^ (j + 1) = sA at hdiff_sum ⊢
    generalize ∑ j ∈ range (2 * i + 2), C (Polynomial.X * F (i + 1) ((j : ℤ) - i - 1)) * z ^ (j + 1) = sB at hdiff_sum ⊢
    rw [← hdiff_sum]
    ring
  have hmid : (1 - z) * ∑ j ∈ range (2 * i + 2),
        C (F (i + 1) ((j : ℤ) - i) - Polynomial.X * F (i + 1) ((j : ℤ) - i - 1)) * z ^ (j + 1) =
      (1 - x) * (z * C (F (i + 1) (-(i + 1 : ℤ))) - z ^ 2 * PFun i z) := by
    have hFdiff : ∑ j ∈ range (2 * i + 2),
          C (F (i + 1) ((j : ℤ) - i) - Polynomial.X * F (i + 1) ((j : ℤ) - i - 1)) * z ^ (j + 1) =
        (1 - x) * ∑ j ∈ range (2 * i + 2),
          (∑ k ∈ Finset.Ico j (2 * i + 1), C (F i ((k : ℤ) - i))) * z ^ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hfd := F_diff i ((j : ℤ) - i) (by omega) (by omega)
      have hinner : C (∑ bp ∈ Finset.Icc ((j : ℤ) - i) (i : ℤ), F i bp) =
          ∑ k ∈ Finset.Ico j (2 * i + 1), C (F i ((k : ℤ) - i)) := by
        rw [map_sum]
        refine Finset.sum_bij (fun bp _ => (bp + i).toNat) ?_ ?_ ?_ ?_
        · intro bp hbp
          simp only [Finset.mem_Icc] at hbp
          simp only [Finset.mem_Ico]
          omega
        · intro a ha b hb h
          simp only [Finset.mem_Icc] at ha hb
          omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          refine ⟨(k : ℤ) - i, ?_, ?_⟩
          · simp only [Finset.mem_Icc]; omega
          · omega
        · intro bp hbp
          simp only [Finset.mem_Icc] at hbp
          rw [show (((bp + ↑i).toNat : ℕ) : ℤ) - ↑i = bp by omega]
      rw [hfd, map_mul, map_sub, map_one]
      have hx : C Polynomial.X = x := rfl
      rw [hx, hinner, mul_assoc]
    rw [hFdiff, mul_left_comm (1 - z) (1 - x)]
    refine congrArg ((1 - x) * ·) ?_
    have hswap : ∑ j ∈ range (2 * i + 2),
          (∑ k ∈ Finset.Ico j (2 * i + 1), C (F i ((k : ℤ) - i))) * z ^ (j + 1) =
        ∑ k ∈ range (2 * i + 1), C (F i ((k : ℤ) - i)) * ∑ j ∈ range (k + 1), z ^ (j + 1) := by
      simp_rw [Finset.sum_mul]
      have h1 : ∀ j ∈ range (2 * i + 2),
          ∑ k ∈ Finset.Ico j (2 * i + 1), C (F i ((k : ℤ) - i)) * z ^ (j + 1) =
          ∑ k ∈ range (2 * i + 1), if j ≤ k then C (F i ((k : ℤ) - i)) * z ^ (j + 1) else 0 := by
        intro j _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have h2 : ∑ j ∈ range (2 * i + 2), (if j ≤ k then C (F i ((k : ℤ) - i)) * z ^ (j + 1) else 0) =
          ∑ j ∈ range (k + 1), C (F i ((k : ℤ) - i)) * z ^ (j + 1) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [h2, ← Finset.mul_sum]
    rw [hswap, Finset.mul_sum]
    have hgeom : ∀ k ∈ range (2 * i + 1),
        (1 - z) * (C (F i ((k : ℤ) - i)) * ∑ j ∈ range (k + 1), z ^ (j + 1)) =
          C (F i ((k : ℤ) - i)) * (z - z ^ (k + 2)) := by
      intro k _
      have hg : (1 - z) * ∑ j ∈ range (k + 1), z ^ (j + 1) = z - z ^ (k + 2) := by
        rw [show ∑ j ∈ range (k + 1), z ^ (j + 1) = z * ∑ j ∈ range (k + 1), z ^ j by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']]
        rw [mul_left_comm (1 - z) z, show (1 - z) * ∑ j ∈ range (k + 1), z ^ j =
          -((∑ j ∈ range (k + 1), z ^ j) * (z - 1)) by ring, geom_sum_mul]
        ring
      rw [mul_left_comm (1 - z), hg]
    rw [Finset.sum_congr rfl hgeom]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hFneg : ∑ k ∈ range (2 * i + 1), C (F i ((k : ℤ) - i)) = C (F (i + 1) (-(i + 1 : ℤ))) := by
      rw [F_neg_edge, map_sum]
      refine Finset.sum_bij (fun k _ => (k : ℤ) - i) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro bp hbp
        simp only [Finset.mem_Icc] at hbp
        refine ⟨(bp + i).toNat, ?_, by omega⟩
        simp only [Finset.mem_range]; omega
      · intro _ _; rfl
    have hPz : ∑ k ∈ range (2 * i + 1), C (F i ((k : ℤ) - i)) * z ^ (k + 2) = z ^ 2 * PFun i z := by
      rw [PFun, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      generalize C (F i ((k : ℤ) - i)) = fk
      rw [pow_add]
      ring
    rw [hFneg, hPz, mul_comm (C _) z]
  generalize hCval : C (F (i + 1) (-(i + 1 : ℤ))) = Fval at hP1 hmid ⊢
  generalize hSval : (∑ j ∈ range (2 * i + 2),
      C (F (i + 1) ((j : ℤ) - i) - Polynomial.X * F (i + 1) ((j : ℤ) - i - 1)) * z ^ (j + 1)) =
    Sval at hP1 hmid
  generalize hPval : PFun i z = Pval at hmid ⊢
  generalize hP1val : PFun (i + 1) z = P1val at hP1 ⊢
  linear_combination (1 - z) * hP1 + hmid

noncomputable def TRPoly (m : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (m + 1), (-1 : Polynomial ℚ) ^ k * Polynomial.C (ballotCoeff m k) *
    Polynomial.X ^ (k * (k + 1) / 2)

abbrev KR := Polynomial ℚ
noncomputable def xK : PowerSeries KR := C Polynomial.X
noncomputable def omxK : KR := 1 - Polynomial.X
noncomputable def zK : PowerSeries KR := 1 + C omxK * X
lemma constantCoeff_zK : constantCoeff zK = 1 := by
  dsimp [zK]
  rw [map_add, map_one, map_mul, constantCoeff_X, mul_zero, add_zero]
noncomputable def zKInv : PowerSeries KR := PowerSeries.invOfUnit zK (1 : KRˣ)
lemma zK_mul_inv : zK * zKInv = 1 :=
  PowerSeries.mul_invOfUnit zK (1 : KRˣ) (by simpa using constantCoeff_zK)
noncomputable def s1K : PowerSeries KR := X * (1 - xK * X) * zKInv ^ 2
noncomputable def s2K : PowerSeries KR := xK * X * (1 - xK * X)

lemma constantCoeff_s1K : constantCoeff s1K = 0 := by
  dsimp [s1K]; simp [constantCoeff_X]
lemma constantCoeff_s2K : constantCoeff s2K = 0 := by
  dsimp [s2K]; simp [constantCoeff_X]
lemma X_dvd_s1K : (X : PowerSeries KR) ∣ s1K := ⟨(1 - xK * X) * zKInv ^ 2, by dsimp [s1K]; ring⟩
lemma X_dvd_s2K : (X : PowerSeries KR) ∣ s2K := ⟨xK * (1 - xK * X), by dsimp [s2K]; ring⟩

lemma C_omxK : C omxK = 1 - xK := by dsimp [omxK, xK]; simp

lemma one_sub_zK : 1 - zK = -(1 - xK) * X := by
  calc 1 - zK = 1 - (1 + C omxK * X) := rfl
    _ = -(C omxK * X) := by ring
    _ = -(1 - xK) * X := by rw [C_omxK]; ring

lemma one_sub_xK_zK : 1 - xK * zK = (1 - xK) * (1 - xK * X) := by
  calc 1 - xK * zK = 1 - xK * (1 + C omxK * X) := rfl
    _ = (1 - xK) - xK * (1 - xK) * X := by rw [C_omxK]; ring
    _ = (1 - xK) * (1 - xK * X) := by ring

lemma hs_pow_ring {R : Type*} [CommRing R] (xg zg zig Xg : R) (h : zg * zig = 1) (i : ℕ) :
    xg ^ (i + 2) * zg ^ (2 * i + 3) * (Xg * (1 - xg * Xg) * zig ^ 2) ^ (i + 1) =
      xg * zg * (xg * Xg * (1 - xg * Xg)) ^ (i + 1) := by
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
  have hexp : zg ^ (2 * i + 3) = zg * zg ^ (2 * (i + 1)) := by
    rw [show 2 * i + 3 = 1 + 2 * (i + 1) by omega, pow_add, pow_one]
  have hexp2 : xg ^ (i + 2) = xg * xg ^ (i + 1) := by
    rw [show i + 2 = 1 + (i + 1) by omega, pow_add, pow_one]
  have hzpow : zg ^ (2 * (i + 1)) * zig ^ (2 * (i + 1)) = 1 := by
    rw [← mul_pow, h, one_pow]
  rw [hexp, hexp2]
  calc xg * xg ^ (i + 1) * (zg * zg ^ (2 * (i + 1))) *
        (Xg ^ (i + 1) * (1 - xg * Xg) ^ (i + 1) * zig ^ (2 * (i + 1)))
      = xg * zg * (xg ^ (i + 1) * Xg ^ (i + 1) * (1 - xg * Xg) ^ (i + 1)) *
          (zg ^ (2 * (i + 1)) * zig ^ (2 * (i + 1))) := by ring
    _ = xg * zg * ((xg * Xg) ^ (i + 1) * (1 - xg * Xg) ^ (i + 1)) := by
        rw [hzpow, mul_one, ← mul_pow]

lemma hs_pow_eq (i : ℕ) :
    xK ^ (i + 2) * zK ^ (2 * i + 3) * s1K ^ (i + 1) = xK * zK * s2K ^ (i + 1) :=
  hs_pow_ring xK zK zKInv X zK_mul_inv i

lemma hK_sum_eq (N : ℕ) :
    (X : PowerSeries KR) ^ (N + 1) ∣
      (∑ i ∈ range (N + 1), C (omxK ^ i * F i (-(i : ℤ))) *
        ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i)) - zK := by
  let Q (i : ℕ) : PowerSeries KR := C (omxK ^ i) * PFun i zK
  have hQ0 : Q 0 = 1 := by simp [Q, PFun, F]
  have hkern_zero : (1 - zK) * (1 - xK * zK) + (1 - xK) ^ 2 * zK ^ 2 * s1K = 0 := by
    rw [one_sub_zK, one_sub_xK_zK]
    calc -(1 - xK) * X * ((1 - xK) * (1 - xK * X)) + (1 - xK) ^ 2 * zK ^ 2 * (X * (1 - xK * X) * zKInv ^ 2)
        = (1 - xK) ^ 2 * X * (1 - xK * X) * ((zK * zKInv) ^ 2 - 1) := by ring
      _ = 0 := by rw [zK_mul_inv, one_pow, sub_self, mul_zero]
  have hQrec : ∀ i : ℕ,
      (1 - zK) * (1 - xK * zK) * Q (i + 1) * s1K ^ (i + 1) +
        (1 - xK) ^ 2 * zK ^ 2 * s1K * (Q i * s1K ^ i) =
      (1 - xK) * C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) *
        ((1 - xK * X) * s1K ^ (i + 1) + xK * X * zK * s2K ^ (i + 1)) := by
    intro i
    have hp := PFun_recurrence i zK
    have hp_scaled := congrArg (fun t => C (omxK ^ (i + 1)) * t) hp
    have hp2 : (1 - zK) * (1 - xK * zK) * Q (i + 1) + (1 - xK) ^ 2 * zK ^ 2 * Q i =
        ((1 - xK * zK) - (1 - zK) * xK ^ (i + 2) * zK ^ (2 * i + 3)) *
          C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) := by
      have homx_pow : C (omxK ^ (i + 1)) = C omxK * C (omxK ^ i) := by
        rw [pow_succ', map_mul]
      change _ = _ at hp_scaled
      dsimp only [Q]
      have hCx : C Polynomial.X = xK := rfl
      have hsq : (1 - xK) ^ 2 = (1 - xK) * (1 - C Polynomial.X) := by rw [hCx]; ring
      rw [hsq]
      generalize PFun (i + 1) zK = P1 at hp_scaled ⊢
      generalize PFun i zK = P0 at hp_scaled ⊢
      generalize F (i + 1) (-(i + 1 : ℤ)) = Fv at hp_scaled ⊢
      rw [map_mul, ← hCx]
      have hc0 := C_omxK
      rw [← hCx] at hc0
      generalize zK = z_ at hp_scaled ⊢
      generalize (C Polynomial.X : PowerSeries KR) = xc at hp_scaled hc0 ⊢
      calc (1 - z_) * (1 - xc * z_) * (C (omxK ^ (i + 1)) * P1) +
            (1 - xc) * (1 - xc) * z_ ^ 2 * (C (omxK ^ i) * P0)
          = C (omxK ^ (i + 1)) * ((1 - z_) * (1 - xc * z_) * P1 + (1 - xc) * z_ ^ 2 * P0) := by
            rw [homx_pow, hc0]; ring
        _ = C (omxK ^ (i + 1)) * (((1 - xc * z_) - (1 - z_) * xc ^ (i + 2) * z_ ^ (2 * i + 3)) * C Fv) := hp_scaled
        _ = (1 - xc * z_ - (1 - z_) * xc ^ (i + 2) * z_ ^ (2 * i + 3)) * (C (omxK ^ (i + 1)) * C Fv) := by ring
    have hs_pow := hs_pow_eq i
    generalize C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) = Cval at hp2 ⊢
    generalize Q (i + 1) = Q1 at hp2 ⊢
    generalize Q i = Q0 at hp2 ⊢
    calc (1 - zK) * (1 - xK * zK) * Q1 * s1K ^ (i + 1) + (1 - xK) ^ 2 * zK ^ 2 * s1K * (Q0 * s1K ^ i)
        = ((1 - zK) * (1 - xK * zK) * Q1 + (1 - xK) ^ 2 * zK ^ 2 * Q0) * s1K ^ (i + 1) := by
          rw [pow_succ']; ring
      _ = ((1 - xK * zK) - (1 - zK) * xK ^ (i + 2) * zK ^ (2 * i + 3)) * Cval * s1K ^ (i + 1) := by rw [hp2]
      _ = ((1 - xK * zK) * s1K ^ (i + 1) - (1 - zK) * (xK ^ (i + 2) * zK ^ (2 * i + 3) * s1K ^ (i + 1))) *
            Cval := by ring
      _ = ((1 - xK) * (1 - xK * X) * s1K ^ (i + 1) - (-(1 - xK) * X) * (xK * zK * s2K ^ (i + 1))) *
            Cval := by rw [hs_pow, one_sub_xK_zK, one_sub_zK]
      _ = (1 - xK) * Cval * ((1 - xK * X) * s1K ^ (i + 1) + xK * X * zK * s2K ^ (i + 1)) := by ring
  have hQdiff : ∀ i : ℕ,
      (1 - zK) * (1 - xK * zK) * (Q (i + 1) * s1K ^ (i + 1) - Q i * s1K ^ i) =
        (1 - xK) * C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) *
          ((1 - xK * X) * s1K ^ (i + 1) + xK * X * zK * s2K ^ (i + 1)) := by
    intro i
    have h0 : (1 - zK) * (1 - xK * zK) * (Q i * s1K ^ i) + (1 - xK) ^ 2 * zK ^ 2 * s1K * (Q i * s1K ^ i) = 0 := by
      calc (1 - zK) * (1 - xK * zK) * (Q i * s1K ^ i) + (1 - xK) ^ 2 * zK ^ 2 * s1K * (Q i * s1K ^ i)
          = ((1 - zK) * (1 - xK * zK) + (1 - xK) ^ 2 * zK ^ 2 * s1K) * (Q i * s1K ^ i) := by ring
        _ = 0 := by rw [hkern_zero, zero_mul]
    calc (1 - zK) * (1 - xK * zK) * (Q (i + 1) * s1K ^ (i + 1) - Q i * s1K ^ i)
        = (1 - zK) * (1 - xK * zK) * Q (i + 1) * s1K ^ (i + 1) +
            (-(1 - zK) * (1 - xK * zK) * (Q i * s1K ^ i)) := by ring
      _ = (1 - zK) * (1 - xK * zK) * Q (i + 1) * s1K ^ (i + 1) +
            (1 - xK) ^ 2 * zK ^ 2 * s1K * (Q i * s1K ^ i) := by
            rw [show -(1 - zK) * (1 - xK * zK) * (Q i * s1K ^ i) =
              (1 - xK) ^ 2 * zK ^ 2 * s1K * (Q i * s1K ^ i) by linear_combination -h0]
      _ = _ := hQrec i
  have htele :
      (1 - xK) * ((∑ i ∈ range (N + 1), C (omxK ^ i * F i (-(i : ℤ))) *
          ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i)) - zK) =
        (1 - xK) * (-((1 - xK) * X * (1 - xK * X) * (Q N * s1K ^ N))) := by
    have hsum_step : (1 - xK) * ∑ i ∈ range N,
          C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) *
            ((1 - xK * X) * s1K ^ (i + 1) + xK * X * zK * s2K ^ (i + 1)) =
        (1 - zK) * (1 - xK * zK) * (Q N * s1K ^ N) - (1 - zK) * (1 - xK * zK) := by
      calc (1 - xK) * ∑ i ∈ range N,
            C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) *
              ((1 - xK * X) * s1K ^ (i + 1) + xK * X * zK * s2K ^ (i + 1))
          = ∑ i ∈ range N, (1 - xK) * C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) *
              ((1 - xK * X) * s1K ^ (i + 1) + xK * X * zK * s2K ^ (i + 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i ∈ range N, (1 - zK) * (1 - xK * zK) * (Q (i + 1) * s1K ^ (i + 1) - Q i * s1K ^ i) :=
            Finset.sum_congr rfl fun i _ => (hQdiff i).symm
        _ = (1 - zK) * (1 - xK * zK) * ∑ i ∈ range N, (Q (i + 1) * s1K ^ (i + 1) - Q i * s1K ^ i) := by
            rw [← Finset.mul_sum]
        _ = (1 - zK) * (1 - xK * zK) * (Q N * s1K ^ N - Q 0 * s1K ^ 0) := by
            rw [Finset.sum_range_sub (fun i => Q i * s1K ^ i) N]
        _ = (1 - zK) * (1 - xK * zK) * (Q N * s1K ^ N) - (1 - zK) * (1 - xK * zK) := by
            rw [hQ0, pow_zero, mul_one]; ring
    have h0 : (1 - xK) * (C (omxK ^ 0 * F 0 (-(0 : ℤ))) *
          ((1 - xK * X) * s1K ^ 0 + xK * X * zK * s2K ^ 0) - zK) =
        (1 - zK) * (1 - xK * zK) := by
      have hF0 : omxK ^ 0 * F 0 (-(0 : ℤ)) = 1 := by simp [F]
      rw [hF0, map_one, pow_zero, pow_zero, one_mul, mul_one, mul_one, one_sub_xK_zK]
      ring
    have hsplit_sum : (∑ i ∈ range (N + 1), C (omxK ^ i * F i (-(i : ℤ))) *
          ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i)) - zK =
        (∑ i ∈ range N, C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) *
          ((1 - xK * X) * s1K ^ (i + 1) + xK * X * zK * s2K ^ (i + 1))) +
        (C (omxK ^ 0 * F 0 (-(0 : ℤ))) * ((1 - xK * X) * s1K ^ 0 + xK * X * zK * s2K ^ 0) - zK) := by
      rw [Finset.sum_range_succ']
      have hc0 : C (omxK ^ 0 * F 0 (-↑(0 : ℕ))) = C (omxK ^ 0 * F 0 (-(0 : ℤ))) := by simp
      have hcS : ∑ x ∈ range N, C (omxK ^ (x + 1) * F (x + 1) (-↑(x + 1))) *
            ((1 - xK * X) * s1K ^ (x + 1) + xK * X * zK * s2K ^ (x + 1)) =
          ∑ i ∈ range N, C (omxK ^ (i + 1) * F (i + 1) (-(i + 1 : ℤ))) *
            ((1 - xK * X) * s1K ^ (i + 1) + xK * X * zK * s2K ^ (i + 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hn : (-↑(i + 1) : ℤ) = -(i + 1 : ℤ) := by omega
        rw [hn]
      rw [hc0, hcS]
      ring
    rw [hsplit_sum, mul_add, hsum_step, h0, one_sub_zK, one_sub_xK_zK]
    ring
  have h1mx_ne : (1 - xK : PowerSeries KR) ≠ 0 := by
    intro hz
    have hcc := congrArg constantCoeff hz
    simp only [map_sub, map_one] at hcc
    have hc0 := congrArg (fun p : Polynomial ℚ => Polynomial.coeff p 0) hcc
    simp [xK] at hc0
  have heq := mul_left_cancel₀ h1mx_ne htele
  rw [heq]
  have hdvd1 : (X : PowerSeries KR) ^ (N + 1) ∣ X * s1K ^ N := by
    rw [pow_succ']
    exact mul_dvd_mul_left X (pow_dvd_pow_of_dvd X_dvd_s1K N)
  refine dvd_trans hdvd1 ⟨-((1 - xK) * (1 - xK * X) * Q N), ?_⟩
  ring

lemma hTR_sum_eq (N : ℕ) :
    (X : PowerSeries KR) ^ (N + 1) ∣
      (∑ i ∈ range (N + 1), C (TRPoly i) *
        ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i)) - zK := by
  let Y1 : PowerSeries KR := X * zKInv
  let Y2 : PowerSeries KR := xK * X
  have hY1_cc : constantCoeff Y1 = 0 := by dsimp [Y1]; simp [constantCoeff_X]
  have hY2_cc : constantCoeff Y2 = 0 := by dsimp [Y2]; simp [constantCoeff_X]
  have h1mY1 : 1 - Y1 = (1 - xK * X) * zKInv := by
    calc 1 - Y1 = zK * zKInv - X * zKInv := by rw [zK_mul_inv]
      _ = (1 + C omxK * X) * zKInv - X * zKInv := by rw [zK]
      _ = (1 + (1 - xK) * X - X) * zKInv := by rw [C_omxK]; ring
      _ = (1 - xK * X) * zKInv := by ring
  have hY1_prod : Y1 * (1 - Y1) = s1K := by
    rw [h1mY1]
    dsimp only [Y1, s1K]
    ring
  have hY2_prod : Y2 * (1 - Y2) = s2K := rfl
  have hw1 : constantCoeff (1 - xK * X) = 1 := by simp [constantCoeff_X]
  let wInv : PowerSeries KR := PowerSeries.invOfUnit (1 - xK * X) (1 : KRˣ)
  have hwInv : (1 - xK * X) * wInv = 1 :=
    PowerSeries.mul_invOfUnit (1 - xK * X) (1 : KRˣ) (by simp [hw1])
  have hTR_swap :
      ∑ i ∈ range (N + 1), C (TRPoly i) * ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i) =
      ∑ k ∈ range (N + 1), (-1 : PowerSeries KR) ^ k * xK ^ (k * (k + 1) / 2) *
        ((1 - xK * X) * ∑ i ∈ range (N + 1), algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) * s1K ^ i +
          xK * X * zK * ∑ i ∈ range (N + 1), algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) * s2K ^ i) := by
    have hinner : ∀ i ∈ range (N + 1), C (TRPoly i) =
        ∑ k ∈ range (N + 1), (-1 : PowerSeries KR) ^ k * xK ^ (k * (k + 1) / 2) *
          algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [TRPoly, map_sum, ← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ N + 1)]
      have hz0 : ∑ k ∈ Ico (i + 1) (N + 1), (-1 : PowerSeries KR) ^ k * xK ^ (k * (k + 1) / 2) *
          algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        have : ballotCoeff i k = 0 := by
          simp [ballotCoeff, show ¬(k ≤ i) by omega, show ¬(k + 1 ≤ i) by omega]
        simp [this]
      rw [hz0, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have halg : C (Polynomial.C (ballotCoeff i k)) = algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) := by
        ext n r
        rcases n with _ | n
        · simp [Algebra.algebraMap_eq_smul_one, Polynomial.coeff_C, Polynomial.coeff_one]
        · simp [Algebra.algebraMap_eq_smul_one]
      simp only [map_mul, map_pow, map_neg, map_one, halg]
      have hx : C Polynomial.X = xK := rfl
      rw [hx]
      generalize (-1 : PowerSeries KR) ^ k = sg
      generalize xK ^ (k * (k + 1) / 2) = xp
      generalize algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) = b
      ring
    have houter : ∑ i ∈ range (N + 1), C (TRPoly i) * ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i) =
        ∑ i ∈ range (N + 1), (∑ k ∈ range (N + 1), (-1 : PowerSeries KR) ^ k * xK ^ (k * (k + 1) / 2) *
            algebraMap ℚ (PowerSeries KR) (ballotCoeff i k)) *
          ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i) :=
      Finset.sum_congr rfl fun i hi => by rw [hinner i hi]
    rw [houter]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Finset.mul_sum, mul_add]
    rw [Finset.sum_add_distrib]
    simp_rw [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun i _ => ?_
    · generalize (-1 : PowerSeries KR) ^ k = sg
      generalize xK ^ (k * (k + 1) / 2) = xp
      generalize algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) = b
      generalize 1 - xK * X = w
      generalize s1K ^ i = S1
      ring
    · generalize (-1 : PowerSeries KR) ^ k = sg
      generalize xK ^ (k * (k + 1) / 2) = xp
      generalize algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) = b
      generalize xK * X * zK = xXz
      generalize s2K ^ i = S2
      ring
  have htrunc_s1 : ∀ k ∈ range (N + 1),
      (X : PowerSeries KR) ^ (N + 1) ∣
        ((PowerSeries.mk fun i => ballotCoeff i k).subst s1K : PowerSeries KR) -
          ∑ i ∈ range (N + 1), algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) * s1K ^ i := by
    intro k _
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' constantCoeff_s1K), map_sum, sub_eq_zero]
    have hfin : (∑ᶠ d, coeff d (PowerSeries.mk fun i => ballotCoeff i k) • coeff j (s1K ^ d)) =
        ∑ d ∈ range (N + 1), coeff d (PowerSeries.mk fun i => ballotCoeff i k) • coeff j (s1K ^ d) := by
      apply finsum_eq_sum_of_support_subset
      intro d hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hdvd : (X : PowerSeries KR) ^ d ∣ s1K ^ d := pow_dvd_pow_of_dvd X_dvd_s1K d
      have h0 : coeff j (s1K ^ d) = 0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) j (by omega)
      simp [h0] at hd
    rw [hfin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mk, ← Algebra.smul_def, coeff_smul]
  have htrunc_s2 : ∀ k ∈ range (N + 1),
      (X : PowerSeries KR) ^ (N + 1) ∣
        ((PowerSeries.mk fun i => ballotCoeff i k).subst s2K : PowerSeries KR) -
          ∑ i ∈ range (N + 1), algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) * s2K ^ i := by
    intro k _
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' constantCoeff_s2K), map_sum, sub_eq_zero]
    have hfin : (∑ᶠ d, coeff d (PowerSeries.mk fun i => ballotCoeff i k) • coeff j (s2K ^ d)) =
        ∑ d ∈ range (N + 1), coeff d (PowerSeries.mk fun i => ballotCoeff i k) • coeff j (s2K ^ d) := by
      apply finsum_eq_sum_of_support_subset
      intro d hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have hdvd : (X : PowerSeries KR) ^ d ∣ s2K ^ d := pow_dvd_pow_of_dvd X_dvd_s2K d
      have h0 : coeff j (s2K ^ d) = 0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) j (by omega)
      simp [h0] at hd
    rw [hfin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mk, ← Algebra.smul_def, coeff_smul]
  have hterm_exact : ∀ k : ℕ,
      (-1 : PowerSeries KR) ^ k * xK ^ (k * (k + 1) / 2) *
        ((1 - xK * X) * ((PowerSeries.mk fun i => ballotCoeff i k).subst s1K : PowerSeries KR) +
          xK * X * zK * ((PowerSeries.mk fun i => ballotCoeff i k).subst s2K : PowerSeries KR)) =
      zK * ((-1 : PowerSeries KR) ^ k * xK ^ (k * (k + 1) / 2) * (X * wInv) ^ k -
          (-1 : PowerSeries KR) ^ (k + 1) * xK ^ ((k + 1) * (k + 2) / 2) * (X * wInv) ^ (k + 1)) := by
    intro k
    have hb1 := ballot_subst_general hY1_cc k
    rw [hY1_prod, h1mY1, mul_pow] at hb1
    have hA : (1 - xK * X) * ((PowerSeries.mk fun i => ballotCoeff i k).subst s1K : PowerSeries KR) =
        zK * (X * wInv) ^ k := by
      generalize ((PowerSeries.mk fun i => ballotCoeff i k).subst s1K : PowerSeries KR) = S at hb1 ⊢
      have hk1 : (1 - xK * X) ^ (k + 1) = (1 - xK * X) * (1 - xK * X) ^ k := by ring
      rw [hk1] at hb1
      calc (1 - xK * X) * S
          = (1 - xK * X) * S * (((1 - xK * X) * wInv) ^ k * (zKInv * zK) ^ (k + 1)) := by
            rw [hwInv, mul_comm zKInv zK, zK_mul_inv, one_pow, one_pow, mul_one, mul_one]
        _ = (S * ((1 - xK * X) * (1 - xK * X) ^ k * zKInv ^ (k + 1))) * (zK ^ (k + 1) * wInv ^ k) := by
            rw [mul_pow, mul_pow]; ring
        _ = Y1 ^ k * (zK ^ (k + 1) * wInv ^ k) := by rw [hb1]
        _ = zK * (X * wInv) ^ k * (zKInv * zK) ^ k := by
            dsimp only [Y1]; rw [mul_pow, mul_pow]; ring
        _ = zK * (X * wInv) ^ k := by rw [mul_comm zKInv zK, zK_mul_inv, one_pow, mul_one]
    have hb2 := ballot_subst_general hY2_cc k
    rw [hY2_prod] at hb2
    have hB : xK * X * zK * ((PowerSeries.mk fun i => ballotCoeff i k).subst s2K : PowerSeries KR) =
        zK * (xK ^ (k + 1) * (X * wInv) ^ (k + 1)) := by
      generalize ((PowerSeries.mk fun i => ballotCoeff i k).subst s2K : PowerSeries KR) = S at hb2 ⊢
      calc xK * X * zK * S
          = xK * X * zK * S * ((1 - xK * X) * wInv) ^ (k + 1) := by rw [hwInv, one_pow, mul_one]
        _ = xK * X * zK * (S * (1 - xK * X) ^ (k + 1)) * wInv ^ (k + 1) := by
            rw [mul_pow]; ring
        _ = xK * X * zK * (xK * X) ^ k * wInv ^ (k + 1) := by rw [hb2]
        _ = zK * (xK ^ (k + 1) * (X * wInv) ^ (k + 1)) := by
            rw [mul_pow, mul_pow]; ring
    rw [hA, hB]
    have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by omega)]
    rw [htri, pow_add, pow_succ']
    ring
  let fullSum : PowerSeries KR :=
    ∑ k ∈ range (N + 1), (-1 : PowerSeries KR) ^ k * xK ^ (k * (k + 1) / 2) *
      ((1 - xK * X) * ((PowerSeries.mk fun i => ballotCoeff i k).subst s1K : PowerSeries KR) +
        xK * X * zK * ((PowerSeries.mk fun i => ballotCoeff i k).subst s2K : PowerSeries KR))
  have hdvd_diff : (X : PowerSeries KR) ^ (N + 1) ∣
      fullSum - ∑ i ∈ range (N + 1), C (TRPoly i) * ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i) := by
    rw [hTR_swap]
    dsimp only [fullSum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k hk => ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have d1 := dvd_mul_of_dvd_right (htrunc_s1 k hk) (1 - xK * X)
    have d2 := dvd_mul_of_dvd_right (htrunc_s2 k hk) (xK * X * zK)
    have hrew : ((1 - xK * X) * ((PowerSeries.mk fun i => ballotCoeff i k).subst s1K : PowerSeries KR) +
          xK * X * zK * ((PowerSeries.mk fun i => ballotCoeff i k).subst s2K : PowerSeries KR)) -
        ((1 - xK * X) * ∑ i ∈ range (N + 1), algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) * s1K ^ i +
          xK * X * zK * ∑ i ∈ range (N + 1), algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) * s2K ^ i) =
        (1 - xK * X) * (((PowerSeries.mk fun i => ballotCoeff i k).subst s1K : PowerSeries KR) -
          ∑ i ∈ range (N + 1), algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) * s1K ^ i) +
        xK * X * zK * (((PowerSeries.mk fun i => ballotCoeff i k).subst s2K : PowerSeries KR) -
          ∑ i ∈ range (N + 1), algebraMap ℚ (PowerSeries KR) (ballotCoeff i k) * s2K ^ i) := by ring
    rw [hrew]
    exact dvd_add d1 d2
  have hfull_tele : fullSum - zK =
      -zK * ((-1 : PowerSeries KR) ^ (N + 1) * xK ^ ((N + 1) * (N + 2) / 2) * (X * wInv) ^ (N + 1)) := by
    dsimp only [fullSum]
    simp_rw [hterm_exact, ← Finset.mul_sum]
    rw [Finset.sum_range_sub' (fun k => (-1 : PowerSeries KR) ^ k * xK ^ (k * (k + 1) / 2) * (X * wInv) ^ k) (N + 1)]
    simp only [pow_zero, Nat.zero_mul, Nat.zero_div, mul_one]
    ring
  have hdvd_full : (X : PowerSeries KR) ^ (N + 1) ∣ fullSum - zK := by
    rw [hfull_tele, mul_pow]
    refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dvd_rfl _) _) _
  have hsplit : (∑ i ∈ range (N + 1), C (TRPoly i) * ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i)) - zK =
      (fullSum - zK) - (fullSum - ∑ i ∈ range (N + 1), C (TRPoly i) * ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i)) := by
    ring
  rw [hsplit]
  exact dvd_sub hdvd_full hdvd_diff

lemma coeff_pow_s1K (m : ℕ) : coeff m (s1K ^ m) = 1 := by
  have hs1_1 : coeff 1 s1K = 1 := by
    dsimp only [s1K]
    rw [mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
    simp [zKInv]
  induction m with
  | zero => simp
  | succ k ihk =>
    rw [pow_succ', coeff_mul, Finset.sum_eq_single (1, k)]
    · rw [hs1_1, ihk, mul_one]
    · rintro ⟨a, b⟩ hab hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rcases Nat.lt_trichotomy a 1 with ha0 | rfl | ha2
      · have : a = 0 := by omega
        subst this; simp [constantCoeff_s1K]
      · exfalso; apply hne; ext <;> omega
      · have hlt : b < k := by omega
        have hdvd : (X : PowerSeries KR) ^ k ∣ s1K ^ k := pow_dvd_pow_of_dvd X_dvd_s1K k
        have hb0 : coeff b (s1K ^ k) = 0 := (PowerSeries.X_pow_dvd_iff.mp hdvd) b hlt
        simp [hb0]
    · simp [Nat.add_comm]

lemma H_eq_TRPoly (m : ℕ) : (1 - Polynomial.X) ^ m * F m (-(m : ℤ)) = TRPoly m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hdvdH := hK_sum_eq m
    have hdvdT := hTR_sum_eq m
    have hdvdD := dvd_sub hdvdH hdvdT
    have hsub : (∑ i ∈ range (m + 1), C (omxK ^ i * F i (-(i : ℤ))) *
          ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i) - zK) -
        (∑ i ∈ range (m + 1), C (TRPoly i) *
          ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i) - zK) =
        C (omxK ^ m * F m (-(m : ℤ)) - TRPoly m) *
          ((1 - xK * X) * s1K ^ m + xK * X * zK * s2K ^ m) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have heq : ∑ i ∈ range m, C (omxK ^ i * F i (-(i : ℤ))) *
            ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i) =
          ∑ i ∈ range m, C (TRPoly i) *
            ((1 - xK * X) * s1K ^ i + xK * X * zK * s2K ^ i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [show omxK ^ i * F i (-(i : ℤ)) = TRPoly i from ih i (Finset.mem_range.mp hi)]
      rw [heq, map_sub]
      ring
    rw [hsub, PowerSeries.X_pow_dvd_iff] at hdvdD
    have hcm := hdvdD m (Nat.lt_succ_self m)
    have hs1_m : coeff m (s1K ^ m) = 1 := coeff_pow_s1K m
    have hkern_m : coeff m ((1 - xK * X) * s1K ^ m + xK * X * zK * s2K ^ m) = 1 := by
      rw [map_add]
      have hfirst : coeff m ((1 - xK * X) * s1K ^ m) = 1 := by
        rw [coeff_mul, Finset.sum_eq_single (0, m)]
        · simp [hs1_m]
        · rintro ⟨a, b⟩ hab hne
          simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          have ha0 : a ≠ 0 := fun h0 => by apply hne; ext <;> omega
          have hlt : b < m := by omega
          have hdvd : (X : PowerSeries KR) ^ m ∣ s1K ^ m := pow_dvd_pow_of_dvd X_dvd_s1K m
          simp [(PowerSeries.X_pow_dvd_iff.mp hdvd) b hlt]
        · simp
      have hsecond : coeff m (xK * X * zK * s2K ^ m) = 0 := by
        have hdvd2 : (X : PowerSeries KR) ^ (m + 1) ∣ xK * X * zK * s2K ^ m := by
          rw [pow_succ']
          have : (X : PowerSeries KR) * X ^ m ∣ X * s2K ^ m :=
            mul_dvd_mul_left X (pow_dvd_pow_of_dvd X_dvd_s2K m)
          refine dvd_trans this ⟨xK * zK, ?_⟩
          ring
        exact (PowerSeries.X_pow_dvd_iff.mp hdvd2) m (Nat.lt_succ_self m)
      rw [hfirst, hsecond, add_zero]
    have hcoeff_m : coeff m (C (omxK ^ m * F m (-(m : ℤ)) - TRPoly m) *
          ((1 - xK * X) * s1K ^ m + xK * X * zK * s2K ^ m)) =
        omxK ^ m * F m (-(m : ℤ)) - TRPoly m := by
      rw [coeff_C_mul, hkern_m, mul_one]
    rw [hcoeff_m] at hcm
    exact sub_eq_zero.mp hcm

lemma coeff_Wd_inv_eq_sum_F (n : ℕ) :
    coeff n ((Wd (n + 1) 1)⁻¹) =
      ∑ m ∈ range (n + 1), Polynomial.coeff (F m (m : ℤ)) n := by
  rw [coeff_Wd_inv_eq_TR n]
  have heq : ∀ m ∈ range (n + 1),
      zSer ^ m * ∑ k ∈ range (m + 1), (-1 : PowerSeries ℚ) ^ k * C (ballotCoeff m k) * X ^ (k * (k + 1) / 2) =
        ((F m (m : ℤ) : Polynomial ℚ) : PowerSeries ℚ) := by
    intro m _
    have hTR : (∑ k ∈ range (m + 1), (-1 : PowerSeries ℚ) ^ k * C (ballotCoeff m k) * X ^ (k * (k + 1) / 2)) =
        ((TRPoly m : Polynomial ℚ) : PowerSeries ℚ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, TRPoly, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [hTR, ← H_eq_TRPoly m]
    have hsym := F_symm m (m : ℤ) (by omega)
    rw [Int.toNat_natCast] at hsym
    have hcoe1 : (((1 - Polynomial.X : Polynomial ℚ) ^ m * F m (-(m : ℤ)) : Polynomial ℚ) : PowerSeries ℚ) =
        (1 - X : PowerSeries ℚ) ^ m * (F m (-(m : ℤ)) : PowerSeries ℚ) := by
      rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    have hcoe2 : ((F m (m : ℤ) : Polynomial ℚ) : PowerSeries ℚ) =
        X ^ m * (F m (-(m : ℤ)) : PowerSeries ℚ) := by
      rw [hsym, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    rw [hcoe1, hcoe2]
    dsimp only [zSer]
    rw [mul_pow]
    calc X ^ m * ((1 - X : PowerSeries ℚ)⁻¹) ^ m * ((1 - X : PowerSeries ℚ) ^ m * (F m (-(m : ℤ)) : PowerSeries ℚ))
        = (((1 - X : PowerSeries ℚ)⁻¹ * (1 - X)) ^ m) * (X ^ m * (F m (-(m : ℤ)) : PowerSeries ℚ)) := by
          rw [mul_pow]; ring
      _ = X ^ m * (F m (-(m : ℤ)) : PowerSeries ℚ) := by
          rw [mul_comm (1 - X)⁻¹, one_sub_X_mul_inv, one_pow, one_mul]
  rw [Finset.sum_congr rfl heq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_coe]


-- ============================================================
-- Piece 1: Bijection between IsPath w and ValidBVec sequences
-- ============================================================


def listPosX (l : List (Fin 3)) : ℤ := (l.map dx).sum
def listPosY (l : List (Fin 3)) : ℤ := (l.map dy).sum

lemma listPosX_append (l1 l2 : List (Fin 3)) :
    listPosX (l1 ++ l2) = listPosX l1 + listPosX l2 := by
  simp [listPosX]

lemma listPosY_append (l1 l2 : List (Fin 3)) :
    listPosY (l1 ++ l2) = listPosY l1 + listPosY l2 := by
  simp [listPosY]

lemma listPosX_count (l : List (Fin 3)) :
    listPosX l = (l.count 0 : ℤ) + (l.count 1 : ℤ) - (l.count 2 : ℤ) := by
  induction l with
  | nil => simp [listPosX]
  | cons x xs ih =>
    fin_cases x <;> simp [listPosX, dx] at ih ⊢ <;> omega

lemma listPosY_count (l : List (Fin 3)) :
    listPosY l = (l.count 0 : ℤ) + (l.count 2 : ℤ) - (l.count 1 : ℤ) := by
  induction l with
  | nil => simp [listPosY]
  | cons x xs ih =>
    fin_cases x <;> simp [listPosY, dy] at ih ⊢ <;> omega

lemma length_eq_count_add (l : List (Fin 3)) :
    l.length = l.count 0 + l.count 1 + l.count 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    fin_cases x <;> simp <;> omega

def NoAdjDA : List (Fin 3) → Prop :=
  List.IsChain (fun a b => ¬ (a = 1 ∧ b = 2) ∧ ¬ (a = 2 ∧ b = 1))

def IsPathList (l : List (Fin 3)) : Prop :=
  (∀ k ≤ l.length, 0 ≤ listPosX (l.take k) ∧ 0 ≤ listPosY (l.take k)) ∧
    listPosY l = 0 ∧ NoAdjDA l

lemma finset_univ_sum_fin {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) :
    (∑ j : Fin m, f j) = ((List.finRange m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons,
      List.map_map, ih]
    rfl

lemma list_take_finRange_sum {m : ℕ} (g : Fin m → ℤ) (k : ℕ) :
    (((List.finRange m).take k).map g).sum = ∑ j : Fin m, if j.val < k then g j else 0 := by
  rw [finset_univ_sum_fin]
  have hsplit : List.finRange m = (List.finRange m).take k ++ (List.finRange m).drop k :=
    (List.take_append_drop k (List.finRange m)).symm
  nth_rw 2 [hsplit]
  rw [List.map_append, List.sum_append]
  have h1 : ((List.finRange m).take k).map (fun j => if j.val < k then g j else 0) =
      ((List.finRange m).take k).map g := by
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨idx, hidx1, hidx2⟩ := List.mem_take_iff_getElem.mp hj
    have hlt : j.val < k := by
      have : idx < min k m := by simpa using hidx1
      rw [← hidx2]
      simp [List.getElem_finRange]
      omega
    simp [hlt]
  have h2 : (((List.finRange m).drop k).map (fun j => if j.val < k then g j else 0)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨idx, hidx1, hidx2⟩ := List.mem_drop_iff_getElem.mp hj
    have hge : ¬ (j.val < k) := by
      rw [← hidx2]
      simp [List.getElem_finRange]
    simp [hge]
  rw [h1, h2, add_zero]

lemma listPosX_ofFn_take {m : ℕ} (w : Fin m → Fin 3) (k : ℕ) :
    listPosX ((List.ofFn w).take k) = posX w k := by
  rw [listPosX, posX, List.ofFn_eq_map, ← List.map_take, List.map_map]
  exact list_take_finRange_sum (fun j => dx (w j)) k

lemma listPosY_ofFn_take {m : ℕ} (w : Fin m → Fin 3) (k : ℕ) :
    listPosY ((List.ofFn w).take k) = posY w k := by
  rw [listPosY, posY, List.ofFn_eq_map, ← List.map_take, List.map_map]
  exact list_take_finRange_sum (fun j => dy (w j)) k

lemma noAdjDA_ofFn_iff {m : ℕ} (w : Fin m → Fin 3) :
    NoAdjDA (List.ofFn w) ↔
      ∀ i j : Fin m, j.val = i.val + 1 → ¬ (w i = 1 ∧ w j = 2) ∧ ¬ (w i = 2 ∧ w j = 1) := by
  rw [NoAdjDA, List.isChain_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn]
  constructor
  · intro h i j hij
    have hi : i.val + 1 < m := by omega
    have h0 := h i.val hi
    have hj : (⟨i.val + 1, hi⟩ : Fin m) = j := Fin.ext hij.symm
    simpa [hj] using h0
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl

lemma isPath_iff_isPathList {m : ℕ} (w : Fin m → Fin 3) :
    IsPath w ↔ IsPathList (List.ofFn w) := by
  simp only [IsPath, IsPathList, List.length_ofFn, ← listPosX_ofFn_take, ← listPosY_ofFn_take,
    noAdjDA_ofFn_iff]
  have htake : (List.ofFn w).take m = List.ofFn w := List.take_of_length_le (by simp)
  rw [htake]

abbrev ValidBVec (i : ℕ) : Type :=
  (j : Fin (i + 1)) → { z : ℤ // z ∈ Finset.Icc (-(j.val : ℤ)) (j.val : ℤ) }

noncomputable instance (i : ℕ) : Fintype (ValidBVec i) := Pi.instFintype

def seqWeight (i : ℕ) (b : ValidBVec i) : ℕ :=
  ∑ j : Fin i, ((b j.succ).1 - (b j.castSucc).1).toNat

open Classical in
lemma card_ValidBVec_eq_coeff_F (i : ℕ) (endB : ℤ) (d : ℕ) :
    ((Finset.univ.filter fun b : ValidBVec i =>
      (b (Fin.last i)).1 = endB ∧ seqWeight i b = d).card : ℚ) =
      Polynomial.coeff (F i endB) d := by
  induction i generalizing endB d with
  | zero =>
    have h0 : ∀ b : ValidBVec 0, (b (Fin.last 0)).1 = 0 ∧ seqWeight 0 b = 0 := by
      intro b
      have hb := (b 0).2
      simp only [Finset.mem_Icc, Fin.val_zero, Nat.cast_zero, neg_zero] at hb
      constructor
      · have : Fin.last 0 = 0 := rfl
        rw [this]; omega
      · simp [seqWeight]
    by_cases hcond : endB = 0 ∧ d = 0
    · rcases hcond with ⟨rfl, rfl⟩
      have hu : Finset.univ.filter (fun b : ValidBVec 0 => (b (Fin.last 0)).1 = 0 ∧ seqWeight 0 b = 0) =
          Finset.univ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact h0 b
      rw [hu, Finset.card_univ]
      have hcard : Fintype.card (ValidBVec 0) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨fun _ => ⟨0, by simp⟩, fun b => ?_⟩
        funext j
        have hj := j.2
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        have hb := (b 0).2
        simp only [Finset.mem_Icc, Fin.val_zero, Nat.cast_zero, neg_zero] at hb
        ext
        change (b 0).1 = 0
        omega
      rw [hcard]
      simp [F]
    · have hempty : Finset.univ.filter (fun b : ValidBVec 0 => (b (Fin.last 0)).1 = endB ∧ seqWeight 0 b = d) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        apply hcond
        have := h0 b
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      push Not at hcond
      by_cases he : endB = 0
      · subst he
        have hd0 : d ≠ 0 := hcond rfl
        rw [F, if_pos rfl, Polynomial.coeff_one]
        simp [hd0]
      · simp [F, he]
  | succ i ih =>
    by_cases hle : endB.natAbs ≤ i + 1
    · have hm : endB ∈ Finset.Icc (-(i + 1 : ℤ)) (i + 1 : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      let bEnd : { z : ℤ // z ∈ Finset.Icc (-(↑(i + 1) : ℤ)) (↑(i + 1) : ℤ) } :=
        ⟨endB, by simpa using hm⟩
      let S := Finset.univ.filter fun b : ValidBVec (i + 1) =>
        (b (Fin.last (i + 1))).1 = endB ∧ seqWeight (i + 1) b = d
      let T := Finset.univ.filter fun b : ValidBVec i =>
        seqWeight i b + (endB - (b (Fin.last i)).1).toNat = d
      have heqCard : S.card = T.card := by
        refine Finset.card_bij (fun b _ => fun j => ⟨(b j.castSucc).1, by
            have hj := (b j.castSucc).2
            simp only [Fin.val_castSucc] at hj
            exact hj⟩) ?_ ?_ ?_
        · intro b hb
          dsimp only [S] at hb
          rw [Finset.mem_filter] at hb
          rcases hb.2 with ⟨hlast, hw⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          have hw_split : seqWeight (i + 1) b =
              seqWeight i (fun j => ⟨(b j.castSucc).1, by
                have hj := (b j.castSucc).2
                simp only [Fin.val_castSucc] at hj
                exact hj⟩) +
                ((b (Fin.last (i + 1))).1 - (b (Fin.last i).castSucc).1).toNat := by
            simp only [seqWeight, Fin.sum_univ_castSucc]
            rfl
          rw [hw_split, hlast] at hw
          exact hw
        · intro b1 hb1 b2 hb2 h
          dsimp only [S] at hb1 hb2
          rw [Finset.mem_filter] at hb1 hb2
          funext j
          induction j using Fin.lastCases with
          | cast k =>
            have hk := congrFun h k
            ext
            exact congrArg Subtype.val hk
          | last =>
            ext
            rw [hb1.2.1, hb2.2.1]
        · intro b0 hb0
          dsimp only [T] at hb0
          rw [Finset.mem_filter] at hb0
          let b' : ValidBVec (i + 1) := Fin.snoc
            (fun j : Fin (i + 1) => ⟨(b0 j).1, by
              have hb := (b0 j).2
              simp only [Fin.val_castSucc]
              exact hb⟩)
            bEnd
          have hb'_snoc : ∀ k : Fin (i + 1), (b' k.castSucc).1 = (b0 k).1 := by
            intro k; simp [b', Fin.snoc_castSucc]
          have hb'_last : (b' (Fin.last (i + 1))).1 = endB := by
            simp [b', Fin.snoc_last, bEnd]
          refine ⟨b', ?_, ?_⟩
          · dsimp only [S]
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, hb'_last, ?_⟩
            have hw_split : seqWeight (i + 1) b' =
                seqWeight i b0 + ((b' (Fin.last (i + 1))).1 - (b' (Fin.last i).castSucc).1).toNat := by
              simp only [seqWeight, Fin.sum_univ_castSucc]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj1 : j.castSucc.succ = j.succ.castSucc := rfl
              rw [hj1, hb'_snoc, hb'_snoc]
            rw [hw_split, hb'_last, hb'_snoc]
            exact hb0.2
          · funext k
            ext
            exact hb'_snoc k
      have hT_part : (T.card : ℚ) = ∑ bp ∈ Finset.Icc (-(i : ℤ)) i,
          if (endB - bp).toNat ≤ d then
            ((Finset.univ.filter fun b : ValidBVec i =>
              (b (Fin.last i)).1 = bp ∧ seqWeight i b = d - (endB - bp).toNat).card : ℚ)
          else 0 := by
        have hpart : T.card = ∑ bp ∈ Finset.Icc (-(i : ℤ)) i,
            (Finset.univ.filter fun b : ValidBVec i =>
              (b (Fin.last i)).1 = bp ∧ seqWeight i b + (endB - bp).toNat = d).card := by
          have hmem : ∀ b ∈ T, (b (Fin.last i)).1 ∈ Finset.Icc (-(i : ℤ)) i := by
            intro b _
            have hb := (b (Fin.last i)).2
            simp only [Fin.val_last] at hb
            exact hb
          rw [Finset.card_eq_sum_card_fiberwise hmem]
          refine Finset.sum_congr rfl fun bp _ => ?_
          congr 1
          ext b
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, rfl⟩
            exact ⟨rfl, h1⟩
          · rintro ⟨rfl, h1⟩
            exact ⟨h1, rfl⟩
        rw [hpart, Nat.cast_sum]
        refine Finset.sum_congr rfl fun bp _ => ?_
        by_cases hdle : (endB - bp).toNat ≤ d
        · rw [if_pos hdle]
          congr 2
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · rw [if_neg hdle]
          have hem : (Finset.univ.filter fun b : ValidBVec i =>
              (b (Fin.last i)).1 = bp ∧ seqWeight i b + (endB - bp).toNat = d) = ∅ := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            omega
          rw [hem, Finset.card_empty, Nat.cast_zero]
      rw [heqCard, hT_part]
      simp only [F, hle, ↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
      refine Finset.sum_congr rfl fun bp _ => ?_
      by_cases hdle : (endB - bp).toNat ≤ d
      · rw [if_pos hdle, if_pos hdle, ih bp (d - (endB - bp).toNat)]
      · rw [if_neg hdle, if_neg hdle]
    · have hempty : Finset.univ.filter (fun b : ValidBVec (i + 1) =>
          (b (Fin.last (i + 1))).1 = endB ∧ seqWeight (i + 1) b = d) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have hb := (b (Fin.last (i + 1))).2
        simp only [Finset.mem_Icc, Fin.val_last, h.1] at hb
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      simp [F, hle]

-- Forward and backward maps between ValidBVec and IsPathList
def seg (d : ℤ) : List (Fin 3) :=
  if 0 ≤ d then List.replicate d.toNat 1 else List.replicate (-d).toNat 2

lemma zero_notMem_seg (d : ℤ) : (0 : Fin 3) ∉ seg d := by
  dsimp only [seg]
  split_ifs with h
  · intro hm; obtain ⟨_, h1⟩ := List.mem_replicate.mp hm; exact absurd h1 (by decide)
  · intro hm; obtain ⟨_, h2⟩ := List.mem_replicate.mp hm; exact absurd h2 (by decide)

lemma seg_count_zero (d : ℤ) : (seg d).count 0 = 0 :=
  List.count_eq_zero.mpr (zero_notMem_seg d)

lemma seg_count_one (d : ℤ) : (seg d).count 1 = d.toNat := by
  dsimp only [seg]
  split_ifs with h
  · simp
  · rw [List.count_eq_zero.mpr]
    · omega
    · intro hm; obtain ⟨_, h1⟩ := List.mem_replicate.mp hm; exact absurd h1 (by decide)

lemma seg_count_two (d : ℤ) : (seg d).count 2 = (-d).toNat := by
  dsimp only [seg]
  split_ifs with h
  · rw [List.count_eq_zero.mpr]
    · omega
    · intro hm; obtain ⟨_, h2⟩ := List.mem_replicate.mp hm; exact absurd h2 (by decide)
  · simp

lemma seg_count_diff (d : ℤ) : ((seg d).count 1 : ℤ) - ((seg d).count 2 : ℤ) = d := by
  rw [seg_count_one, seg_count_two]
  omega

lemma seg_noAdjDA (d : ℤ) : NoAdjDA (seg d) := by
  dsimp only [seg, NoAdjDA]
  split_ifs
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_replicate]
    decide
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_replicate]
    decide

def bSeqToList (m : ℕ) (b : ValidBVec m) : List (Fin 3) :=
  ((List.finRange m).map fun j => 0 :: seg ((b j.succ).1 - (b j.castSucc).1)).flatten

lemma bSeqToList_count_zero (m : ℕ) (b : ValidBVec m) :
    (bSeqToList m b).count 0 = m := by
  rw [bSeqToList, List.count_flatten]
  simp only [List.map_map, Function.comp_def]
  have hmap : ((List.finRange m).map (fun x => List.count 0 (0 :: seg ((b x.succ).1 - (b x.castSucc).1)))) =
      List.replicate m 1 := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_replicate, List.count_cons, beq_self_eq_true, ↓reduceIte,
      seg_count_zero]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]

lemma bSeqToList_count_one (m : ℕ) (b : ValidBVec m) :
    (bSeqToList m b).count 1 = seqWeight m b := by
  rw [bSeqToList, List.count_flatten, seqWeight, finset_univ_sum_fin]
  simp only [List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.count_cons, if_neg (by decide), add_zero, seg_count_one]

lemma sum_fin_diff (m : ℕ) (f : Fin (m + 1) → ℤ) :
    ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsub : (∑ x : Fin m, (f x.castSucc.succ - f x.castSucc.castSucc)) =
        f (Fin.last m).castSucc - f 0 := ih (fun k => f k.castSucc)
    rw [hsub]
    have h2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [h2]
    ring

lemma bSeqToList_count_diff (m : ℕ) (b : ValidBVec m) :
    ((bSeqToList m b).count 1 : ℤ) - ((bSeqToList m b).count 2 : ℤ) = (b (Fin.last m)).1 := by
  rw [bSeqToList, List.count_flatten, List.count_flatten]
  simp only [List.map_map, Function.comp_def]
  have hb0 : (b 0).1 = 0 := by
    have := (b 0).2
    simp only [Finset.mem_Icc, Fin.val_zero, Nat.cast_zero, neg_zero] at this
    omega
  have hsum := sum_fin_diff m (fun j : Fin (m + 1) => (b j).1)
  rw [hb0, sub_zero] at hsum
  rw [← hsum, finset_univ_sum_fin]
  induction (List.finRange m) with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have hdiff : ((List.count 1 (0 :: seg ((b j.succ).1 - (b j.castSucc).1)) : ℤ) -
        (List.count 2 (0 :: seg ((b j.succ).1 - (b j.castSucc).1)) : ℤ)) =
        (b j.succ).1 - (b j.castSucc).1 := by
      rw [List.count_cons, if_neg (by decide), add_zero,
          List.count_cons, if_neg (by decide), add_zero, seg_count_diff]
    linarith [ih]

lemma noAdjDA_append_zero {l1 l2 : List (Fin 3)} (h1 : NoAdjDA l1) (h2 : NoAdjDA l2) :
    NoAdjDA (l1 ++ 0 :: l2) := by
  dsimp only [NoAdjDA] at h1 h2 ⊢
  rw [List.isChain_append]
  refine ⟨h1, ?_, ?_⟩
  · exact List.isChain_cons.mpr ⟨fun _ _ => by simp, h2⟩
  · intro x _ y hy
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hy
    simp

lemma listPosX_flatten (L : List (List (Fin 3))) :
    listPosX L.flatten = (L.map listPosX).sum := by
  induction L with
  | nil => simp [listPosX]
  | cons xs xss ih => simp [listPosX_append, ih]

lemma listPosY_flatten (L : List (List (Fin 3))) :
    listPosY L.flatten = (L.map listPosY).sum := by
  induction L with
  | nil => simp [listPosY]
  | cons xs xss ih => simp [listPosY_append, ih]

lemma listPosX_cons_seg (d : ℤ) :
    listPosX (0 :: seg d) = 1 + d := by
  rw [listPosX_count]
  simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
    seg_count_zero, seg_count_one, seg_count_two]
  have h01 : ((0 : Fin 3) == 1) = false := by decide
  have h02 : ((0 : Fin 3) == 2) = false := by decide
  simp only [h01, h02]
  omega

lemma listPosY_cons_seg (d : ℤ) :
    listPosY (0 :: seg d) = 1 - d := by
  rw [listPosY_count]
  simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
    seg_count_zero, seg_count_one, seg_count_two]
  have h01 : ((0 : Fin 3) == 1) = false := by decide
  have h02 : ((0 : Fin 3) == 2) = false := by decide
  simp only [h01, h02]
  omega

lemma bSeqToList_isPathList (m : ℕ) (b : ValidBVec m) (hm : (b (Fin.last m)).1 = m) :
    IsPathList (bSeqToList m b) := by
  have hNoAdj : NoAdjDA (bSeqToList m b) := by
    suffices h : ∀ (segs : List (List (Fin 3))), (∀ s ∈ segs, NoAdjDA s) →
        NoAdjDA ((segs.map (0 :: ·)).flatten) by
      have hrew : bSeqToList m b =
          (((List.finRange m).map fun j => seg ((b j.succ).1 - (b j.castSucc).1)).map (0 :: ·)).flatten := by
        simp [bSeqToList, List.map_map]; rfl
      rw [hrew]
      apply h
      intro s hs
      rw [List.mem_map] at hs
      obtain ⟨j, _, rfl⟩ := hs
      exact seg_noAdjDA _
    intro segs hsegs
    induction segs with
    | nil => simp [NoAdjDA]
    | cons s rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.cons_append]
      have hs : NoAdjDA s := hsegs s (by simp)
      have hrest : NoAdjDA ((rest.map (0 :: ·)).flatten) := ih (fun t ht => hsegs t (by simp [ht]))
      have h0s : NoAdjDA (0 :: s) := List.isChain_cons.mpr ⟨fun _ _ => by simp, hs⟩
      cases rest with
      | nil => simpa using h0s
      | cons s2 rest2 =>
        simp only [List.map_cons, List.flatten_cons, List.cons_append] at hrest ⊢
        exact noAdjDA_append_zero h0s (List.isChain_cons.mp hrest).2
  have hposY : listPosY (bSeqToList m b) = 0 := by
    rw [listPosY_count, bSeqToList_count_zero]
    have hd := bSeqToList_count_diff m b
    rw [hm] at hd
    omega
  have hpref : ∀ (j : ℕ) (hj : j ≤ m),
      ∀ (k : ℕ) (hk : k ≤ (((List.finRange m).take j).map fun r => 0 :: seg ((b r.succ).1 - (b r.castSucc).1)).flatten.length),
        0 ≤ listPosX ((((List.finRange m).take j).map fun r => 0 :: seg ((b r.succ).1 - (b r.castSucc).1)).flatten.take k) ∧
        0 ≤ listPosY ((((List.finRange m).take j).map fun r => 0 :: seg ((b r.succ).1 - (b r.castSucc).1)).flatten.take k) := by
    intro j
    induction j with
    | zero =>
      intro _ k hk
      simp only [List.take_zero, List.map_nil, List.flatten_nil, List.length_nil] at hk
      have : k = 0 := by omega
      subst this
      simp [listPosX, listPosY]
    | succ j ih =>
      intro hj k hk
      have htake : (List.finRange m).take (j + 1) =
          (List.finRange m).take j ++ [⟨j, hj⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [List.getElem_finRange]
      set pref := (((List.finRange m).take j).map fun r => 0 :: seg ((b r.succ).1 - (b r.castSucc).1)).flatten
      set d := (b ⟨j + 1, by omega⟩).1 - (b ⟨j, by omega⟩).1
      set cur := 0 :: seg d
      have hfull : (((List.finRange m).take (j + 1)).map fun r =>
            0 :: seg ((b r.succ).1 - (b r.castSucc).1)).flatten = pref ++ cur := by
        rw [htake, List.map_append, List.flatten_append]
        simp [pref, cur, d]
      rw [hfull] at hk ⊢
      by_cases hle : k ≤ pref.length
      · rw [List.take_append_of_le_length hle]
        exact ih (by omega) k hle
      · have hgt : pref.length < k := by omega
        rw [List.take_append]
        have hdrop0 : pref.take k = pref := List.take_of_length_le (by omega)
        rw [hdrop0, listPosX_append, listPosY_append]
        have hpref_xy : ∀ (r : ℕ) (hr : r ≤ m),
            listPosX ((((List.finRange m).take r).map fun u => 0 :: seg ((b u.succ).1 - (b u.castSucc).1)).flatten) =
              (r : ℤ) + (b ⟨r, by omega⟩).1 ∧
            listPosY ((((List.finRange m).take r).map fun u => 0 :: seg ((b u.succ).1 - (b u.castSucc).1)).flatten) =
              (r : ℤ) - (b ⟨r, by omega⟩).1 := by
          intro r
          induction r with
          | zero =>
            intro _
            have hb0 := (b 0).2
            simp only [Finset.mem_Icc, Fin.val_zero, Nat.cast_zero, neg_zero] at hb0
            have hz : (b ⟨0, by omega⟩).1 = 0 := by
              change (b 0).1 = 0; omega
            simp only [List.take_zero, List.map_nil, List.flatten_nil, listPosX, listPosY, List.map_nil,
              List.sum_nil, Nat.cast_zero, zero_add, zero_sub, hz, neg_zero, and_self]
          | succ r ihr =>
            intro hr
            have htr : (List.finRange m).take (r + 1) = (List.finRange m).take r ++ [⟨r, hr⟩] := by
              rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
              simp [List.getElem_finRange]
            rw [htr, List.map_append, List.flatten_append, listPosX_append, listPosY_append]
            obtain ⟨ihx, ihy⟩ := ihr (by omega)
            rw [ihx, ihy]
            simp only [List.map_singleton, List.flatten_cons, List.flatten_nil, List.append_nil]
            change ((r : ℤ) + (b ⟨r, by omega⟩).1) + listPosX (0 :: seg ((b ⟨r + 1, by omega⟩).1 - (b ⟨r, by omega⟩).1)) = _ ∧
              ((r : ℤ) - (b ⟨r, by omega⟩).1) + listPosY (0 :: seg ((b ⟨r + 1, by omega⟩).1 - (b ⟨r, by omega⟩).1)) = _
            rw [listPosX_cons_seg, listPosY_cons_seg]
            constructor <;> push_cast <;> ring
        obtain ⟨hpx_pref, hpy_pref⟩ := hpref_xy j (by omega)
        change listPosX (((List.finRange m).take j).map fun r => 0 :: seg ((b r.succ).1 - (b r.castSucc).1)).flatten = _ at hpx_pref
        change listPosY (((List.finRange m).take j).map fun r => 0 :: seg ((b r.succ).1 - (b r.castSucc).1)).flatten = _ at hpy_pref
        have hpx_val : listPosX pref = (j : ℤ) + (b ⟨j, by omega⟩).1 := hpx_pref
        have hpy_val : listPosY pref = (j : ℤ) - (b ⟨j, by omega⟩).1 := hpy_pref
        set s := k - pref.length - 1
        have hcur_take : cur.take (k - pref.length) = 0 :: (seg d).take s := by
          have hk1 : k - pref.length = s + 1 := by omega
          rw [hk1]
          rfl
        have hs_le : s ≤ (seg d).length := by
          have hcl : cur.length = 1 + (seg d).length := by simp [cur]; omega
          rw [List.length_append] at hk
          omega
        have hbj := (b ⟨j, by omega⟩).2
        have hbj1 := (b ⟨j + 1, by omega⟩).2
        simp only [Finset.mem_Icc] at hbj hbj1
        rw [hcur_take, hpx_val, hpy_val]
        dsimp only [seg] at hs_le ⊢
        split_ifs at hs_le ⊢ with hd0
        · simp only [List.length_replicate] at hs_le
          rw [List.take_replicate, min_eq_left hs_le]
          have hrep1 : List.replicate s (1 : Fin 3) = seg (s : ℤ) := by
            dsimp only [seg]; rw [if_pos (by omega), Int.toNat_natCast]
          rw [hrep1, listPosX_cons_seg, listPosY_cons_seg]
          omega
        · simp only [List.length_replicate] at hs_le
          rw [List.take_replicate, min_eq_left hs_le]
          have hrep2 : List.replicate s (2 : Fin 3) = seg (-(s : ℤ)) := by
            cases s with
            | zero => simp [seg]
            | succ s' =>
              dsimp only [seg]
              rw [if_neg (by omega), neg_neg, Int.toNat_natCast]
          rw [hrep2, listPosX_cons_seg, listPosY_cons_seg]
          omega
  refine ⟨?_, hposY, hNoAdj⟩
  intro k hk
  have htake_all : (List.finRange m).take m = List.finRange m :=
    List.take_of_length_le (by simp)
  have hk' := hpref m le_rfl k (by simpa [bSeqToList, htake_all] using hk)
  simpa [bSeqToList, htake_all] using hk'

lemma bSeqToList_length_of_last {m n : ℕ} (b : ValidBVec m)
    (hm : (b (Fin.last m)).1 = m) (hw : seqWeight m b = n) :
    (bSeqToList m b).length = 2 * n := by
  have hp := (bSeqToList_isPathList m b hm).2.1
  rw [listPosY_count] at hp
  rw [length_eq_count_add]
  have hc1 := bSeqToList_count_one m b
  omega

lemma length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    split_ifs
    · exact le_trans ih (by simp)
    · simp

def splitZero : List (Fin 3) → List (List (Fin 3))
  | [] => []
  | 0 :: xs => xs.takeWhile (· != 0) :: splitZero (xs.dropWhile (· != 0))
  | _ :: xs => splitZero xs
termination_by l => l.length
decreasing_by
  · have := length_dropWhile_le (fun x : Fin 3 => x != 0) xs
    simp only [List.length_cons]
    omega
  · simp

lemma splitZero_cons_ne (x : Fin 3) (hx : x ≠ 0) (xs : List (Fin 3)) :
    splitZero (x :: xs) = splitZero xs := by
  fin_cases x
  · exact absurd rfl hx
  · simp [splitZero]
  · simp [splitZero]

lemma mem_takeWhile_bne_zero (l : List (Fin 3)) {x : Fin 3}
    (hx : x ∈ l.takeWhile (· != 0)) : x ≠ 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with hy
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using hy
      · exact ih hx
    · simp at hx

lemma splitZero_notMem_zero (l : List (Fin 3)) :
    ∀ s ∈ splitZero l, (0 : Fin 3) ∉ s := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ len ih =>
    cases l with
    | nil => simp [splitZero]
    | cons x xs =>
      by_cases hx : x = 0
      · subst hx
        simp only [splitZero, List.mem_cons]
        rintro s (rfl | hs)
        · intro hmem
          exact absurd rfl (mem_takeWhile_bne_zero xs hmem)
        · refine ih (xs.dropWhile (· != 0)).length ?_ _ rfl s hs
          have := length_dropWhile_le (fun y : Fin 3 => y != 0) xs
          simp [← hn]; omega
      · rw [splitZero_cons_ne x hx xs]
        intro s hs
        exact ih xs.length (by simp [← hn]) xs rfl s hs

lemma splitZero_flatten_eq (l : List (Fin 3)) (hhead : l = [] ∨ ∃ xs, l = 0 :: xs) :
    ((splitZero l).map (0 :: ·)).flatten = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ len ih =>
    rcases hhead with rfl | ⟨xs, rfl⟩
    · simp [splitZero]
    · simp only [splitZero, List.map_cons, List.flatten_cons, List.cons_append]
      congr 1
      set s := xs.takeWhile (· != 0)
      set t := xs.dropWhile (· != 0)
      have hst : s ++ t = xs := List.takeWhile_append_dropWhile
      have ht_head : t = [] ∨ ∃ ys, t = 0 :: ys := by
        cases ht : t with
        | nil => exact Or.inl rfl
        | cons y ys =>
          have hnot := List.head?_dropWhile_not (p := fun z : Fin 3 => z != 0) (l := xs)
          rw [show xs.dropWhile (fun z : Fin 3 => z != 0) = y :: ys from ht] at hnot
          have hy0 : y = 0 := by simpa using hnot
          subst hy0
          exact Or.inr ⟨ys, rfl⟩
      have ih_t : ((splitZero t).map (0 :: ·)).flatten = t := by
        refine ih t.length ?_ t ht_head rfl
        have := length_dropWhile_le (fun z : Fin 3 => z != 0) xs
        simp [← hn]; omega
      rw [ih_t, hst]

lemma isPathList_head_zero (l : List (Fin 3)) (hl : IsPathList l) :
    l = [] ∨ ∃ xs, l = 0 :: xs := by
  cases l with
  | nil => exact Or.inl rfl
  | cons x xs =>
    right
    have h1 := hl.1 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero] at h1
    fin_cases x
    · exact ⟨xs, rfl⟩
    · exfalso
      have hy := h1.2
      simp [listPosY, dy] at hy
    · exfalso
      have hx := h1.1
      simp [listPosX, dx] at hx

lemma splitZero_flatten_map (segs : List (List (Fin 3)))
    (h0 : ∀ s ∈ segs, (0 : Fin 3) ∉ s) :
    splitZero ((segs.map (0 :: ·)).flatten) = segs := by
  induction segs with
  | nil => simp [splitZero]
  | cons s rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.cons_append]
    set tail := (rest.map (0 :: ·)).flatten
    have hs0 : ∀ x ∈ s, x ≠ (0 : Fin 3) := fun x hx h => h0 s (by simp) (h ▸ hx)
    have htail : tail = [] ∨ ∃ r, tail = 0 :: r := by
      cases rest with
      | nil => exact Or.inl rfl
      | cons s2 rest2 => exact Or.inr ⟨s2 ++ (rest2.map (0 :: ·)).flatten, by simp [tail]⟩
    have htd : ∀ (u : List (Fin 3)), (∀ x ∈ u, x ≠ (0 : Fin 3)) →
        (u ++ tail).takeWhile (· != 0) = u ∧ (u ++ tail).dropWhile (· != 0) = tail := by
      intro u hu
      induction u with
      | nil =>
        rcases htail with ht | ⟨r, ht⟩ <;> simp [ht]
      | cons x xs ihu =>
        have hx : (x != (0 : Fin 3)) = true := by simpa using hu x (by simp)
        obtain ⟨ih1, ih2⟩ := ihu (fun y hy => hu y (by simp [hy]))
        simp [hx, ih1, ih2]
    obtain ⟨htw, hdw⟩ := htd s hs0
    simp only [splitZero, htw, hdw]
    congr 1
    exact ih (fun t ht => h0 t (by simp [ht]))

lemma noAdjDA_drop {l : List (Fin 3)} (h : NoAdjDA l) (k : ℕ) : NoAdjDA (l.drop k) := by
  rw [NoAdjDA, List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have h1 := h (k + i) (by omega)
  simpa [Nat.add_assoc] using h1

lemma noAdjDA_take {l : List (Fin 3)} (h : NoAdjDA l) (k : ℕ) : NoAdjDA (l.take k) := by
  rw [NoAdjDA, List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact h i (by omega)

lemma splitZero_noAdjDA (l : List (Fin 3)) (hl : NoAdjDA l) :
    ∀ s ∈ splitZero l, NoAdjDA s := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ len ih =>
    cases l with
    | nil => simp [splitZero]
    | cons x xs =>
      have hxs : NoAdjDA xs := by simpa using noAdjDA_drop hl 1
      by_cases hx : x = 0
      · subst hx
        simp only [splitZero, List.mem_cons]
        rintro s (rfl | hs)
        · rw [List.takeWhile_eq_take_findIdx_not]
          exact noAdjDA_take hxs _
        · refine ih (xs.dropWhile (· != 0)).length ?_ _ ?_ rfl s hs
          · have := length_dropWhile_le (fun y : Fin 3 => y != 0) xs
            simp [← hn]; omega
          · rw [List.dropWhile_eq_drop_findIdx_not]
            exact noAdjDA_drop hxs _
      · rw [splitZero_cons_ne x hx xs]
        exact ih xs.length (by simp [← hn]) xs hxs rfl

lemma seg_eq_of_noAdjDA (s : List (Fin 3)) (h0 : (0 : Fin 3) ∉ s) (hno : NoAdjDA s) :
    s = seg ((s.count 1 : ℤ) - (s.count 2 : ℤ)) := by
  suffices h : (∀ x ∈ s, x = 1) ∨ (∀ x ∈ s, x = 2) by
    rcases h with h1 | h2
    · have hs : s = List.replicate s.length 1 := List.eq_replicate_iff.mpr ⟨rfl, h1⟩
      have hc1 : s.count 1 = s.length := by rw [hs, List.count_replicate]; simp
      have hc2 : s.count 2 = 0 := List.count_eq_zero.mpr (fun hm => by have := h1 2 hm; cases this)
      rw [hc1, hc2, Int.ofNat_zero, sub_zero]
      dsimp only [seg]
      rw [if_pos (by omega), Int.toNat_natCast]
      exact hs
    · have hs : s = List.replicate s.length 2 := List.eq_replicate_iff.mpr ⟨rfl, h2⟩
      have hc1 : s.count 1 = 0 := List.count_eq_zero.mpr (fun hm => by have := h2 1 hm; cases this)
      have hc2 : s.count 2 = s.length := by rw [hs, List.count_replicate]; simp
      rw [hc1, hc2, Int.ofNat_zero, zero_sub]
      cases hlen : s.length with
      | zero =>
        rw [List.length_eq_zero_iff.mp hlen]
        simp [seg]
      | succ k =>
        dsimp only [seg]
        rw [if_neg (by omega), neg_neg, Int.toNat_natCast, ← hlen]
        exact hs
  induction s with
  | nil => exact Or.inl (fun _ hx => by simp at hx)
  | cons x xs ih =>
    have h0xs : (0 : Fin 3) ∉ xs := fun hx => h0 (by simp [hx])
    have hnoxs : NoAdjDA xs := by simpa using noAdjDA_drop hno 1
    rcases ih h0xs hnoxs with h1 | h2
    · fin_cases x
      · exact absurd (by simp : (0 : Fin 3) ∈ 0 :: xs) h0
      · exact Or.inl (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy <;> [rfl; exact h1 y hy])
      · cases xs with
        | nil => exact Or.inr (fun y hy => by simp at hy; subst hy; rfl)
        | cons y ys =>
          exfalso
          have hy1 : y = 1 := h1 y (by simp)
          rw [NoAdjDA, List.isChain_cons_cons] at hno
          exact hno.1.2 ⟨rfl, hy1⟩
    · fin_cases x
      · exact absurd (by simp : (0 : Fin 3) ∈ 0 :: xs) h0
      · cases xs with
        | nil => exact Or.inl (fun y hy => by simp at hy; subst hy; rfl)
        | cons y ys =>
          exfalso
          have hy2 : y = 2 := h2 y (by simp)
          rw [NoAdjDA, List.isChain_cons_cons] at hno
          exact hno.1.1 ⟨rfl, hy2⟩
      · exact Or.inr (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy <;> [rfl; exact h2 y hy])

lemma seg_count_one_of_eq (s : List (Fin 3)) (h : s = seg ((s.count 1 : ℤ) - (s.count 2 : ℤ))) :
    ((s.count 1 : ℤ) - (s.count 2 : ℤ)).toNat = s.count 1 := by
  have h1 := congrArg (List.count 1) h
  rw [seg_count_one] at h1
  exact h1.symm

lemma isPathList_count_zero {l : List (Fin 3)} (hl : IsPathList l) :
    l.count 0 = (splitZero l).length := by
  have hfl := splitZero_flatten_eq l (isPathList_head_zero l hl)
  nth_rw 1 [← hfl]
  rw [List.count_flatten]
  simp only [List.map_map, Function.comp_def]
  have hmap : ((splitZero l).map fun s => (0 :: s).count 0) = List.replicate (splitZero l).length 1 := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_replicate, List.count_cons, beq_self_eq_true, ↓reduceIte]
    have hmem : (splitZero l)[i]'(by simpa using hi1) ∈ splitZero l := List.getElem_mem _
    have h0 : (0 : Fin 3) ∉ (splitZero l)[i]'(by simpa using hi1) := splitZero_notMem_zero l _ hmem
    rw [List.count_eq_zero.mpr h0]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]

lemma isPathList_seg_mem {l : List (Fin 3)} (hl : IsPathList l) (s : List (Fin 3)) (hs : s ∈ splitZero l) :
    s = seg ((s.count 1 : ℤ) - (s.count 2 : ℤ)) :=
  seg_eq_of_noAdjDA s (splitZero_notMem_zero l s hs) (splitZero_noAdjDA l hl.2.2 s hs)

lemma isPathList_prefix_bounds {l : List (Fin 3)} (hl : IsPathList l)
    (j : ℕ) (hj : j ≤ (splitZero l).length) :
    (∑ t ∈ range j, if ht : t < (splitZero l).length then
        (((splitZero l)[t].count 1 : ℤ) - ((splitZero l)[t].count 2 : ℤ)) else 0)
      ∈ Finset.Icc (-(j : ℤ)) (j : ℤ) := by
  set segs := splitZero l
  set pref := ((segs.take j).map (0 :: ·)).flatten
  have hfl : l = (segs.map (0 :: ·)).flatten := (splitZero_flatten_eq l (isPathList_head_zero l hl)).symm
  have hpref_take : l.take pref.length = pref := by
    have hsplit : segs = segs.take j ++ segs.drop j := (List.take_append_drop j segs).symm
    rw [hfl]
    nth_rw 1 [hsplit]
    rw [List.map_append, List.flatten_append, List.take_left']
    rfl
  have hle_len : pref.length ≤ l.length := by
    have := congrArg List.length hpref_take
    rw [List.length_take] at this
    omega
  have hbd := hl.1 pref.length hle_len
  rw [hpref_take] at hbd
  have hxy : ∀ (r : ℕ) (hr : r ≤ segs.length),
      listPosX (((segs.take r).map (0 :: ·)).flatten) =
        (r : ℤ) + ∑ t ∈ range r, (if ht : t < segs.length then
          ((segs[t].count 1 : ℤ) - (segs[t].count 2 : ℤ)) else 0) ∧
      listPosY (((segs.take r).map (0 :: ·)).flatten) =
        (r : ℤ) - ∑ t ∈ range r, (if ht : t < segs.length then
          ((segs[t].count 1 : ℤ) - (segs[t].count 2 : ℤ)) else 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [listPosX, listPosY]
    | succ r ihr =>
      intro hr
      have htr : segs.take (r + 1) = segs.take r ++ [segs[r]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
      rw [htr, List.map_append, List.flatten_append, listPosX_append, listPosY_append]
      obtain ⟨ihx, ihy⟩ := ihr (by omega)
      rw [ihx, ihy]
      simp only [List.map_singleton, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hs := isPathList_seg_mem hl segs[r] (List.getElem_mem _)
      have hpxr : listPosX (0 :: segs[r]) = 1 + ((segs[r].count 1 : ℤ) - (segs[r].count 2 : ℤ)) := by
        nth_rw 1 [hs]; exact listPosX_cons_seg _
      have hpyr : listPosY (0 :: segs[r]) = 1 - ((segs[r].count 1 : ℤ) - (segs[r].count 2 : ℤ)) := by
        nth_rw 1 [hs]; exact listPosY_cons_seg _
      rw [hpxr, hpyr, Finset.sum_range_succ, dif_pos (by omega)]
      constructor <;> push_cast <;> ring
  obtain ⟨hx, hy⟩ := hxy j hj
  rw [hx, hy] at hbd
  simp only [Finset.mem_Icc]
  omega

def listToB {n : ℕ} (p : { l : List (Fin 3) // IsPathList l ∧ l.length = 2 * n }) :
    (m : Fin (n + 1)) × { b : ValidBVec m.1 // (b (Fin.last m.1)).1 = m.1 ∧ seqWeight m.1 b = n } :=
  let l := p.1
  let hl := p.2.1
  let hlen := p.2.2
  let segs := splitZero l
  let m := segs.length
  let hm_le : m ≤ n := by
    have hc0 : l.count 0 = m := isPathList_count_zero hl
    have hy : listPosY l = 0 := hl.2.1
    rw [listPosY_count] at hy
    have hlen' : l.length = l.count 0 + l.count 1 + l.count 2 := length_eq_count_add l
    rw [hlen] at hlen'
    omega
  let b : ValidBVec m := fun j =>
    ⟨∑ t ∈ range j.1, if ht : t < segs.length then ((segs[t].count 1 : ℤ) - (segs[t].count 2 : ℤ)) else 0,
     isPathList_prefix_bounds hl j.1 (by simpa [m] using Nat.le_of_lt_succ j.2)⟩
  have hlast : (b (Fin.last m)).1 = m := by
    have hy : listPosY l = 0 := hl.2.1
    have hfl : l = (segs.map (0 :: ·)).flatten := (splitZero_flatten_eq l (isPathList_head_zero l hl)).symm
    have hy' : listPosY l = (m : ℤ) - (b (Fin.last m)).1 := by
      have hm_take : segs.take m = segs := List.take_length
      have hsub : ∀ (r : ℕ) (hr : r ≤ segs.length),
          listPosY (((segs.take r).map (0 :: ·)).flatten) =
            (r : ℤ) - ∑ t ∈ range r, (if ht : t < segs.length then
              ((segs[t].count 1 : ℤ) - (segs[t].count 2 : ℤ)) else 0) := by
        intro r
        induction r with
        | zero => intro _; simp [listPosY]
        | succ r ihr =>
          intro hr
          have htr : segs.take (r + 1) = segs.take r ++ [segs[r]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
          rw [htr, List.map_append, List.flatten_append, listPosY_append, ihr (by omega)]
          simp only [List.map_singleton, List.flatten_cons, List.flatten_nil, List.append_nil]
          have hs := isPathList_seg_mem hl segs[r] (List.getElem_mem _)
          have hpyr : listPosY (0 :: segs[r]) = 1 - ((segs[r].count 1 : ℤ) - (segs[r].count 2 : ℤ)) := by
            nth_rw 1 [hs]; exact listPosY_cons_seg _
          rw [hpyr, Finset.sum_range_succ, dif_pos (by omega)]
          push_cast; ring
      have hval := hsub m le_rfl
      rw [hm_take, ← hfl] at hval
      exact hval
    omega
  have hw : seqWeight m b = n := by
    have hc1 : l.count 1 = n := by
      have hy : listPosY l = 0 := hl.2.1
      rw [listPosY_count] at hy
      have hlen' : l.length = l.count 0 + l.count 1 + l.count 2 := length_eq_count_add l
      rw [hlen] at hlen'
      omega
    have hsum1 : seqWeight m b = l.count 1 := by
      rw [seqWeight]
      have hd : ∀ j : Fin m,
          ((b j.succ).1 - (b j.castSucc).1).toNat = (segs[j.1]'(j.2)).count 1 := by
        intro j
        have hstep : (b j.succ).1 - (b j.castSucc).1 =
            (segs[j.1]'(j.2)).count 1 - (segs[j.1]'(j.2)).count 2 := by
          dsimp only [b]
          simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]
          rw [dif_pos (show j.1 < segs.length from j.2)]
          ring
        rw [hstep]
        exact seg_count_one_of_eq segs[j.1] (isPathList_seg_mem hl _ (List.getElem_mem _))
      rw [Finset.sum_congr rfl fun j _ => hd j]
      have hfl : l = (segs.map (0 :: ·)).flatten := (splitZero_flatten_eq l (isPathList_head_zero l hl)).symm
      rw [hfl, List.count_flatten]
      simp only [List.map_map, Function.comp_def, finset_univ_sum_fin]
      have hsum_nat : ∀ (L : List (List (Fin 3))),
          ((List.finRange L.length).map fun t => L[t.1].count 1).sum =
            (L.map fun s => (0 :: s).count 1).sum := by
        intro L
        have hmap : ((List.finRange L.length).map fun t => L[t.1].count 1) = L.map (List.count 1) := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp [List.getElem_finRange]
        rw [hmap]
        congr 1
      exact hsum_nat segs
    omega
  ⟨⟨m, by omega⟩, ⟨b, hlast, hw⟩⟩

def bToList {n : ℕ}
    (q : (m : Fin (n + 1)) × { b : ValidBVec m.1 // (b (Fin.last m.1)).1 = m.1 ∧ seqWeight m.1 b = n }) :
    { l : List (Fin 3) // IsPathList l ∧ l.length = 2 * n } :=
  ⟨bSeqToList q.1.1 q.2.1,
    bSeqToList_isPathList q.1.1 q.2.1 q.2.2.1,
    bSeqToList_length_of_last q.2.1 q.2.2.1 q.2.2.2⟩

def pathListEquivTargetB (n : ℕ) :
    { l : List (Fin 3) // IsPathList l ∧ l.length = 2 * n } ≃
      (m : Fin (n + 1)) × { b : ValidBVec m.1 // (b (Fin.last m.1)).1 = m.1 ∧ seqWeight m.1 b = n } where
  toFun := listToB
  invFun := bToList
  left_inv p := by
    ext1
    rcases p with ⟨l, hl, hlen⟩
    dsimp only [bToList, listToB, bSeqToList]
    set segs := splitZero l
    have heq_map : (List.finRange segs.length).map (fun j =>
        0 :: seg ((∑ t ∈ range j.succ.1, if ht : t < segs.length then ((segs[t].count 1 : ℤ) - (segs[t].count 2 : ℤ)) else 0) -
          (∑ t ∈ range j.castSucc.1, if ht : t < segs.length then ((segs[t].count 1 : ℤ) - (segs[t].count 2 : ℤ)) else 0))) =
        segs.map (0 :: ·) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      have hi_lt : i < segs.length := by simpa using hi2
      simp only [List.getElem_map]
      congr 1
      set j : Fin segs.length := (List.finRange segs.length)[i]'(by simpa using hi1)
      have hj : j.1 = i := by simp [j, List.getElem_finRange]
      have hdiff : (∑ t ∈ range j.succ.1, if ht : t < segs.length then ((segs[t].count 1 : ℤ) - (segs[t].count 2 : ℤ)) else 0) -
          (∑ t ∈ range j.castSucc.1, if ht : t < segs.length then ((segs[t].count 1 : ℤ) - (segs[t].count 2 : ℤ)) else 0) =
          ((segs[i]'hi_lt).count 1 : ℤ) - ((segs[i]'hi_lt).count 2 : ℤ) := by
        simp only [Fin.val_succ, Fin.val_castSucc, hj, Finset.sum_range_succ, dif_pos hi_lt]
        ring
      rw [hdiff]
      exact (isPathList_seg_mem hl (segs[i]'hi_lt) (List.getElem_mem _)).symm
    rw [heq_map]
    exact splitZero_flatten_eq l (isPathList_head_zero l hl)
  right_inv q := by
    rcases q with ⟨m, ⟨b, hm, hw⟩⟩
    dsimp only [listToB, bToList]
    have hsplit : splitZero (bSeqToList m.1 b) =
        (List.finRange m.1).map fun j => seg ((b j.succ).1 - (b j.castSucc).1) := by
      have hrew : bSeqToList m.1 b =
          (((List.finRange m.1).map fun j => seg ((b j.succ).1 - (b j.castSucc).1)).map (0 :: ·)).flatten := by
        simp [bSeqToList, List.map_map]; rfl
      rw [hrew]
      refine splitZero_flatten_map _ (fun s hs => ?_)
      rw [List.mem_map] at hs
      obtain ⟨j, _, rfl⟩ := hs
      exact zero_notMem_seg _
    have hm_eq : (splitZero (bSeqToList m.1 b)).length = m.1 := by
      rw [hsplit, List.length_map, List.length_finRange]
    refine Sigma.ext (Fin.ext hm_eq) ?_
    have heq_sub : ∀ {n1 n2 : Fin (n + 1)} (hn : n1 = n2)
        (x1 : { x : ValidBVec n1.1 // (x (Fin.last n1.1)).1 = n1.1 ∧ seqWeight n1.1 x = n })
        (x2 : { x : ValidBVec n2.1 // (x (Fin.last n2.1)).1 = n2.1 ∧ seqWeight n2.1 x = n }),
        (∀ (j : ℕ) (hj1 : j < n1.1 + 1) (hj2 : j < n2.1 + 1),
          (x1.1 ⟨j, hj1⟩).1 = (x2.1 ⟨j, hj2⟩).1) → HEq x1 x2 := by
      intro n1 n2 hn x1 x2 h
      subst hn
      refine heq_of_eq (Subtype.ext (funext fun j => Subtype.ext (h j.1 j.2 j.2)))
    refine heq_sub (Fin.ext hm_eq) _ ⟨b, hm, hw⟩ fun j hj1 hj2 => ?_
    dsimp only
    suffices hsum : ∀ (r : ℕ) (hr : r ≤ m.1),
        (∑ t ∈ range r, if ht : t < (splitZero (bSeqToList m.1 b)).length then
          (((splitZero (bSeqToList m.1 b))[t].count 1 : ℤ) -
            ((splitZero (bSeqToList m.1 b))[t].count 2 : ℤ)) else 0) =
          (b ⟨r, by omega⟩).1 from hsum j (by omega)
    intro r
    induction r with
    | zero =>
      intro _
      have hb0 := (b 0).2
      simp only [Finset.mem_Icc, Fin.val_zero, Nat.cast_zero, neg_zero] at hb0
      simp only [Finset.range_zero, Finset.sum_empty]
      change 0 = (b 0).1
      omega
    | succ r ihr =>
      intro hr
      rw [Finset.sum_range_succ, ihr (by omega), dif_pos (by omega)]
      have helem : (splitZero (bSeqToList m.1 b))[r]'(by omega) =
          seg ((b (⟨r, by omega⟩ : Fin m.1).succ).1 - (b (⟨r, by omega⟩ : Fin m.1).castSucc).1) := by
        simp only [hsplit, List.getElem_map]
        have hgr : ∀ h : r < (List.finRange m.1).length,
            (List.finRange m.1)[r]'h = (⟨r, by omega⟩ : Fin m.1) := by
          intro h; ext; simp [List.getElem_finRange]
        rw [hgr]
      rw [helem, seg_count_diff]
      have hsucc : (⟨r, by omega⟩ : Fin m.1).succ = ⟨r + 1, by omega⟩ := rfl
      have hcast : (⟨r, by omega⟩ : Fin m.1).castSucc = ⟨r, by omega⟩ := rfl
      rw [hsucc, hcast]
      ring

open Classical in
lemma card_targetB_eq_sum_F (n : ℕ) :
    (Fintype.card ((m : Fin (n + 1)) ×
      { b : ValidBVec m.1 // (b (Fin.last m.1)).1 = m.1 ∧ seqWeight m.1 b = n }) : ℚ) =
      ∑ m ∈ Finset.range (n + 1), Polynomial.coeff (F m (m : ℤ)) n := by
  rw [Fintype.card_sigma, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun m : ℕ =>
    (Fintype.card { b : ValidBVec m // (b (Fin.last m)).1 = m ∧ seqWeight m b = n } : ℚ)) (n + 1)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.card_subtype]
  exact card_ValidBVec_eq_coeff_F m (m : ℤ) n

open Classical in
lemma a_eq_sum_F (n : ℕ) :
    (a n : ℚ) = ∑ m ∈ Finset.range (n + 1), Polynomial.coeff (F m (m : ℤ)) n := by
  have heq1 : { w : Fin (2 * n) → Fin 3 // IsPath w } ≃
      { l : List (Fin 3) // IsPathList l ∧ l.length = 2 * n } :=
    { toFun := fun w => ⟨List.ofFn w.1, (isPath_iff_isPathList w.1).mp w.2, List.length_ofFn⟩
      invFun := fun p => ⟨fun i => p.1[i.1]'(by rw [p.2.2]; exact i.2), by
        rw [isPath_iff_isPathList]
        have hof : List.ofFn (fun i : Fin (2 * n) => p.1[i.1]'(by rw [p.2.2]; exact i.2)) = p.1 := by
          refine List.ext_getElem (by simp [p.2.2]) fun i hi1 hi2 => by simp
        rw [hof]
        exact p.2.1⟩
      left_inv := fun w => by ext i; simp
      right_inv := fun p => by
        ext1
        refine List.ext_getElem (by simp [p.2.2]) fun i hi1 hi2 => by simp }
  have hcard : a n = Fintype.card ((m : Fin (n + 1)) ×
      { b : ValidBVec m.1 // (b (Fin.last m.1)).1 = m.1 ∧ seqWeight m.1 b = n }) := by
    rw [a, ← Fintype.card_subtype]
    exact Fintype.card_congr (heq1.trans (pathListEquivTargetB n))
  rw [hcard, card_targetB_eq_sum_F n]

theorem main_proof : ∀ n : ℕ, (a n : ℚ) = PowerSeries.coeff n ((Wd (n + 1) 1)⁻¹) := by
  intro n
  rw [a_eq_sum_F n, coeff_Wd_inv_eq_sum_F n]

end OMA.A230823Proof

open OMA.A230823Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a230823.main :=
  main_proof
