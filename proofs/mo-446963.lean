import OMAStatements.S_mo_446963
import Mathlib

namespace OMA.S_mo_446963

lemma top_of_pows (U : Submodule ℂ (Polynomial ℂ))
    (_hX : ∀ q ∈ U, Polynomial.X * q ∈ U) (h : ∀ k : ℕ, (Polynomial.X : Polynomial ℂ) ^ k ∈ U) :
    U = ⊤ := by
  rw [eq_top_iff]
  intro p _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact U.add_mem (hp trivial) (hq trivial)
  | monomial n a =>
    have : (Polynomial.monomial n a : Polynomial ℂ) = a • (Polynomial.X : Polynomial ℂ) ^ n := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [this]
    exact U.smul_mem a (h n)

lemma pows_of_one (U : Submodule ℂ (Polynomial ℂ))
    (hX : ∀ q ∈ U, Polynomial.X * q ∈ U) (h1 : (1 : Polynomial ℂ) ∈ U) :
    ∀ k : ℕ, (Polynomial.X : Polynomial ℂ) ^ k ∈ U := by
  intro k
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ']; exact hX _ ih

lemma one_of_pow (U : Submodule ℂ (Polynomial ℂ)) (m : ℕ)
    (hD : ∀ q ∈ U, -(Polynomial.derivative q) ∈ U) (hm : (Polynomial.X : Polynomial ℂ) ^ m ∈ U) :
    (1 : Polynomial ℂ) ∈ U := by
  have key : ∀ j : ℕ, j ≤ m → (Polynomial.X : Polynomial ℂ) ^ (m - j) ∈ U := by
    intro j
    induction j with
    | zero => intro _; simpa using hm
    | succ j ih =>
      intro hj
      have h := hD _ (ih (by omega))
      have hm' : m - j = (m - (j+1)) + 1 := by omega
      rw [hm'] at h
      generalize m - (j+1) = n at h ⊢
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have := U.smul_mem (-((n + 1 : ℕ) : ℂ)⁻¹) h
      convert this using 1
      rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul]
      rw [map_neg, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  simpa using key m le_rfl

lemma cyc_top (p : Polynomial ℂ)
    (h : ∀ U : Submodule ℂ (Polynomial ℂ), p ∈ U → (∀ q ∈ U, Polynomial.X * q ∈ U) →
      (∀ q ∈ U, -(Polynomial.derivative q) ∈ U) → U = ⊤) : cyclic p = ⊤ := by
  rw [eq_top_iff]
  apply le_sInf
  rintro U ⟨h1, h2, h3⟩
  rw [h U h1 h2 h3]

end OMA.S_mo_446963

open OMA.S_mo_446963 in
theorem OMA.solution : type_of% @OMA.S_mo_446963.main := by
  intro m
  have a : cyclic 1 = ⊤ := cyc_top _ fun U h1 hX _ => top_of_pows U hX (pows_of_one U hX h1)
  have b : cyclic ((Polynomial.X : Polynomial ℂ) ^ m) = ⊤ :=
    cyc_top _ fun U h1 hX hD => top_of_pows U hX (pows_of_one U hX (one_of_pow U m hD h1))
  rw [a, b]

