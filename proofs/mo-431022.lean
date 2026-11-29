import OMAStatements.S_mo_431022
import Mathlib

namespace OMA.P_mo_431022
open Matrix Finset
open scoped ComplexOrder

/-- A Hermitian nilpotent matrix is zero. -/
lemma herm_nilp {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) (ha : aᴴ = a) :
    ∀ k : ℕ, a ^ k = 0 → a = 0 := by
  intro k
  induction k with
  | zero =>
    intro h
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simpa using h
    calc a = a * 1 := (mul_one a).symm
      _ = 0 := by rw [h1, mul_zero]
  | succ k ih =>
    intro h
    cases k with
    | zero => simpa using h
    | succ j =>
      apply ih
      have h2 : (a ^ (j + 1))ᴴ * a ^ (j + 1) = 0 := by
        rw [conjTranspose_pow, ha, ← pow_add]
        have e : j + 1 + (j + 1) = (j + 1 + 1) + j := by omega
        rw [e, pow_add, h, zero_mul]
      exact Matrix.conjTranspose_mul_self_eq_zero.1 h2

/-- A periodic Gram matrix `xᴴ x` is idempotent. -/
lemma gram_idem {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hper : (xᴴ * x) ^ (2 * m) = (xᴴ * x) ^ m) : (xᴴ * x) * (xᴴ * x) = xᴴ * x := by
  have hpsd : (xᴴ * x).PosSemidef := posSemidef_conjTranspose_mul_self x
  have hH : (xᴴ * x)ᴴ = xᴴ * x := hpsd.isHermitian
  generalize xᴴ * x = h at hpsd hH hper ⊢
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hg : (∑ i ∈ range (k + 1), h ^ i).PosDef := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    exact Matrix.PosDef.posSemidef_add (posSemidef_sum _ (fun i _ => hpsd.pow (i + 1))) PosDef.one
  have hgu : IsUnit (∑ i ∈ range (k + 1), h ^ i) := hg.isUnit
  have key : (h - 1) * ∑ i ∈ range (k + 1), h ^ i = h ^ (k + 1) - 1 := mul_geom_sum h (k + 1)
  have a0 : h ^ (k + 1) * (h - 1) * ∑ i ∈ range (k + 1), h ^ i = 0 := by
    rw [mul_assoc, key, mul_sub, mul_one, ← pow_add, ← two_mul, hper, sub_self]
  have a1 : h ^ (k + 1) * (h - 1) = 0 := (IsUnit.mul_left_eq_zero hgu).1 a0
  have hc : Commute h (h - 1) := (Commute.refl h).sub_right (Commute.one_right h)
  have a2 : (h * h - h) ^ (k + 1) = 0 := by
    have e : h * h - h = h * (h - 1) := by rw [mul_sub, mul_one]
    rw [e, hc.mul_pow, pow_succ' (h - 1) k, ← mul_assoc, a1, zero_mul]
  have a3 : h * h - h = 0 := by
    refine herm_nilp (h * h - h) ?_ (k + 1) a2
    rw [conjTranspose_sub, conjTranspose_mul, hH]
  exact sub_eq_zero.1 a3

/-- First inverse-semigroup law. -/
lemma law_one {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ)
    (hidem : (xᴴ * x) * (xᴴ * x) = xᴴ * x) : x * xᴴ * x = x := by
  have h0 : (x * (xᴴ * x) - x)ᴴ * (x * (xᴴ * x) - x) = 0 := by
    have e1 : (x * (xᴴ * x) - x)ᴴ = xᴴ * x * xᴴ - xᴴ := by
      simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    have e2 : ∀ t : Matrix (Fin n) (Fin n) ℂ, xᴴ * (x * (xᴴ * (x * t))) = xᴴ * (x * t) := by
      intro t
      have := congrArg (fun z => z * t) hidem
      simpa only [mul_assoc] using this
    rw [e1]
    simp only [mul_sub, sub_mul, mul_assoc, e2]
    have e3 : xᴴ * (x * (xᴴ * x)) = xᴴ * x := by simpa only [mul_assoc] using hidem
    rw [e3, sub_self]
  have h1 := Matrix.conjTranspose_mul_self_eq_zero.1 h0
  rw [mul_assoc]
  exact sub_eq_zero.1 h1

/-- Two Hermitian idempotents whose product is idempotent commute. -/
lemma proj_comm {n : ℕ} (p q : Matrix (Fin n) (Fin n) ℂ) (hp : pᴴ = p) (hq : qᴴ = q)
    (hpp : p * p = p) (hqq : q * q = q) (hz : p * q * (p * q) = p * q) : p * q = q * p := by
  have pp : ∀ t : Matrix (Fin n) (Fin n) ℂ, p * (p * t) = p * t := by
    intro t; rw [← mul_assoc, hpp]
  have qq : ∀ t : Matrix (Fin n) (Fin n) ℂ, q * (q * t) = q * t := by
    intro t; rw [← mul_assoc, hqq]
  have zz : ∀ t : Matrix (Fin n) (Fin n) ℂ, p * (q * (p * (q * t))) = p * (q * t) := by
    intro t
    have := congrArg (fun z => z * t) hz
    simpa only [mul_assoc] using this
  have h0 : (p * q - p * q * p) * (p * q - p * q * p)ᴴ = 0 := by
    have e1 : (p * q - p * q * p)ᴴ = q * p - p * q * p := by
      simp only [conjTranspose_sub, conjTranspose_mul, hp, hq, mul_assoc]
    rw [e1]
    simp only [mul_sub, sub_mul, mul_assoc, pp, qq, zz]
    simp
  have h1 : p * q = p * q * p := sub_eq_zero.1 (Matrix.self_mul_conjTranspose_eq_zero.1 h0)
  have h2 : (p * q * p)ᴴ = p * q * p := by
    simp only [conjTranspose_mul, hp, hq, mul_assoc]
  calc p * q = p * q * p := h1
    _ = (p * q * p)ᴴ := h2.symm
    _ = (p * q)ᴴ := by rw [← h1]
    _ = q * p := by rw [conjTranspose_mul, hp, hq]

end OMA.P_mo_431022

open OMA.P_mo_431022 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro n S hmul hstar hper
  have L1 : ∀ x ∈ S, x * xᴴ * x = x := by
    intro x hx
    obtain ⟨m, hm, hpow⟩ := hper (xᴴ * x) (hmul _ (hstar x hx) _ hx)
    exact law_one x (gram_idem x m hm hpow)
  intro x hx y hy
  refine ⟨L1 x hx, ?_⟩
  have hxx : x * xᴴ ∈ S := hmul _ hx _ (hstar x hx)
  have hyy : y * yᴴ ∈ S := hmul _ hy _ (hstar y hy)
  have hp : (x * xᴴ)ᴴ = x * xᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hq : (y * yᴴ)ᴴ = y * yᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hpp : x * xᴴ * (x * xᴴ) = x * xᴴ := by rw [← mul_assoc, L1 x hx]
  have hqq : y * yᴴ * (y * yᴴ) = y * yᴴ := by rw [← mul_assoc, L1 y hy]
  have hz0 := L1 (x * xᴴ * (y * yᴴ)) (hmul _ hxx _ hyy)
  have hz : x * xᴴ * (y * yᴴ) * (x * xᴴ * (y * yᴴ)) = x * xᴴ * (y * yᴴ) := by
    rw [conjTranspose_mul, hp, hq] at hz0
    calc x * xᴴ * (y * yᴴ) * (x * xᴴ * (y * yᴴ))
        = x * xᴴ * (y * yᴴ * (y * yᴴ)) * (x * xᴴ * (x * xᴴ)) * (y * yᴴ) := by
          rw [hpp, hqq]; simp only [mul_assoc]
      _ = x * xᴴ * (y * yᴴ) * (y * yᴴ * (x * xᴴ)) * (x * xᴴ * (y * yᴴ)) := by
          simp only [mul_assoc]
      _ = x * xᴴ * (y * yᴴ) := hz0
  exact proj_comm _ _ hp hq hpp hqq hz
