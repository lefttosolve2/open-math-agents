import OMAStatements.S_mo_253149
import Mathlib

/-!
# Proof of MO 253149

Over `LaurentPolynomial ℂ`:
1. `T 1` is a unit (with inverse `T (-1)`) and is not constant (`(T 1).coeff 1 = 1 ≠ 0 = (C c).coeff 1`).
2. Every unit `f` has singleton support `{n}` (proved from `f * g = 1` by comparing the minimum
   and maximum elements of `f.coeff.support` and `g.coeff.support` in `ℤ`), hence
   `f = C a * T n` with `a ≠ 0`. If `invert f = C c * f` with `c ≠ 0`, comparing coefficients
   at `-n` forces `-n = n`, so `n = 0` and `f = C a`.
-/

namespace OMA.P_mo_253149

open LaurentPolynomial

private lemma C_mul_T_coeff (a : ℂ) (n k : ℤ) :
    (C a * T n).coeff k = if n = k then a else 0 := by
  rw [← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.single]
  simp [Finsupp.single_apply]

private lemma laurent_unit_eq (f : LaurentPolynomial ℂ) (hf : IsUnit f) :
    ∃ (a : ℂ) (n : ℤ), a ≠ 0 ∧ f = C a * T n := by
  rcases hf.exists_right_inv with ⟨g, hfg⟩
  have hf_ne : f.coeff ≠ 0 := by
    intro h0
    have hf0 : f = 0 := by
      cases f
      simp only at h0
      subst h0
      rfl
    simp [hf0] at hfg
  have hg_ne : g.coeff ≠ 0 := by
    intro h0
    have hg0 : g = 0 := by
      cases g
      simp only at h0
      subst h0
      rfl
    simp [hg0] at hfg
  have hfs : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_ne
  have hgs : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg_ne
  set a₁ := f.coeff.support.min' hfs
  set a₂ := f.coeff.support.max' hfs
  set b₁ := g.coeff.support.min' hgs
  set b₂ := g.coeff.support.max' hgs
  have mul_extreme : ∀ x ∈ f.coeff.support, ∀ y ∈ g.coeff.support,
      ((x = a₁ ∧ y = b₁) ∨ (x = a₂ ∧ y = b₂)) →
      (f * g).coeff (x + y) = f.coeff x * g.coeff y := by
    intro x hx y hy hxy
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single x]
    · rw [Finsupp.sum_eq_single y]
      · simp
      · intro y' _ hyne
        have : x + y' ≠ x + y := by omega
        simp [this]
      · intro hy_abs
        exact absurd hy_abs (Finsupp.mem_support_iff.mp hy)
    · intro x' hx' _
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun y' hy' => ?_
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hle1 := f.coeff.support.min'_le x' (Finsupp.mem_support_iff.mpr hx')
        have hle2 := g.coeff.support.min'_le y' hy'
        have : x' + y' ≠ a₁ + b₁ := by omega
        simp [this]
      · have hle1 := f.coeff.support.le_max' x' (Finsupp.mem_support_iff.mpr hx')
        have hle2 := g.coeff.support.le_max' y' hy'
        have : x' + y' ≠ a₂ + b₂ := by omega
        simp [this]
    · intro hx_abs
      exact absurd hx_abs (Finsupp.mem_support_iff.mp hx)
  have ha1_mem : a₁ ∈ f.coeff.support := f.coeff.support.min'_mem hfs
  have ha2_mem : a₂ ∈ f.coeff.support := f.coeff.support.max'_mem hfs
  have hb1_mem : b₁ ∈ g.coeff.support := g.coeff.support.min'_mem hgs
  have hb2_mem : b₂ ∈ g.coeff.support := g.coeff.support.max'_mem hgs
  have h11 : (f * g).coeff (a₁ + b₁) ≠ 0 := by
    rw [mul_extreme a₁ ha1_mem b₁ hb1_mem (Or.inl ⟨rfl, rfl⟩)]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha1_mem) (Finsupp.mem_support_iff.mp hb1_mem)
  have h22 : (f * g).coeff (a₂ + b₂) ≠ 0 := by
    rw [mul_extreme a₂ ha2_mem b₂ hb2_mem (Or.inr ⟨rfl, rfl⟩)]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha2_mem) (Finsupp.mem_support_iff.mp hb2_mem)
  rw [hfg] at h11 h22
  have hz1 : a₁ + b₁ = 0 := by
    by_contra hne
    have h0 : (1 : LaurentPolynomial ℂ).coeff (a₁ + b₁) = 0 := by
      have h1 : (1 : LaurentPolynomial ℂ) = C 1 * T 0 := by simp
      rw [h1, C_mul_T_coeff, if_neg (Ne.symm hne)]
    exact h11 h0
  have hz2 : a₂ + b₂ = 0 := by
    by_contra hne
    have h0 : (1 : LaurentPolynomial ℂ).coeff (a₂ + b₂) = 0 := by
      have h1 : (1 : LaurentPolynomial ℂ) = C 1 * T 0 := by simp
      rw [h1, C_mul_T_coeff, if_neg (Ne.symm hne)]
    exact h22 h0
  have ha_le : a₁ ≤ a₂ := f.coeff.support.min'_le a₂ ha2_mem
  have hb_le : b₁ ≤ b₂ := g.coeff.support.min'_le b₂ hb2_mem
  have ha_eq : a₁ = a₂ := by omega
  have hsupp : f.coeff.support = {a₁} := by
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      have h1 := f.coeff.support.min'_le x hx
      have h2 := f.coeff.support.le_max' x hx
      omega
    · rintro rfl; exact ha1_mem
  refine ⟨f.coeff a₁, a₁, Finsupp.mem_support_iff.mp ha1_mem, ?_⟩
  cases f with | ofCoeff fc =>
  congr 1
  ext k
  change fc k = (C (fc a₁) * T a₁).coeff k
  rw [C_mul_T_coeff]
  split_ifs with hk
  · subst hk; rfl
  · by_contra hne
    have hmem : k ∈ fc.support := Finsupp.mem_support_iff.mpr hne
    rw [hsupp, Finset.mem_singleton] at hmem
    exact hk hmem.symm

private lemma solution_aux : type_of% @OMA.S_mo_253149.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨T 1, isUnit_T 1, fun c h => ?_⟩
    have hc := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) h
    have hL : (T 1 : LaurentPolynomial ℂ).coeff 1 = 1 := by
      have h1 : (T 1 : LaurentPolynomial ℂ) = C 1 * T 1 := by simp
      rw [h1, C_mul_T_coeff]; simp
    have hR : (C c : LaurentPolynomial ℂ).coeff 1 = 0 := by
      have h1 : (C c : LaurentPolynomial ℂ) = C c * T 0 := by simp
      rw [h1, C_mul_T_coeff]; simp
    rw [hL, hR] at hc
    norm_num at hc
  · rintro f hf ⟨c, hc, hinv⟩
    rcases laurent_unit_eq f hf with ⟨a, n, ha, rfl⟩
    have hcoeff := congrArg (fun p : LaurentPolynomial ℂ => p.coeff (-n)) hinv
    have hL : (invert (C a * T n)).coeff (-n) = a := by
      rw [map_mul, invert_C, invert_T, C_mul_T_coeff, if_pos rfl]
    have hR : (C c * (C a * T n)).coeff (-n) = if n = -n then c * a else 0 := by
      rw [← mul_assoc, ← map_mul, C_mul_T_coeff]
    rw [hL, hR] at hcoeff
    by_cases hn : n = -n
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨a, ha, by simp⟩
    · rw [if_neg hn] at hcoeff
      exact absurd hcoeff ha

end OMA.P_mo_253149

theorem OMA.solution : type_of% @OMA.S_mo_253149.main := OMA.P_mo_253149.solution_aux
