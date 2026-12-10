import OMAStatements.S_mo_141938
import Mathlib

open OMA.S_mo_141938
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_141938.main := by
  classical
  intro K _ p _ _
  have hcomp : ∀ i j : ℕ, (delta K i).comp (hasseDeriv j) =
      ((i + j).choose j : K) • delta K (i + j) := by
    intro i j
    apply LinearMap.ext
    intro f
    simp [delta, hasseDeriv_coeff]
  have heval : ∀ (i : ℕ) (f : K[X]),
      ((delta K 0).comp (hasseDeriv i)) f = f.coeff i := by
    intro i f
    have h := congrArg (fun L : Dual K => L f) (hcomp 0 i)
    simpa [delta] using h
  have hvanish : ∀ (N : ℕ) (u : Dual K),
      (∀ f : K[X], X ^ (N + 1) ∣ f → u f = 0) ↔
        ∃ a : ℕ → K, u = ∑ i ∈ Finset.range (N + 1),
          a i • ((delta K 0).comp (hasseDeriv i)) := by
    intro N u
    constructor
    · intro hu
      let a : ℕ → K := fun i => u (X ^ i)
      refine ⟨a, ?_⟩
      apply LinearMap.ext
      intro f
      have hdiv : X ^ (N + 1) ∣
          f - ∑ i ∈ Finset.range (N + 1), monomial i (f.coeff i) := by
        rw [X_pow_dvd_iff]
        intro m hm
        simp [coeff_sub, coeff_sum, coeff_monomial, hm]
      have hmono (i : ℕ) (c : K) : monomial i c = c • X ^ i := by
        rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
      have hterm (i : ℕ) :
          u (monomial i (f.coeff i)) = f.coeff i * u (X ^ i) := by
        rw [hmono, map_smul, smul_eq_mul]
      have hrep : u f = ∑ i ∈ Finset.range (N + 1),
          f.coeff i * u (X ^ i) := by
        have hz := hu (f - ∑ i ∈ Finset.range (N + 1),
          monomial i (f.coeff i)) hdiv
        have hz' : u f - ∑ i ∈ Finset.range (N + 1),
            f.coeff i * u (X ^ i) = 0 := by
          simpa only [map_sub, map_sum, hterm] using hz
        exact sub_eq_zero.mp hz'
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, heval, smul_eq_mul]
      simpa [a, mul_comm] using hrep
    · rintro ⟨a, rfl⟩
      intro f hf
      rw [X_pow_dvd_iff] at hf
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, heval, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hf i (Finset.mem_range.mp hi)]
      simp
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpred : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hderiv : (delta K (p - 1)).comp derivative = 0 := by
    have h := hcomp (p - 1) 1
    rw [hasseDeriv_one] at h
    rw [hpred] at h
    have hcast : (p : K) = 0 := CharP.cast_eq_zero K p
    simpa [Nat.choose_one_right, hcast] using h
  have hpasse : (delta K 0).comp (hasseDeriv p) = delta K p := by
    have h := hcomp 0 p
    simpa using h
  have hdelta : delta K p ≠ 0 := by
    intro h
    have hone : (1 : K) = 0 := by
      calc
        (1 : K) = (X ^ p : K[X]).coeff p := by simp
        _ = delta K p (X ^ p) := by rfl
        _ = 0 := by rw [h]; rfl
    exact one_ne_zero hone
  exact ⟨hvanish, hcomp, hderiv, hpasse, hdelta⟩
