import OMAStatements.S_mo_124897
import Mathlib

open Polynomial
open OMA.S_mo_124897

namespace Mo124897Proof

private noncomputable def D : Derivation ℂ ℂ[X] ℂ[X] where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' f g := by
    change Polynomial.derivative (f * g) = f * Polynomial.derivative g + g * Polynomial.derivative f
    rw [Polynomial.derivative_mul]
    ring

private lemma D_apply (p : ℂ[X]) : D p = Polynomial.derivative p := rfl

private lemma D_iterate_eq (n : ℕ) (p : ℂ[X]) :
    (⇑D)^[n] p = (Polynomial.derivative^[n]) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, D_apply]
    exact ih (Polynomial.derivative p)

private lemma D_pow_apply (n : ℕ) (p : ℂ[X]) :
    ((D : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ n) p = (Polynomial.derivative^[n]) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [Function.iterate_succ_apply']
    rfl

private lemma D_lnd : IsLocallyNilpotentDer D := by
  intro p
  refine ⟨p.natDegree + 1, ?_⟩
  rw [D_iterate_eq]
  exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree)

private lemma mem_filt_iff (i : ℕ) (p : ℂ[X]) :
    p ∈ filt D i ↔ p.natDegree ≤ i := by
  unfold filt
  rw [LinearMap.mem_ker, D_pow_apply]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hcoeff : ((Polynomial.derivative^[i + 1]) p).coeff (p.natDegree - (i + 1)) = 0 := by
      rw [h, Polynomial.coeff_zero]
    rw [Polynomial.coeff_iterate_derivative] at hcoeff
    have hadd : p.natDegree - (i + 1) + (i + 1) = p.natDegree := Nat.sub_add_cancel hlt
    rw [hadd] at hcoeff
    have hlead : p.coeff p.natDegree ≠ 0 := by
      rw [← Polynomial.leadingCoeff]
      intro hp0
      have hpz : p = 0 := Polynomial.leadingCoeff_eq_zero.mp hp0
      subst hpz
      simp at hlt
    have hdesc : ((p.natDegree.descFactorial (i + 1) : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact (Nat.descFactorial_pos.mpr hlt).ne'
    have hmul : (p.natDegree.descFactorial (i + 1) : ℂ) * p.coeff p.natDegree = 0 := by
      simpa [mul_comm] using hcoeff
    exact (mul_eq_zero.mp hmul).elim hdesc hlead
  · intro hle
    exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hle)

private noncomputable def cuspS (i : ℕ) : Submodule ℂ ℂ[X] :=
  if i = 1 then filt D 0 else filt D i

private lemma mem_cuspS_iff (i : ℕ) (p : ℂ[X]) :
    p ∈ cuspS i ↔ p.natDegree ≤ (if i = 1 then 0 else i) := by
  unfold cuspS
  split_ifs <;> exact mem_filt_iff _ p

private lemma cuspS_graded : IsGradedSubalgebra D cuspS := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · intro p hp
      rw [mem_cuspS_iff]
      cases i with
      | zero =>
        simp only [filtPrev, Submodule.mem_bot] at hp
        subst hp; simp
      | succ k =>
        change p ∈ filt D k at hp
        rw [mem_filt_iff] at hp
        split_ifs <;> omega
    · intro p hp
      rw [mem_cuspS_iff] at hp
      rw [mem_filt_iff]
      split_ifs at hp <;> omega
  · rw [mem_cuspS_iff]
    simp
  · intro i j a b ha hb
    rw [mem_cuspS_iff] at ha hb ⊢
    have hdeg := Polynomial.natDegree_mul_le (p := a) (q := b)
    split_ifs at ha hb ⊢ <;> omega

private lemma no_lift :
    ¬ ∃ B : Subalgebra ℂ ℂ[X], (∀ b ∈ B, D b ∈ B) ∧ ∀ i, grOf D B i = cuspS i := by
  rintro ⟨B, hBinv, hBgr⟩
  have hX2 : (Polynomial.X : ℂ[X]) ^ 2 ∈ cuspS 2 := by
    rw [mem_cuspS_iff, Polynomial.natDegree_X_pow]
    norm_num
  rw [← hBgr 2, grOf, Submodule.mem_sup] at hX2
  rcases hX2 with ⟨b, ⟨hbB, hb2⟩, r, hr1, hbr⟩
  have hD_X2 : D ((Polynomial.X : ℂ[X]) ^ 2) = (2 : ℂ[X]) * Polynomial.X := by
    rw [D_apply, Polynomial.derivative_X_pow]
    simp [map_ofNat]
  have hDb_B : D b ∈ B := hBinv b hbB
  have hDb_1 : D b ∈ filt D 1 := by
    have hb2' : b ∈ filt D 2 := hb2
    rw [mem_filt_iff] at hb2' ⊢
    rw [D_apply]
    exact (Polynomial.natDegree_derivative_le b).trans (by omega)
  have hDr_0 : D r ∈ filtPrev D 1 := by
    change r ∈ filt D 1 at hr1
    change D r ∈ filt D 0
    rw [mem_filt_iff] at hr1 ⊢
    rw [D_apply]
    exact (Polynomial.natDegree_derivative_le r).trans (by omega)
  have h2X_mem : (2 : ℂ[X]) * Polynomial.X ∈ grOf D B 1 := by
    rw [← hD_X2, ← hbr, map_add]
    exact Submodule.add_mem_sup ⟨hDb_B, hDb_1⟩ hDr_0
  rw [hBgr 1, mem_cuspS_iff] at h2X_mem
  have hdeg : ((2 : ℂ[X]) * Polynomial.X).natDegree = 1 := by
    have h2C : (2 : ℂ[X]) = Polynomial.C (2 : ℂ) := (map_ofNat (Polynomial.C : ℂ →+* ℂ[X]) 2).symm
    rw [h2C, Polynomial.natDegree_C_mul_X (2 : ℂ) (by norm_num)]
  simp only [ite_true] at h2X_mem
  omega

end Mo124897Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := by
  intro hmain
  have h := hmain ℂ[X] Mo124897Proof.D Mo124897Proof.D_lnd
    Mo124897Proof.cuspS Mo124897Proof.cuspS_graded
  exact Mo124897Proof.no_lift h
