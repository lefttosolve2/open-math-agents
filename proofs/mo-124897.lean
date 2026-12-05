import OMAStatements.S_mo_124897
import Mathlib

open Polynomial in
lemma OMA.aux_deg (m : ℕ) : ∀ f : ℂ[X], derivative^[m+1] f = 0 → f.natDegree ≤ m := by
  induction m with
  | zero =>
    intro f h
    have h1 : derivative f = 0 := by simpa using h
    exact (derivative_eq_zero.1 h1).le
  | succ m ih =>
    intro f h
    rw [Function.iterate_succ_apply] at h
    have := ih _ h
    rw [natDegree_derivative] at this
    omega

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := by
  intro h
  have hcoe : ⇑(derivative' : Derivation ℂ ℂ[X] ℂ[X]) = derivative := rfl
  have hpow : ∀ (n : ℕ) (f : ℂ[X]),
      (((derivative' : Derivation ℂ ℂ[X] ℂ[X]) : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ n) f = derivative^[n] f := by
    intro n f
    rw [Module.End.pow_apply]
    rfl
  have hLN : OMA.S_mo_124897.IsLocallyNilpotentDer (derivative' : Derivation ℂ ℂ[X] ℂ[X]) := by
    intro f
    refine ⟨f.natDegree + 1, ?_⟩
    rw [hcoe]
    exact iterate_derivative_eq_zero (Nat.lt_succ_self _)
  let S : ℕ → Submodule ℂ ℂ[X] := fun i => degreeLE ℂ ((2 * (i / 2) : ℕ) : WithBot ℕ)
  have hSmem : ∀ (i : ℕ) (f : ℂ[X]), f ∈ S i ↔ f.natDegree ≤ 2 * (i / 2) := by
    intro i f
    simp only [S, mem_degreeLE]
    rw [natDegree_le_iff_degree_le]
  have hfilt : ∀ (i : ℕ) (f : ℂ[X]),
      f ∈ OMA.S_mo_124897.filt (derivative' : Derivation ℂ ℂ[X] ℂ[X]) i ↔
        derivative^[i+1] f = 0 := by
    intro i f
    simp only [OMA.S_mo_124897.filt, LinearMap.mem_ker, hpow]
  have hS : OMA.S_mo_124897.IsGradedSubalgebra (derivative' : Derivation ℂ ℂ[X] ℂ[X]) S := by
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · cases i with
      | zero => exact bot_le
      | succ k =>
        intro f hf
        have hf' : f ∈ OMA.S_mo_124897.filt (derivative' : Derivation ℂ ℂ[X] ℂ[X]) k := hf
        rw [hfilt] at hf'
        have := OMA.aux_deg k f hf'
        rw [hSmem]
        omega
    · intro f hf
      rw [hSmem] at hf
      rw [hfilt]
      exact iterate_derivative_eq_zero (by omega)
    · rw [hSmem]
      simp
    · intro i j a b ha hb
      rw [hSmem] at ha hb ⊢
      have := natDegree_mul_le (p := a) (q := b)
      omega
  obtain ⟨B, hB, hgr⟩ := h ℂ[X] derivative' hLN S hS
  have h2 : (X ^ 2 : ℂ[X]) ∈ S 2 := by
    rw [hSmem]
    simp
  rw [← hgr 2] at h2
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h2
  obtain ⟨hyB, hy3⟩ := Submodule.mem_inf.1 hy
  have hz' : z ∈ OMA.S_mo_124897.filt (derivative' : Derivation ℂ ℂ[X] ℂ[X]) 1 := hz
  rw [hfilt] at hy3 hz'
  have hDy : derivative y ∈ S 1 := by
    rw [← hgr 1]
    apply Submodule.mem_sup_left
    refine Submodule.mem_inf.2 ⟨hB y hyB, ?_⟩
    rw [hfilt]
    exact hy3
  rw [hSmem] at hDy
  have hD2y : derivative (derivative y) = 0 := derivative_of_natDegree_zero (by omega)
  have hD2z : derivative (derivative z) = 0 := hz'
  have h0 : derivative (derivative (X ^ 2 : ℂ[X])) = 0 := by
    rw [← hyz]
    simp [hD2y, hD2z]
  simp at h0
