import OMAStatements.S_mo_394635
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators ComplexOrder Complex.SMul

namespace IsotropicQubitExtension

open OMA.S_mo_394635

private abbrev Joint := Matrix QubitsThree QubitsThree ℂ

private noncomputable def onAB : Joint :=
  fun i j ↦ if i.val % 2 = j.val % 2 then bell (Fin.ofNat 4 (i.val / 2)) (Fin.ofNat 4 (j.val / 2)) else 0

private noncomputable def onBC : Joint :=
  fun i j ↦ if i.val / 4 = j.val / 4 then bell (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val) else 0

private abbrev Rows := Matrix (Fin 2) QubitsThree ℂ

private noncomputable def qi : Rows := fun r i ↦
  if i.val = r.val ∨ i.val = 6 + r.val then 1 else 0

private noncomputable def q0 (x y z : ℂ) : Rows := fun r i ↦
  let j := if r.val = 0 then i.val else 7 - i.val
  if j = 0 then x else if j = 3 then y else if j = 6 then z else 0

private noncomputable def q2 : Rows := fun r i ↦
  if i.val = 2 + 3 * r.val then 1 else 0

private noncomputable def gram (A : Rows) : Joint := Aᴴ * A

private lemma qp : onAB = (1 / 2 : ℝ) • gram qi := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, Matrix.mul_apply, Fin.sum_univ_two, onAB, qi, bell,
      Fin.isValue, Matrix.conjTranspose_apply, Complex.real_smul]

private lemma qa : (3 / 2 : ℝ) • (1 : Joint) - (onAB + onBC) =
    (1 / 2 : ℝ) • gram (q0 1 (-1) (-1)) +
    (3 / 2 : ℝ) • gram q2 + (1 / 2 : ℝ) • gram (q0 0 1 (-1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, gram, Matrix.mul_apply, Fin.sum_univ_two, onAB, onBC, q0, q2,
      bell, Fin.isValue, Matrix.conjTranspose_apply,
      Complex.real_smul] <;> norm_num

private lemma q3 (A : Rows) {ρ : Joint} (hρ : ρ.PosSemidef) :
    0 ≤ (gram A * ρ).trace.re := by
  have h := (hρ.mul_mul_conjTranspose_same A).trace_nonneg
  rw [trace_mul_comm (A * ρ) Aᴴ, ← Matrix.mul_assoc] at h
  exact Complex.nonneg_iff.mp h |>.1

private lemma qk (ρ : Joint) :
    (onAB * ρ).trace = (bell * marginalAB ρ).trace := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_two,
    onAB, bell, marginalAB, Fin.ofNat, Fin.isValue]
  ring

private lemma qj (ρ : Joint) :
    (onBC * ρ).trace = (bell * marginalBC ρ).trace := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_two,
    onBC, bell, marginalBC, Fin.ofNat, Fin.isValue]
  ring

private lemma q4 (f : ℝ) : (bell * isotropic f).trace = (f : ℂ) := by
  simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, isotropic, bell,
    Complex.real_smul]
  ring

private noncomputable def low : Joint :=
  (1 / 12 : ℝ) • gram (q0 1 (-1) (-1)) + (1 / 4 : ℝ) • gram q2

private noncomputable def high : Joint := (1 / 12 : ℝ) • gram (q0 2 1 1)

private lemma qr : low.PosSemidef :=
  ((posSemidef_conjTranspose_mul_self _).smul (by norm_num)).add
    ((posSemidef_conjTranspose_mul_self _).smul (by norm_num))

private lemma qm : high.PosSemidef :=
  (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

private lemma qq : low.trace = 1 := by
  simp [low, gram, q0, q2, trace, Matrix.mul_apply, Fin.sum_univ_eight,
    Fin.sum_univ_two, Fin.isValue, Matrix.conjTranspose_apply, Complex.real_smul]
  norm_num

private lemma qg : high.trace = 1 := by
  simp [high, gram, q0, trace, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_two,
    Fin.isValue, Matrix.conjTranspose_apply, map_ofNat, Complex.real_smul]
  norm_num

private lemma low_AB : marginalAB low = isotropic 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, low, gram, q0, q2, bell, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.ofNat, Fin.isValue, Matrix.conjTranspose_apply,
      Complex.real_smul, marginalAB, isotropic] <;> norm_num

private lemma low_BC : marginalBC low = isotropic 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, low, gram, q0, q2, bell, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.ofNat, Fin.isValue, Matrix.conjTranspose_apply,
      Complex.real_smul, marginalBC, isotropic] <;> norm_num

private lemma qo : marginalAB high = isotropic (3 / 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, high, gram, q0, bell, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.ofNat, Fin.isValue, Matrix.conjTranspose_apply, map_ofNat, Complex.real_smul,
      marginalAB, isotropic] <;> norm_num

private lemma qn : marginalBC high = isotropic (3 / 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, high, gram, q0, bell, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.ofNat, Fin.isValue, Matrix.conjTranspose_apply, map_ofNat, Complex.real_smul,
      marginalBC, isotropic] <;> norm_num

private lemma ql {ρ : Joint} {f : ℝ} (hρ : IsDensity ρ)
    (hA : marginalAB ρ = isotropic f) (hB : marginalBC ρ = isotropic f) :
    0 ≤ f ∧ f ≤ 3 / 4 := by
  have hAB : (onAB * ρ).trace = (f : ℂ) := by rw [qk, hA, q4]
  have hBC : (onBC * ρ).trace = (f : ℂ) := by rw [qj, hB, q4]
  have hlow := q3 qi hρ.1
  have h_factor : f = (1 / 2 : ℝ) * (gram qi * ρ).trace.re := by
    have h := congrArg (fun A : Joint ↦ (A * ρ).trace.re) qp
    simpa [Matrix.smul_mul, trace_smul, Complex.smul_re, hAB] using h
  refine ⟨by linarith only [h_factor, hlow], ?_⟩
  have h0 := q3 (q0 1 (-1) (-1)) hρ.1
  have h_unused := q3 q2 hρ.1
  have h_half := q3 (q0 0 1 (-1)) hρ.1
  have h_witness :
      (3 / 2 : ℝ) - (f + f) =
        (1 / 2 : ℝ) * (gram (q0 1 (-1) (-1)) * ρ).trace.re +
        (3 / 2 : ℝ) * (gram q2 * ρ).trace.re +
        (1 / 2 : ℝ) * (gram (q0 0 1 (-1)) * ρ).trace.re := by
    have h := congrArg (fun A : Joint ↦ (A * ρ).trace.re) qa
    simpa [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
      hρ.2, hAB, hBC, Complex.sub_re, Complex.add_re, Complex.smul_re] using h
  linarith only [h_witness, h0, h_unused, h_half]

private lemma qc (f : ℝ) :
    ((1 - 4 * f / 3 : ℝ) • isotropic 0 + (4 * f / 3 : ℝ) • isotropic (3 / 4)) = isotropic f := by
  simp only [isotropic, smul_add, smul_smul]
  module

private lemma qb {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 3 / 4) :
    ∃ ρ, IsDensity ρ ∧ marginalAB ρ = isotropic f ∧ marginalBC ρ = isotropic f := by
  let t := 4 * f / 3
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hf]
  have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith only [hf']
  let ρ := (1 - t : ℝ) • low + t • high
  have hA : marginalAB ρ = (1 - t : ℝ) • marginalAB low + t • marginalAB high := by
    ext i j
    simp [ρ, marginalAB, Finset.sum_add_distrib]
  have hB : marginalBC ρ = (1 - t : ℝ) • marginalBC low + t • marginalBC high := by
    ext i j
    simp [ρ, marginalBC, Finset.sum_add_distrib]
  refine ⟨ρ, ⟨(qr.smul ht').add (qm.smul ht), ?_⟩, ?_, ?_⟩
  · simp [ρ, trace_add, trace_smul, qq, qg, Complex.real_smul]
  · rw [hA, low_AB, qo, qc]
  · rw [hB, low_BC, qn, qc]

open scoped MatrixOrder

private lemma q7 (A : Rows) {ρ : Joint} (hρ : ρ.PosSemidef)
    (hz : (gram A * ρ).trace.re = 0) : A * ρ = 0 := by
  let X := CFC.sqrt ρ
  have hX : Xᴴ = X := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
  have hXsq : X * X = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have htr : (A * ρ * Aᴴ).trace = 0 := by
    have hpos := (hρ.mul_mul_conjTranspose_same A).trace_nonneg
    apply Complex.ext
    · rw [trace_mul_comm (A * ρ) Aᴴ, ← Matrix.mul_assoc]
      exact hz
    · exact (Complex.nonneg_iff.mp hpos).2.symm
  have hprod : (A * X) * (A * X)ᴴ = A * ρ * Aᴴ := by
    rw [Matrix.conjTranspose_mul, hX, ← Matrix.mul_assoc, Matrix.mul_assoc A X X, hXsq]
  have hz' : A * X = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (hprod ▸ htr)
  rw [← hXsq, ← Matrix.mul_assoc, hz', Matrix.zero_mul]

private noncomputable def q1 : Joint := (1 / 6 : ℝ) • gram (q0 2 1 1)

private lemma qe : (1 : Joint) =
    q1 + (1 / 3 : ℝ) • gram (q0 1 (-1) (-1)) +
      gram q2 + (1 / 2 : ℝ) • gram (q0 0 1 (-1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, q1, gram, Matrix.mul_apply, Fin.sum_univ_two,
      q0, q2, Fin.isValue, Matrix.conjTranspose_apply, map_ofNat,
      Complex.real_smul] <;> norm_num

private lemma q9 {ρ : Joint} (hρ : IsDensity ρ)
    (hA : marginalAB ρ = isotropic (3 / 4)) (hB : marginalBC ρ = isotropic (3 / 4)) :
    q1 * ρ * q1 = ρ := by
  have hAB : (onAB * ρ).trace = (3 / 4 : ℂ) := by
    rw [qk, hA, q4]
    norm_num
  have hBC : (onBC * ρ).trace = (3 / 4 : ℂ) := by
    rw [qj, hB, q4]
    norm_num
  have hu := q3 (q0 1 (-1) (-1)) hρ.1
  have hv := q3 q2 hρ.1
  have hw := q3 (q0 0 1 (-1)) hρ.1
  have hsum : (0 : ℝ) =
        (1 / 2 : ℝ) * (gram (q0 1 (-1) (-1)) * ρ).trace.re +
        (3 / 2 : ℝ) * (gram q2 * ρ).trace.re +
        (1 / 2 : ℝ) * (gram (q0 0 1 (-1)) * ρ).trace.re := by
    have h := congrArg (fun A : Joint ↦ (A * ρ).trace.re) qa
    simp [Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, trace_smul,
      hρ.2, hAB, hBC, Complex.sub_re, Complex.add_re] at h
    norm_num at h ⊢
    exact h
  have hz_u := q7 (q0 1 (-1) (-1)) hρ.1 (by linarith only [hsum, hu, hv, hw])
  have hz_v := q7 q2 hρ.1 (by linarith only [hsum, hu, hv, hw])
  have hz_w := q7 (q0 0 1 (-1)) hρ.1 (by linarith only [hsum, hu, hv, hw])
  have hs : q1 * ρ = ρ := by
    have h := congrArg (fun A : Joint ↦ A * ρ) qe
    simpa [Matrix.add_mul, Matrix.smul_mul, gram, Matrix.mul_assoc, hz_u, hz_v, hz_w] using h.symm
  have hself : q1ᴴ = q1 :=
    ((posSemidef_conjTranspose_mul_self (q0 2 1 1)).smul
      (show 0 ≤ (1 / 6 : ℝ) by norm_num)).isHermitian.eq
  have hs' : ρ * q1 = ρ := by
    simpa only [Matrix.conjTranspose_mul, hself, hρ.1.isHermitian.eq] using
      congrArg (fun A : Joint ↦ Aᴴ) hs
  rw [hs, hs']

private abbrev q8 := Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def q6 (C : q8) : Joint :=
  (q0 2 1 1)ᴴ * C * (q0 2 1 1)

private lemma qd (C : q8) :
    marginalAB (q6 C) 1 1 = C 0 0 ∧
    marginalAB (q6 C) 2 2 = C 1 1 ∧
    marginalAB (q6 C) 0 2 = 2 * C 0 1 ∧
    marginalAB (q6 C) 2 0 = 2 * C 1 0 := by
  simp [q6, marginalAB, Matrix.mul_apply, Fin.sum_univ_two,
    q0, Matrix.conjTranspose_apply, map_ofNat, Fin.isValue]
  ring

private lemma qh {ρ : Joint} (hρ : IsDensity ρ)
    (hA : marginalAB ρ = isotropic (3 / 4)) (hB : marginalBC ρ = isotropic (3 / 4)) :
    ρ = high := by
  let A := q0 2 1 1
  let C : q8 := (1 / 36 : ℝ) • (A * ρ * Aᴴ)
  have h_repr : ρ = q6 C := by
    rw [← q9 hρ hA hB]
    simp only [q1, gram, q6, C, A, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    norm_num
  have hvalues := qd C
  rw [← h_repr, hA] at hvalues
  have hdiag₀ := hvalues.1
  have hdiag₁ := hvalues.2.1
  have hoff₀ := hvalues.2.2.1
  have hoff₁ := hvalues.2.2.2
  norm_num [isotropic, bell, Complex.real_smul, Matrix.one_apply] at hdiag₀ hdiag₁ hoff₀ hoff₁
  have hz₀ : C 0 1 = 0 := by
    have h : (0 : ℂ) = 2 * C 0 1 := by simpa [← Fin.val_eq_val, -Fin.val_eq_zero_iff, Fin.isValue] using hoff₀
    exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have hz₁ : C 1 0 = 0 := by
    have h : (0 : ℂ) = 2 * C 1 0 := by simpa [← Fin.val_eq_val, -Fin.val_eq_zero_iff, Fin.isValue] using hoff₁
    exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have hC : C = (1 / 12 : ℝ) • (1 : q8) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.real_smul, ← hdiag₀, ← hdiag₁, hz₀, hz₁]
  rw [h_repr, hC]
  simp [q6, Matrix.mul_smul, Matrix.smul_mul, gram, high]

theorem q5 :
    ∃! ρ, IsDensity ρ ∧ marginalAB ρ = isotropic (3 / 4) ∧
      marginalBC ρ = isotropic (3 / 4) := by
  exact ⟨high, ⟨⟨qm, qg⟩, qo, qn⟩, fun _ h ↦ qh h.1 h.2.1 h.2.2⟩

private lemma qf (f : ℝ) :
    marginalFirst (isotropic f) = (1 / 2 : ℝ) • 1 ∧
    marginalSecond (isotropic f) = (1 / 2 : ℝ) • 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [← Fin.val_eq_val, -Fin.val_eq_zero_iff, marginalFirst, marginalSecond, isotropic, bell,
      Fin.sum_univ_two, Fin.isValue, Complex.real_smul] <;> ring

end IsotropicQubitExtension

open OMA.S_mo_394635 IsotropicQubitExtension in
theorem OMA.solution : type_of% @OMA.S_mo_394635.main := by
  refine ⟨qf, ?_, q5⟩
  intro f
  constructor
  · rintro ⟨ρ, hρ, hA, hB⟩
    exact ql hρ hA hB
  · rintro ⟨hf, hf'⟩
    exact qb hf hf'
