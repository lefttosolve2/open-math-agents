import OMAReductions.R_mo_510775_R1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

namespace Sylvester510775

open Polynomial OMA.S_mo_510775

theorem rectangular_aeval {K : Type*} [Field K] {c d : ℕ}
    {B : Matrix (Fin c) (Fin c) K} {C : Matrix (Fin d) (Fin d) K} {P : Matrix (Fin c) (Fin d) K}
    (h : B * P = P * C) (f : K[X]) : aeval B f * P = P * aeval C f := by
  have hp (n : ℕ) : B^n * P = P * C^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
  | monomial n a =>
    simp only [aeval_monomial, ← Algebra.smul_def, Matrix.smul_mul, Matrix.mul_smul, hp]

theorem zero_of_coprime {K : Type*} [Field K] {c d : ℕ}
    {B : Matrix (Fin c) (Fin c) K} {C : Matrix (Fin d) (Fin d) K} {P : Matrix (Fin c) (Fin d) K}
    (h : B * P = P * C) (hBC : IsCoprime B.charpoly C.charpoly) : P = 0 := by
  obtain ⟨u, v, huv⟩ := hBC
  have hc : aeval B C.charpoly * P = 0 := by
    rw [rectangular_aeval h, Matrix.aeval_self_charpoly, Matrix.mul_zero]
  have he := congrArg (fun f : K[X] => aeval B f * P) huv
  simpa only [map_add, map_mul, map_one, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.aeval_self_charpoly, hc, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    Matrix.one_mul] using he.symm

theorem coprime_of_no_common_root {K : Type*} [Field K] [IsAlgClosed K] {f g : K[X]}
    (h : ∀ z, f.IsRoot z → ¬ g.IsRoot z) : IsCoprime f g := by
  apply IsRelPrime.isCoprime
  intro r hrf hrg
  by_contra hn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root r (fun hd => hn (isUnit_iff_degree_eq_zero.mpr hd))
  obtain ⟨a, ha⟩ := hrf
  obtain ⟨b, hb⟩ := hrg
  have root_mul (p : K[X]) : (r*p).IsRoot z := by
    change (r*p).eval z = 0
    rw [eval_mul, hz, zero_mul]
  exact h z (ha ▸ root_mul a) (hb ▸ root_mul b)

end Sylvester510775

open OMA.S_mo_510775 Sylvester510775

theorem OMA.solution : OMA.R_mo_510775_R1.H1 := by
  intro c d B C hB hC P hP
  let ι := algebraMap ℝ ℂ
  have hmul : B.map ι * P.map ι = P.map ι * C.map ι := by
    simpa only [Matrix.map_mul] using congrArg (fun A : Matrix (Fin c) (Fin d) ℝ => A.map ι) hP
  have hcop : IsCoprime (B.map ι).charpoly (C.map ι).charpoly :=
    coprime_of_no_common_root (fun z hz hc => hC z hc (hB z hz))
  have h0 := zero_of_coprime hmul hcop
  ext i j
  apply (FaithfulSMul.algebraMap_injective ℝ ℂ)
  simpa [ι] using congrArg (fun A : Matrix (Fin c) (Fin d) ℂ => A i j) h0
