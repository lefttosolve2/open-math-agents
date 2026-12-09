import OMAStatements.S_arxiv_1810_10402
import Mathlib

/-!
Expanding each perturbed trace potential, the coefficient of X is a trace of D times a commutator:
tr (D * (B * C - C * B)), tr (A * (D * C - C * D)) = tr (D * (C * A - A * C)) and
tr (A * (B * D - D * B)) = tr (D * (A * B - B * A)). The trace form is nondegenerate
(`Matrix.ext_iff_trace_mul_left`), so vanishing for all D means each commutator is zero.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_10402.main := by
  intro n A B C
  have htr : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (Polynomial.C.mapMatrix M).trace = Polynomial.C M.trace :=
    fun M => (AddMonoidHom.map_trace Polynomial.C M).symm
  have hT : ∀ M N : Matrix (Fin n) (Fin n) ℂ,
      ((Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix N +
        Polynomial.C.mapMatrix M).trace.coeff 1 = N.trace := by
    intro M N
    rw [Matrix.trace_add, Matrix.trace_smul, htr, htr, smul_eq_mul,
      mul_comm (Polynomial.X : Polynomial ℂ), Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, if_pos rfl, if_neg one_ne_zero, add_zero]
  have hc1 : ∀ D : Matrix (Fin n) (Fin n) ℂ,
      (OMA.S_arxiv_1810_10402.tracePotential
        (OMA.S_arxiv_1810_10402.constantMatrix A +
          (Polynomial.X : Polynomial ℂ) • OMA.S_arxiv_1810_10402.constantMatrix D)
        (OMA.S_arxiv_1810_10402.constantMatrix B)
        (OMA.S_arxiv_1810_10402.constantMatrix C)).coeff 1 = (D * (B * C - C * B)).trace := by
    intro D
    have e : OMA.S_arxiv_1810_10402.tracePotential
        (OMA.S_arxiv_1810_10402.constantMatrix A +
          (Polynomial.X : Polynomial ℂ) • OMA.S_arxiv_1810_10402.constantMatrix D)
        (OMA.S_arxiv_1810_10402.constantMatrix B)
        (OMA.S_arxiv_1810_10402.constantMatrix C) =
        ((Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix (D * (B * C - C * B)) +
          Polynomial.C.mapMatrix (A * (B * C - C * B))).trace := by
      unfold OMA.S_arxiv_1810_10402.tracePotential OMA.S_arxiv_1810_10402.constantMatrix
      congr 1
      simp only [map_mul, map_sub, add_mul, Matrix.smul_mul]
      abel
    rw [e, hT]
  have hc2 : ∀ D : Matrix (Fin n) (Fin n) ℂ,
      (OMA.S_arxiv_1810_10402.tracePotential
        (OMA.S_arxiv_1810_10402.constantMatrix A)
        (OMA.S_arxiv_1810_10402.constantMatrix B +
          (Polynomial.X : Polynomial ℂ) • OMA.S_arxiv_1810_10402.constantMatrix D)
        (OMA.S_arxiv_1810_10402.constantMatrix C)).coeff 1 = (D * (C * A - A * C)).trace := by
    intro D
    have e : OMA.S_arxiv_1810_10402.tracePotential
        (OMA.S_arxiv_1810_10402.constantMatrix A)
        (OMA.S_arxiv_1810_10402.constantMatrix B +
          (Polynomial.X : Polynomial ℂ) • OMA.S_arxiv_1810_10402.constantMatrix D)
        (OMA.S_arxiv_1810_10402.constantMatrix C) =
        ((Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix (A * (D * C - C * D)) +
          Polynomial.C.mapMatrix (A * (B * C - C * B))).trace := by
      unfold OMA.S_arxiv_1810_10402.tracePotential OMA.S_arxiv_1810_10402.constantMatrix
      congr 1
      simp only [map_mul, map_sub, add_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub]
      abel
    rw [e, hT, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_cycle' A D C, Matrix.trace_mul_cycle' C A D, Matrix.trace_mul_cycle' A C D]
  have hc3 : ∀ D : Matrix (Fin n) (Fin n) ℂ,
      (OMA.S_arxiv_1810_10402.tracePotential
        (OMA.S_arxiv_1810_10402.constantMatrix A)
        (OMA.S_arxiv_1810_10402.constantMatrix B)
        (OMA.S_arxiv_1810_10402.constantMatrix C +
          (Polynomial.X : Polynomial ℂ) • OMA.S_arxiv_1810_10402.constantMatrix D)).coeff 1 =
        (D * (A * B - B * A)).trace := by
    intro D
    have e : OMA.S_arxiv_1810_10402.tracePotential
        (OMA.S_arxiv_1810_10402.constantMatrix A)
        (OMA.S_arxiv_1810_10402.constantMatrix B)
        (OMA.S_arxiv_1810_10402.constantMatrix C +
          (Polynomial.X : Polynomial ℂ) • OMA.S_arxiv_1810_10402.constantMatrix D) =
        ((Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix (A * (B * D - D * B)) +
          Polynomial.C.mapMatrix (A * (B * C - C * B))).trace := by
      unfold OMA.S_arxiv_1810_10402.tracePotential OMA.S_arxiv_1810_10402.constantMatrix
      congr 1
      simp only [map_mul, map_sub, add_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub]
      abel
    rw [e, hT, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_cycle' A B D, Matrix.trace_mul_cycle' A D B, Matrix.trace_mul_cycle' B A D]
  have hnd : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ D : Matrix (Fin n) (Fin n) ℂ, (D * M).trace = 0) ↔ M = 0 := by
    intro M
    constructor
    · intro h
      refine Matrix.ext_iff_trace_mul_left.2 (fun D => ?_)
      rw [Matrix.mul_zero, Matrix.trace_zero]
      exact h D
    · rintro rfl D
      rw [Matrix.mul_zero, Matrix.trace_zero]
  constructor
  · intro h
    have k1 : B * C - C * B = 0 := (hnd _).1 (fun D => (hc1 D).symm.trans (h D).1)
    have k2 : C * A - A * C = 0 := (hnd _).1 (fun D => (hc2 D).symm.trans (h D).2.1)
    have k3 : A * B - B * A = 0 := (hnd _).1 (fun D => (hc3 D).symm.trans (h D).2.2)
    exact ⟨sub_eq_zero.1 k3, sub_eq_zero.1 k1, (sub_eq_zero.1 k2).symm⟩
  · rintro ⟨hab, hbc, hac⟩ D
    have k1 : B * C - C * B = 0 := sub_eq_zero.2 hbc.eq
    have k2 : C * A - A * C = 0 := sub_eq_zero.2 hac.eq.symm
    have k3 : A * B - B * A = 0 := sub_eq_zero.2 hab.eq
    exact ⟨(hc1 D).trans ((hnd _).2 k1 D), (hc2 D).trans ((hnd _).2 k2 D),
      (hc3 D).trans ((hnd _).2 k3 D)⟩
