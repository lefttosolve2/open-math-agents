import OMAStatements.S_mo_234864
import Mathlib

open OMA.S_mo_234864
open scoped MatrixOrder ComplexOrder

open Polynomial in
theorem multiset_eq {ι : Type} [Fintype ι] (g h : ι → ℂ)
    (e : ∏ i, (X - C (g i)) = ∏ i, (X - C (h i))) :
    Finset.univ.val.map g = Finset.univ.val.map h := by
  have hg : ∏ i, (X - C (g i)) = ((Finset.univ.val.map g).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  have hh : ∏ i, (X - C (h i)) = ((Finset.univ.val.map h).map fun a => X - C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [hg, hh] at e
  have := congrArg Polynomial.roots e
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

theorem trace_cfc {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (f : ℝ → ℝ) :
    (cfc f (Matrix.diagonal fun i => (p i : ℂ))).trace = ∑ i, (f (p i) : ℂ) := by
  have hA : (Matrix.diagonal fun i => (p i : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by
      ext i; simp [Complex.conj_ofReal])
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  have e := hA.charpoly_eq
  rw [Matrix.charpoly_diagonal] at e
  have hm := multiset_eq _ _ e
  have := congrArg (fun s => (s.map fun z : ℂ => (f z.re : ℂ)).sum) hm
  simp only [Multiset.map_map] at this
  simp only [Function.comp_apply, Complex.ofReal_re] at this
  exact this.symm

theorem OMA.solution : type_of% @OMA.S_mo_234864.main := by
  intro ι _ _ p hp hs α hα
  have hpsd : (Matrix.diagonal fun i => (p i : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast hp i
  refine ⟨Matrix.diagonal fun i => (p i : ℂ), hpsd, ?_, ?_⟩
  · rw [Matrix.trace_diagonal]; exact_mod_cast hs
  · have h0 : (0 : Matrix ι ι ℂ) ≤ Matrix.diagonal fun i => (p i : ℂ) :=
      Matrix.nonneg_iff_posSemidef.2 hpsd
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real h0, trace_cfc]
    push_cast
    rfl
