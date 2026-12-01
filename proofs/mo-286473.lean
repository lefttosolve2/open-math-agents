import OMAStatements.S_mo_286473
import Mathlib

open MvPolynomial OMA.S_mo_286473

private lemma derivP {n : ℕ} (k : ℕ) (i : Fin n) : pderiv i (psum (Fin n) ℝ (k+1)) = ((k+1 : ℕ) : ℝ) • X i ^ k := by
  classical
  simp [psum, pderiv_X, Pi.single_apply, mul_ite, Algebra.smul_def, eq_comm]

theorem OMA.solution : type_of% @OMA.S_mo_286473.main := by
  classical
  intro n hn k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  let f := psum (Fin n) ℝ (m+2)
  refine ⟨IsHomogeneous.sum _ _ _ (fun i _ => ?_), psum_isSymmetric _ _ _, ?_⟩
  · simpa using (isHomogeneous_X ℝ i).pow (m+2)
  let V := Submodule.span ℝ (Set.range (fun i : Fin n => pderiv i f))
  have he : E f ∈ V := by
    apply Submodule.sum_mem
    intro j _
    have h : X j * pderiv j (pderiv j f) = ((m+1 : ℕ) : ℝ) • pderiv j f := by
      simp [f, derivP, pderiv_pow, pderiv_X, Algebra.smul_def]
      rw [pow_succ]
      ring
    rw [h]
    exact V.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  have hv : Submodule.span ℝ (A f) = V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x (hx | hx)
      · exact Submodule.subset_span hx
      · have hxe : x = E f := hx
        subst x
        exact he
    · exact Submodule.span_mono Set.subset_union_left
  change Module.finrank ℝ (Submodule.span ℝ (A f)) = n
  rw [hv]
  apply (finrank_span_eq_card _).trans (Fintype.card_fin n)
  rw [linearIndependent_iff']
  intro s g h i hi
  have hh := congrArg (eval (fun j : Fin n => if j = i then (1:ℝ) else 0)) h
  simp [f, derivP, Algebra.smul_def, apply_ite, hi, pow_succ] at hh
  exact hh.resolve_right (by positivity)
