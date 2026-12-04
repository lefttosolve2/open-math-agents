import OMAStatements.S_mo_436225
import Mathlib

/-!
Derivations of the polynomial ring are determined by their values on the variables, which gives
an `A`-linear equivalence with `Fin n → A`; the induced basis is the family of partial derivatives.
The Euler derivation scales each monomial by its weighted degree (`X_mul_pderiv_monomial`), so it
sends `X l` to `w l • X l`, which is not zero, while the partial derivative in a different variable
kills `X l`; hence the Euler derivation is not a basis vector.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_436225.main := by
  intro k _ _ n w h2 hw
  have heuler : ∀ (m : Fin n →₀ ℕ) (r : k),
      OMA.S_mo_436225.euler (k := k) w (monomial m r) = (∑ i, w i * m i) • monomial m r := by
    intro m r
    rw [OMA.S_mo_436225.euler,
      show ⇑(∑ i, (w i • (X i : MvPolynomial (Fin n) k)) • pderiv i :
          OMA.S_mo_436225.Derivations k n) =
        ∑ i, ⇑((w i • (X i : MvPolynomial (Fin n) k)) • pderiv i :
          OMA.S_mo_436225.Derivations k n) from map_sum Derivation.coeFnAddMonoidHom _ _,
      Finset.sum_apply]
    simp_rw [Derivation.smul_apply, smul_eq_mul, smul_mul_assoc, X_mul_pderiv_monomial, smul_smul,
      Finset.sum_smul]
  let e : OMA.S_mo_436225.Derivations k n ≃ₗ[MvPolynomial (Fin n) k]
      (Fin n → MvPolynomial (Fin n) k) :=
    { toFun := fun D i => D (X i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => mkDerivation k v
      left_inv := fun D => derivation_ext (fun i => mkDerivation_X k _ i)
      right_inv := fun v => funext fun i => mkDerivation_X k v i }
  have hb : ∀ i, Module.Basis.ofEquivFun e i = pderiv i := by
    intro i
    rw [Module.Basis.coe_ofEquivFun, pderiv_def]
    rfl
  refine ⟨Module.Basis.ofEquivFun e, hb, ?_, heuler⟩
  rintro ⟨j, hj⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
  obtain ⟨l, hl⟩ := exists_ne j
  have h1 : pderiv j (X l : MvPolynomial (Fin n) k) =
      OMA.S_mo_436225.euler w (monomial (Finsupp.single l 1) (1 : k)) := by
    rw [← hb j, hj]
    rfl
  have hs : (∑ i, w i * (Finsupp.single l 1) i) = w l := by
    simp [Finsupp.single_apply]
  rw [pderiv_X_of_ne hl, heuler, hs, eq_comm, nsmul_eq_mul, mul_eq_zero] at h1
  rcases h1 with h | h
  · exact (hw l).ne' (by exact_mod_cast h)
  · exact one_ne_zero (monomial_eq_zero.1 h)
