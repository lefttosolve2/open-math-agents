import OMAStatements.S_arxiv_2611_14105

namespace OMA.P_arxiv_2611_14105

open Polynomial

theorem hankel {B : Type} [CommRing B] (n : ℕ) (A : Matrix (Fin n) (Fin n) B)
    (h0 : ∀ i j : Fin n, (i : ℕ) + j + 1 < n → A i j = 0)
    (h1 : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → A i j = 1) : IsUnit A.det := by
  have h : (A.submatrix id (Fin.revPerm : Equiv.Perm (Fin n))).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp only [Matrix.submatrix_apply, id, Fin.revPerm_apply]
      apply h1
      rw [Fin.val_rev]
      omega
    · intro i j hij
      simp only [Matrix.submatrix_apply, id, Fin.revPerm_apply]
      apply h0
      rw [Fin.val_rev]
      have : (i : ℕ) < j := hij
      omega
  rw [Matrix.det_permute'] at h
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)

theorem tr_pow {B : Type} [CommRing B] (p : B[X]) (hp : p.Monic) (r : ℕ)
    (hr : p.natDegree = r + 1) (k : ℕ) (hk : k ≤ r) :
    OMA.S_arxiv_2611_14105.trace p hp r (AdjoinRoot.root p ^ k) = if k = r then 1 else 0 := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Subsingleton.elim _ _
  have e : AdjoinRoot.root p ^ k = AdjoinRoot.mk p (X ^ k) := by simp
  have hm : (X ^ k : B[X]) %ₘ p = X ^ k := by
    rw [Polynomial.modByMonic_eq_self_iff hp, Polynomial.degree_X_pow,
      Polynomial.degree_eq_natDegree hp.ne_zero, hr]
    exact_mod_cast Nat.lt_succ_of_le hk
  rw [e]
  simp only [OMA.S_arxiv_2611_14105.trace, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, hm,
    Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  simp [eq_comm]

end OMA.P_arxiv_2611_14105

open OMA.P_arxiv_2611_14105 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14105.main := by
  intro B _ p hp r hr
  let b := (AdjoinRoot.powerBasis' hp).basis
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, ?_⟩
  have hb : ∀ i, b i = AdjoinRoot.root p ^ (i : ℕ) := by
    intro i
    simp [b, PowerBasis.coe_basis]
  have hdim : (AdjoinRoot.powerBasis' hp).dim = r + 1 := by
    rw [AdjoinRoot.powerBasis'_dim, hr]
  have hent : ∀ i j, LinearMap.toMatrix b b.dualBasis (OMA.S_arxiv_2611_14105.pairing p hp r) i j
      = OMA.S_arxiv_2611_14105.trace p hp r (AdjoinRoot.root p ^ ((j : ℕ) + i)) := by
    intro i j
    rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr, hb, hb, pow_add]
    rfl
  have hdet : IsUnit (LinearMap.toMatrix b b.dualBasis
      (OMA.S_arxiv_2611_14105.pairing p hp r)).det := by
    apply hankel
    · intro i j hij
      rw [hent, tr_pow p hp r hr _ (by omega), if_neg (by omega)]
    · intro i j hij
      rw [hent, tr_pow p hp r hr _ (by omega), if_pos (by omega)]
  exact (LinearEquiv.ofIsUnitDet hdet).bijective
