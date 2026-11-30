import OMAStatements.S_arxiv_1910_01095

open MvPolynomial OMA.S_arxiv_1910_01095
open scoped BigOperators

namespace OMA.X_arxiv_1910_01095

private def boundedDegree (K : Type) [Field K] (n d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) where
  carrier := {p | p.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' := fun ha hb => (totalDegree_add _ _).trans (max_le ha hb)
  smul_mem' := fun c _ hp => (totalDegree_smul_le c _).trans hp

private theorem blockWeights {K : Type} [Field K] {n d : ℕ}
    (S : Finset (Fin n → K)) (hS : DegreeExceeds S d) (α : Fin n →₀ ℕ) :
    ∃ weight : ↥S → K, ∀ a : Fin n →₀ ℕ, ∑ j, a j ≤ d →
      ∑ x : ↥S, weight x * ∏ j, x.val j ^ a j = if a = α then 1 else 0 := by
  classical
  let V := boundedDegree K n d
  let E : V →ₗ[K] (↥S → K) :=
    LinearMap.pi fun x : ↥S => (aeval x.val).toLinearMap.comp V.subtype
  have hk : LinearMap.ker E = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    refine hS p.val p.property fun x hx => ?_
    exact congrFun hp ⟨x, hx⟩
  obtain ⟨G, hG⟩ := E.exists_leftInverse_of_injective hk
  let L : (↥S → K) →ₗ[K] K := (lcoeff K α).comp (V.subtype.comp G)
  let B := Pi.basisFun K ↥S
  refine ⟨fun x => L (B x), fun a ha => ?_⟩
  let p : V := ⟨monomial a 1, (totalDegree_monomial_le _ _).trans
    (by simpa [Finsupp.sum_fintype] using ha)⟩
  have hex (x : ↥S) : E p x = ∏ j, x.val j ^ a j := by
    change eval x.val (monomial a 1) = _
    simp [eval_monomial, Finsupp.prod_fintype]
  have hL : L (E p) = coeff α p.val := by
    have hGp : G (E p) = p := LinearMap.congr_fun hG p
    change coeff α (G (E p)).val = _
    rw [hGp]
  have hB : (∑ x, (E p x) • B x) = E p := by
    simpa [B] using B.sum_repr (E p)
  calc
    (∑ x : ↥S, L (B x) * ∏ j, x.val j ^ a j) =
        L (∑ x, (E p x) • B x) := by
          rw [map_sum]
          simp [hex, smul_eq_mul, mul_comm]
    _ = coeff α p.val := by rw [hB]; exact hL
    _ = if a = α then 1 else 0 := by simp [p, coeff_monomial, eq_comm]

private noncomputable def blockExp {m : ℕ} {widths : Fin m → ℕ}
    (a : Variables widths →₀ ℕ) (i : Fin m) : Fin (widths i) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => a ⟨i, j⟩)

private theorem blockExp_apply {m : ℕ} {widths : Fin m → ℕ}
    (a : Variables widths →₀ ℕ) (i : Fin m) (j : Fin (widths i)) :
    blockExp a i j = a ⟨i, j⟩ := by
  simp [blockExp]

end OMA.X_arxiv_1910_01095

open OMA.X_arxiv_1910_01095

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_01095.main := by
  classical
  intro K _ m widths _ _ p d S hbound hα hS
  obtain ⟨α, hα, _⟩ := hα
  choose weight hw using fun i => blockWeights (S i) (hS i) (blockExp α i)
  let T := (i : Fin m) → ↥(S i)
  let term (a : Variables widths →₀ ℕ) (i : Fin m) (x : ↥(S i)) : K :=
    ∏ j : Fin (widths i), x.val j ^ a ⟨i, j⟩
  have hsum (a : Variables widths →₀ ℕ) (ha : a ∈ p.support) :
      (∑ t : T, ∏ i, weight i (t i) * term a i (t i)) = if a = α then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i (x : ↥(S i)) => weight i x * term a i x)]
    have hlocal (i : Fin m) :
        (∑ x : ↥(S i), weight i x * term a i x) =
          if blockExp a i = blockExp α i then 1 else 0 := by
      simpa [term, blockExp_apply] using hw i (blockExp a i)
        (by simpa [blockExp_apply, monomialBlockDegree] using hbound a ha i)
    simp_rw [hlocal]
    by_cases he : a = α
    · simp [he]
    · have hdiff : ∃ i, blockExp a i ≠ blockExp α i := by
        by_contra! h
        apply he
        ext j
        rcases j with ⟨i,j⟩
        simpa only [blockExp_apply] using DFunLike.congr_fun (h i) j
      obtain ⟨i, hi⟩ := hdiff
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have evalSum (t : T) :
      p.eval (fun j => (t j.1).val j.2) =
        ∑ a ∈ p.support, p.coeff a * ∏ i, term a i (t i) := by
    rw [eval_eq']
    simp [term, Fintype.prod_sigma]
  have hcoeff :
      (∑ t : T, (∏ i, weight i (t i)) * p.eval (fun j => (t j.1).val j.2)) = p.coeff α := by
    simp_rw [evalSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ a ∈ p.support, p.coeff a *
          (∑ t : T, ∏ i, weight i (t i) * term a i (t i)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.prod_mul_distrib]
        ring
      _ = p.coeff α := by
        rw [Finset.sum_eq_single α]
        · simp [hsum α hα]
        · intro a ha hne
          simp [hsum a ha, hne]
        · exact fun hn => (hn hα).elim
  by_contra! noPoint
  have hzero (t : T) : p.eval (fun j => (t j.1).val j.2) = 0 :=
    noPoint (fun i => (t i).val) (fun i => (t i).property)
  have hne := mem_support_iff.mp hα
  exact hne (by simpa [hzero] using hcoeff.symm)
