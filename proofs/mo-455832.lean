import OMAStatements.S_mo_455832
import Mathlib

namespace OMA.S_mo_455832

open Polynomial

theorem multiset_fn {α : Type*} (s : Multiset α) (n : ℕ) (h : Multiset.card s = n) :
    ∃ a : Fin n → α, Multiset.map a Finset.univ.val = s := by
  induction s using Quotient.inductionOn with
  | _ l =>
    have h' : l.length = n := by simpa using h
    subst h'
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

theorem mem_E {K : Type*} [Field K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (c : K)
    (a : Fin n → K) (hc : c ≠ 0) (ha : Function.Injective a) :
    (C c * ∏ i : Fin n, (X - C (a i)) : Polynomial K) ∈ E K n G := by
  set p : Polynomial K := C c * ∏ i : Fin n, (X - C (a i)) with hp
  have hsplit : p.Splits := (Splits.prod (fun i _ => Splits.X_sub_C (a i))).C_mul c
  have hsep : p.Separable :=
    Separable.unit_mul (isUnit_C.mpr hc.isUnit) (separable_prod_X_sub_C_iff.mpr ha)
  have hdeg : p.natDegree = n := by
    rw [hp, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hcard : Fintype.card (p.rootSet p.SplittingField) = n := by
    rw [card_rootSet_eq_natDegree hsep (SplittingField.splits p), hdeg]
  have : Fact p.Splits := ⟨hsplit⟩
  refine ⟨hdeg, hsep, (Fintype.equivFinOfCardEq hcard).symm, fun σ => ⟨1, G.one_mem, fun i => ?_⟩⟩
  have h1 : σ = 1 := Subsingleton.elim _ _
  rw [h1]
  rfl

/-- The generic split polynomial `c (x - a_1) ... (x - a_n)`. -/
noncomputable def coefPoly (K : Type*) [Field K] (n : ℕ) :
    Polynomial (MvPolynomial (Fin (n + 1)) K) :=
  C (MvPolynomial.X 0) * ∏ i : Fin n, (X - C (MvPolynomial.X i.succ))

/-- `F` evaluated at the coefficients of the generic split polynomial. -/
noncomputable def pull {K : Type*} [Field K] (n : ℕ) (F : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.aeval (fun k : Fin (n + 1) => (coefPoly K n).coeff (k : ℕ)) F

theorem spec {K : Type*} [Field K] (n : ℕ) (F : MvPolynomial (Fin (n + 1)) K)
    (L : Type*) [Field L] [Algebra K L] (x : Fin (n + 1) → L) :
    MvPolynomial.aeval x (pull n F) =
    MvPolynomial.aeval (fun k : Fin (n + 1) =>
      ((C (x 0) * ∏ i : Fin n, (X - C (x i.succ)) : Polynomial L).coeff (k : ℕ))) F := by
  have h1 := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := K)
    (f := fun k : Fin (n + 1) => (coefPoly K n).coeff (k : ℕ))
    (MvPolynomial.aeval x : MvPolynomial (Fin (n + 1)) K →ₐ[K] L)) F
  rw [AlgHom.comp_apply] at h1
  rw [pull, h1]
  congr 1
  congr 1
  funext k
  have h2 := Polynomial.coeff_map (p := coefPoly K n)
    ((MvPolynomial.aeval x : MvPolynomial (Fin (n + 1)) K →ₐ[K] L) :
      MvPolynomial (Fin (n + 1)) K →+* L) (k : ℕ)
  refine h2.symm.trans ?_
  congr 1
  simp [coefPoly, Polynomial.map_mul, Polynomial.map_prod]

end OMA.S_mo_455832

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  classical
  have step2 : ∀ x : Fin (n + 1) → K, x 0 ≠ 0 → Function.Injective (fun i : Fin n => x i.succ) →
      MvPolynomial.eval x (OMA.S_mo_455832.pull n F) = 0 := by
    intro x hx0 hinj
    have hmem := OMA.S_mo_455832.mem_E n G (x 0) (fun i : Fin n => x i.succ) hx0 hinj
    have h1 := hF _ hmem
    have h2 := OMA.S_mo_455832.spec n F K x
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval] at h2
    rw [h2]
    exact h1
  have hG0 : OMA.S_mo_455832.pull n F = 0 := by
    set D : MvPolynomial (Fin (n + 1)) K := MvPolynomial.X 0 * ∏ i : Fin n, ∏ j : Fin n,
      (if i = j then 1 else (MvPolynomial.X i.succ - MvPolynomial.X j.succ)) with hD
    have hD0 : D ≠ 0 := by
      refine mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      split_ifs with hij
      · exact one_ne_zero
      · exact sub_ne_zero.mpr fun h => hij (Fin.succ_injective _ (MvPolynomial.X_injective h))
    have hprod : OMA.S_mo_455832.pull n F * D = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, map_zero]
      by_cases hx : x 0 ≠ 0 ∧ Function.Injective (fun i : Fin n => x i.succ)
      · rw [step2 x hx.1 hx.2, zero_mul]
      · have hDx : MvPolynomial.eval x D = 0 := by
          rw [hD, map_mul, MvPolynomial.eval_X]
          by_cases hx0 : x 0 = 0
          · rw [hx0, zero_mul]
          · have hni : ¬ Function.Injective (fun i : Fin n => x i.succ) := fun h => hx ⟨hx0, h⟩
            obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hni
            rw [map_prod]
            apply mul_eq_zero_of_right
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            rw [map_prod]
            apply Finset.prod_eq_zero (Finset.mem_univ j)
            rw [if_neg hne, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
            exact sub_eq_zero.mpr hij
        rw [hDx, mul_zero]
    exact (mul_eq_zero.mp hprod).resolve_right hD0
  have : Infinite (AlgebraicClosure K) :=
    Infinite.of_injective _ (algebraMap K (AlgebraicClosure K)).injective
  have step4 : ∀ y : Fin (n + 1) → AlgebraicClosure K, y (Fin.last n) ≠ 0 →
      MvPolynomial.aeval y F = 0 := by
    intro y hy
    set q : Polynomial (AlgebraicClosure K) := ∑ k : Fin (n + 1), monomial (k : ℕ) (y k) with hq
    have hcoeff : ∀ k : Fin (n + 1), q.coeff (k : ℕ) = y k := by
      intro k
      rw [hq, finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        rw [coeff_monomial, if_neg]
        exact fun h => hb (Fin.ext h)
      · simp
    have hdeg : q.natDegree = n := by
      apply le_antisymm
      · apply natDegree_sum_le_of_forall_le
        intro k _
        exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp k.2)
      · apply le_natDegree_of_ne_zero
        have h3 := hcoeff (Fin.last n)
        simp only [Fin.val_last] at h3
        rw [h3]
        exact hy
    have hlead : q.leadingCoeff = y (Fin.last n) := by
      rw [leadingCoeff, hdeg]
      exact hcoeff (Fin.last n)
    have hsp : q.Splits := IsAlgClosed.splits q
    obtain ⟨a, ha⟩ := OMA.S_mo_455832.multiset_fn q.roots n
      (by rw [← hsp.natDegree_eq_card_roots, hdeg])
    have hfac : q = C (y (Fin.last n)) * ∏ i : Fin n, (X - C (a i)) := by
      conv_lhs => rw [hsp.eq_prod_roots, hlead, ← ha]
      rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    have h1 := OMA.S_mo_455832.spec n F (AlgebraicClosure K) (Fin.cons (y (Fin.last n)) a)
    rw [hG0, map_zero] at h1
    simp only [Fin.cons_zero, Fin.cons_succ] at h1
    rw [← hfac] at h1
    have h4 : (fun k : Fin (n + 1) => q.coeff (k : ℕ)) = y := funext hcoeff
    rw [h4] at h1
    exact h1.symm
  have hmap : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F = 0 := by
    have hprod : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F *
        MvPolynomial.X (Fin.last n) = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [map_mul, map_zero, MvPolynomial.eval_X, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      by_cases hy : y (Fin.last n) = 0
      · rw [hy, mul_zero]
      · rw [step4 y hy, zero_mul]
    exact (mul_eq_zero.mp hprod).resolve_right (MvPolynomial.X_ne_zero _)
  exact MvPolynomial.map_injective _ (algebraMap K (AlgebraicClosure K)).injective
    (by rw [hmap, map_zero])
