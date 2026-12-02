import OMAStatements.S_mo_455832
import Mathlib

open Polynomial

universe u

/-- Split separable polynomials lie in `E` for every group `G`: the Galois group fixes the roots. -/
theorem OMA.mem455832 (K : Type u) [Field K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (c : K) (hc : c ≠ 0) (a : Fin n → K) (ha : Function.Injective a) :
    (C c * ∏ i : Fin n, (X - C (a i))) ∈ OMA.S_mo_455832.E K n G := by
  have hne : (C c * ∏ i : Fin n, (X - C (a i)) : K[X]) ≠ 0 :=
    mul_ne_zero (C_ne_zero.2 hc) (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _)
  have hroot : ∀ i : Fin n, algebraMap K (C c * ∏ i : Fin n, (X - C (a i)) : K[X]).SplittingField (a i)
      ∈ (C c * ∏ i : Fin n, (X - C (a i)) : K[X]).rootSet
        (C c * ∏ i : Fin n, (X - C (a i)) : K[X]).SplittingField := by
    intro i
    rw [mem_rootSet]
    refine ⟨hne, ?_⟩
    rw [aeval_algebraMap_apply, map_mul, map_prod, aeval_C]
    have h0 : (∏ j : Fin n, aeval (a i) (X - C (a j) : K[X])) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    rw [h0, mul_zero, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [natDegree_C_mul hc, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  · exact Separable.unit_mul (isUnit_C.2 hc.isUnit) (separable_prod_X_sub_C_iff.2 ha)
  · refine ⟨Equiv.ofBijective (fun i => ⟨_, hroot i⟩) ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      have h1 := congrArg Subtype.val hij
      exact ha ((algebraMap K _).injective h1)
    · rintro ⟨x, hx⟩
      rw [mem_rootSet] at hx
      have h2 := hx.2
      rw [map_mul, map_prod, aeval_C] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd ((map_eq_zero _).1 h3) hc
      · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
        refine ⟨i, Subtype.ext ?_⟩
        simp only [map_sub, aeval_X, aeval_C] at hi
        exact (sub_eq_zero.1 hi).symm
    · intro σ
      refine ⟨1, G.one_mem, fun i => ?_⟩
      simp only [Equiv.Perm.coe_one, id_eq]
      exact σ.commutes (a i)

/-- The generic polynomial `c ∏ (X - a i)` in the variables `c = X none`, `a i = X (some i)`. -/
noncomputable def OMA.gen455832 (K : Type u) [Field K] (n : ℕ) :
    Polynomial (MvPolynomial (Option (Fin n)) K) :=
  C (MvPolynomial.X none) * ∏ i : Fin n, (X - C (MvPolynomial.X (some i)))

/-- Specializing the coefficients of the generic polynomial gives the coefficients of
`c ∏ (X - a i)`. -/
theorem OMA.spec455832 {K L : Type u} [Field K] [Field L] (ι : K →+* L) (n : ℕ)
    (pt : Option (Fin n) → L) (F : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial.eval₂ ι pt
        (MvPolynomial.aeval (fun k : Fin (n + 1) => (OMA.gen455832 K n).coeff k) F)
      = MvPolynomial.eval₂ ι
        (fun k : Fin (n + 1) => (C (pt none) * ∏ i : Fin n, (X - C (pt (some i)))).coeff k) F := by
  have hmap : (OMA.gen455832 K n).map (MvPolynomial.eval₂Hom ι pt)
      = C (pt none) * ∏ i : Fin n, (X - C (pt (some i))) := by
    unfold OMA.gen455832
    simp [Polynomial.map_prod]
  have h : (MvPolynomial.eval₂Hom ι pt).comp
      (MvPolynomial.aeval (fun k : Fin (n + 1) => (OMA.gen455832 K n).coeff k)).toRingHom
      = MvPolynomial.eval₂Hom ι
        (fun k : Fin (n + 1) => (C (pt none) * ∏ i : Fin n, (X - C (pt (some i)))).coeff k) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro k
      simp [← hmap, Polynomial.coeff_map]
  exact RingHom.congr_fun h F

/-- A product over a list as a product over `Fin`. -/
theorem OMA.list455832 {L : Type u} [Field L] (l : List L) (n : ℕ) (h : l.length = n) :
    ∏ i : Fin n, (X - C (l.get (Fin.cast h.symm i)) : L[X]) = (l.map (fun a => X - C a)).prod := by
  subst h
  have e : l.map (fun a => (X - C a : L[X])) = List.ofFn (fun i => (X - C (l.get i) : L[X])) := by
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    rfl
  rw [e, List.prod_ofFn]
  rfl

/-- Over an algebraically closed field, every coefficient vector with nonzero top entry comes from
some `c ∏ (X - a i)`. -/
theorem OMA.split455832 (L : Type u) [Field L] [IsAlgClosed L] (n : ℕ) (v : Fin (n + 1) → L)
    (hv : v (Fin.last n) ≠ 0) :
    ∃ (c : L) (a : Fin n → L), ∀ k : Fin (n + 1),
      (C c * ∏ i : Fin n, (X - C (a i))).coeff k = v k := by
  have hcoeff : ∀ k : Fin (n + 1),
      (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).coeff k = v k := by
    intro k
    rw [finset_sum_coeff, Finset.sum_eq_single k]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hjk
      rw [coeff_C_mul_X_pow, if_neg]
      intro hkj
      exact hjk (Fin.ext hkj.symm)
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hle : (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)
  have hlast : (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).coeff n = v (Fin.last n) :=
    hcoeff (Fin.last n)
  have hdeg : (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hlast]; exact hv))
  have hlead : (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).leadingCoeff = v (Fin.last n) := by
    rw [leadingCoeff, hdeg, hlast]
  have hsplit := IsAlgClosed.splits (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X])
  have heq := hsplit.eq_prod_roots
  have hcard : (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).roots.toList.length = n := by
    rw [Multiset.length_toList, splits_iff_card_roots.1 hsplit, hdeg]
  refine ⟨v (Fin.last n), fun i =>
    (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).roots.toList.get (Fin.cast hcard.symm i),
    fun k => ?_⟩
  rw [OMA.list455832 _ n hcard]
  have e2 : ((∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).roots.toList.map
      (fun a => (X - C a : L[X]))).prod
      = ((∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).roots.map (fun a => X - C a)).prod := by
    conv_rhs => rw [← Multiset.coe_toList (∑ j : Fin (n + 1), C (v j) * X ^ (j : ℕ) : L[X]).roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [e2, ← hlead, ← heq]
  exact hcoeff k

theorem OMA.main455832 (K : Type u) [Field K] [Infinite K] (n : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) (F : MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ p ∈ OMA.S_mo_455832.E K n G,
      MvPolynomial.eval (fun i : Fin (n + 1) => p.coeff (i : ℕ)) F = 0) : F = 0 := by
  -- the pulled-back polynomial vanishes
  have hΘ : MvPolynomial.aeval (fun k : Fin (n + 1) => (OMA.gen455832 K n).coeff k) F = 0 := by
    have hD : MvPolynomial.aeval (fun k : Fin (n + 1) => (OMA.gen455832 K n).coeff k) F
        * ((MvPolynomial.X none : MvPolynomial (Option (Fin n)) K)
          * ∏ i : Fin n, ∏ j : Fin n,
            (if i = j then 1 else (MvPolynomial.X (some i) - MvPolynomial.X (some j)))) = 0 := by
      apply MvPolynomial.funext
      intro pt
      rw [map_zero, map_mul]
      by_cases hgood : pt none ≠ 0 ∧ Function.Injective (fun i : Fin n => pt (some i))
      · have h1 := OMA.spec455832 (RingHom.id K) n pt F
        have h2 := hF _ (OMA.mem455832 K n G (pt none) hgood.1 (fun i => pt (some i)) hgood.2)
        have h3 : MvPolynomial.eval pt
            (MvPolynomial.aeval (fun k : Fin (n + 1) => (OMA.gen455832 K n).coeff k) F) = 0 := by
          show MvPolynomial.eval₂ (RingHom.id K) pt _ = 0
          rw [h1]
          exact h2
        rw [h3, zero_mul]
      · have h4 : MvPolynomial.eval pt ((MvPolynomial.X none : MvPolynomial (Option (Fin n)) K)
            * ∏ i : Fin n, ∏ j : Fin n,
              (if i = j then 1 else (MvPolynomial.X (some i) - MvPolynomial.X (some j)))) = 0 := by
          rw [map_mul, MvPolynomial.eval_X]
          by_cases h0 : pt none = 0
          · rw [h0, zero_mul]
          · have hninj : ¬ Function.Injective (fun i : Fin n => pt (some i)) :=
              fun h => hgood ⟨h0, h⟩
            rw [Function.Injective] at hninj
            push_neg at hninj
            obtain ⟨i, j, hij, hne⟩ := hninj
            rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
            rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ j)]
            rw [if_neg hne, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
            exact sub_eq_zero.2 hij
        rw [h4, mul_zero]
    have hDne : ((MvPolynomial.X none : MvPolynomial (Option (Fin n)) K)
        * ∏ i : Fin n, ∏ j : Fin n,
          (if i = j then 1 else (MvPolynomial.X (some i) - MvPolynomial.X (some j)))) ≠ 0 := by
      refine mul_ne_zero (MvPolynomial.X_ne_zero _) ?_
      refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ?_
      by_cases hij : i = j
      · rw [if_pos hij]
        exact one_ne_zero
      · rw [if_neg hij]
        exact sub_ne_zero.2 fun h => hij (Option.some_injective _ (MvPolynomial.X_injective h))
    exact (mul_eq_zero.1 hD).resolve_right hDne
  -- pass to the algebraic closure
  have hinf : Infinite (AlgebraicClosure K) :=
    Infinite.of_injective (algebraMap K (AlgebraicClosure K)) (RingHom.injective _)
  have hmapzero : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F
      * MvPolynomial.X (Fin.last n) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, map_mul, MvPolynomial.eval_X]
    by_cases hv : v (Fin.last n) = 0
    · rw [hv, mul_zero]
    · obtain ⟨c, a, hca⟩ := OMA.split455832 (AlgebraicClosure K) n v hv
      have h1 := OMA.spec455832 (algebraMap K (AlgebraicClosure K)) n
        (fun o : Option (Fin n) => Option.elim o c a) F
      rw [hΘ, MvPolynomial.eval₂_zero] at h1
      have e : (fun k : Fin (n + 1) => (C c * ∏ i : Fin n, (X - C (a i))).coeff k) = v :=
        funext hca
      simp only [Option.elim] at h1
      rw [e] at h1
      rw [MvPolynomial.eval_map, ← h1, zero_mul]
  have hzero : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F = 0 :=
    (mul_eq_zero.1 hmapzero).resolve_right (MvPolynomial.X_ne_zero _)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [hzero, map_zero])

theorem OMA.solution : type_of% @OMA.S_mo_455832.main :=
  fun K _ _ n G F hF => OMA.main455832 K n G F hF
