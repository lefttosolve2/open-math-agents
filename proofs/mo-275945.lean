import OMAStatements.S_mo_275945

namespace Fibers275945

open OMA.S_mo_275945 Set
open scoped Polynomial

noncomputable def support : Fin 2 ↪ (Fin 1 →₀ ℕ) where
  toFun i := if i = 0 then Finsupp.single 0 2 else 0
  inj' := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · have h := congrArg (fun x : Fin 1 →₀ ℕ => x 0) he
      norm_num at h
    · have h := congrArg (fun x : Fin 1 →₀ ℕ => x 0) he
      norm_num at h
    · rfl

def coeff {k : Type} [One k] (t : k) (i : Fin 2) : k := if i = 0 then 1 else t

lemma equation_coeff {k : Type} [CommRing k] (t : k) :
    equation support (coeff t) = MvPolynomial.X 0 ^ 2 + MvPolynomial.C t := by
  rw [equation, Fin.sum_univ_two]
  change MvPolynomial.monomial (if (0 : Fin 2) = 0 then Finsupp.single 0 2 else 0) (coeff t 0) +
    MvPolynomial.monomial (if (1 : Fin 2) = 0 then Finsupp.single 0 2 else 0) (coeff t 1) = _
  simp [coeff, ← MvPolynomial.X_pow_eq_monomial]

lemma initial_integral : IsDomain (hypersurfaceRing (equation support (coeff (1 : ℚ)))) := by
  rw [Ideal.Quotient.isDomain_iff_prime]
  have hp : Irreducible (Polynomial.X ^ 2 + 1 : ℚ[X]) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (Polynomial.X ^ 2 + (1 : ℚ[X])).natDegree = 2 := by
        simpa only [Polynomial.C_1] using
          (Polynomial.natDegree_X_pow_add_C (R := ℚ) (n := 2) (r := 1))
      rw [hd]
      decide
    · intro x hx
      have h : x ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using hx
      nlinarith [sq_nonneg x]
  let e := (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toMulEquiv
  have hm : Irreducible (equation support (coeff (1 : ℚ))) := by
    apply (MulEquiv.irreducible_iff e).mp
    change Irreducible ((MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)) _)
    rw [equation_coeff]
    simpa [MvPolynomial.uniqueAlgEquiv_apply] using hp
  exact (Ideal.span_singleton_prime hm.ne_zero).2 (irreducible_iff_prime.mp hm)

lemma fiber_at_point {k : Type} [Field k] {m : ℕ} (c : Fin m → k) (i : Fin m) :
    fiberCoeff (parameterPoint c) i = algebraMap k (parameterPoint c).asIdeal.ResidueField (c i) := by
  rw [← sub_eq_zero]
  change algebraMap (MvPolynomial (Fin m) k) _ (MvPolynomial.X i) - _ = 0
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin m) k) (parameterPoint c).asIdeal.ResidueField,
    ← map_sub, Ideal.algebraMap_residueField_eq_zero]
  change MvPolynomial.eval c (MvPolynomial.X i - MvPolynomial.C (c i)) = 0
  simp

lemma split_reducible {k : Type} [Field k] [CharZero k] {t : k} (ht : t ≠ 0) :
    ¬ IrreducibleSpace (PrimeSpectrum
      (hypersurfaceRing (MvPolynomial.X (0 : Fin 1) ^ 2 + MvPolynomial.C (-(t ^ 2))))) := by
  let f : MvPolynomial (Fin 1) k := MvPolynomial.X 0 ^ 2 + MvPolynomial.C (-(t ^ 2))
  let J := Ideal.span {f}
  let left : MvPolynomial (Fin 1) k := MvPolynomial.X 0 - MvPolynomial.C t
  let right : MvPolynomial (Fin 1) k := MvPolynomial.X 0 + MvPolynomial.C t
  have hmul : left * right = f := by
    dsimp [left, right, f]
    rw [map_neg, map_pow]
    ring
  intro hirr
  have hprime := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hirr
  have hzero : Ideal.Quotient.mk J left * Ideal.Quotient.mk J right = 0 := by
    rw [← map_mul, hmul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have bad_left : MvPolynomial.eval (fun _ : Fin 1 => -t) left ≠ 0 := by
    simp only [left, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [sub_eq_add_neg, ← neg_add, neg_ne_zero, ← two_mul]
    exact mul_ne_zero two_ne_zero ht
  have bad_right : MvPolynomial.eval (fun _ : Fin 1 => t) right ≠ 0 := by
    simp only [right, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero ht
  have elim_nil (x : MvPolynomial (Fin 1) k) (y : k)
      (hy : MvPolynomial.eval (fun _ : Fin 1 => y) f = 0)
      (hx : MvPolynomial.eval (fun _ : Fin 1 => y) x ≠ 0) :
      Ideal.Quotient.mk J x ∉ nilradical _ := by
    intro hxnil
    let ev := Ideal.Quotient.lift J (MvPolynomial.eval (fun _ : Fin 1 => y))
      (fun p hp => by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        rw [map_mul, hy, zero_mul])
    exact hx (isNilpotent_iff_eq_zero.mp ((mem_nilradical.mp hxnil).map ev))
  have hor := hprime.mem_or_mem (x := Ideal.Quotient.mk J left) (y := Ideal.Quotient.mk J right)
    (by rw [hzero]; exact Ideal.zero_mem _)
  rcases hor with hl | hr
  · exact elim_nil left (-t) (by simp [f]) bad_left hl
  · exact elim_nil right t (by simp [f]) bad_right hr

lemma nearby_square (U : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℚ)))
    (hU : IsOpen U) (hc : parameterPoint (coeff (1 : ℚ)) ∈ U) :
    ∃ t : ℚ, t ≠ 0 ∧ parameterPoint (coeff (-(t ^ 2))) ∈ U := by
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU _ hc
  let g : ℚ[X] := MvPolynomial.eval₂ Polynomial.C (coeff Polynomial.X) f
  have hval (r : ℚ) : g.eval r = MvPolynomial.eval (coeff r) f := by
    rw [MvPolynomial.polynomial_eval_eval₂]
    congr 1
    · ext x
      simp
    · funext i
      by_cases hi : i = 0 <;> simp [coeff, hi]
  have hg : g ≠ 0 := by
    intro he
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hf
    change MvPolynomial.eval (coeff (1 : ℚ)) f = 0
    rw [← hval, he, Polynomial.eval_zero]
  let q : ℚ[X] := -(Polynomial.X ^ 2)
  have hq : q.natDegree = 2 := by simp [q]
  have hcomp : g.comp q ≠ 0 := by
    rw [ne_eq, Polynomial.comp_eq_zero_iff]
    rintro (h | ⟨_, he⟩)
    · exact hg h
    · have h := congrArg Polynomial.natDegree he
      simp [hq, Polynomial.natDegree_C] at h
  let d := Polynomial.X * g.comp q
  have hd : d ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hcomp
  obtain ⟨t, ht⟩ := (d.finite_setOfPred_isRoot hd).exists_notMem
  have heval : t * g.eval (-(t ^ 2)) ≠ 0 := by
    simpa [d, q, Polynomial.IsRoot, Polynomial.eval_comp] using ht
  refine ⟨t, left_ne_zero_of_mul heval, hsub ?_⟩
  apply (PrimeSpectrum.mem_basicOpen _ _).mpr
  change MvPolynomial.eval (coeff (-(t ^ 2))) f ≠ 0
  rw [← hval]
  exact right_ne_zero_of_mul heval

end Fibers275945

open OMA.S_mo_275945 Fibers275945

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275945.main) := by
  intro hop
  obtain ⟨U, hU, hmem, htot⟩ :=
    hop ℚ 1 2 support (coeff 1) (by intro i; simp [coeff]) initial_integral
  obtain ⟨t, ht, htU⟩ := nearby_square U hU hmem
  let p := parameterPoint (coeff (-(t ^ 2)))
  let a : p.asIdeal.ResidueField := algebraMap ℚ _ t
  have ha : a ≠ 0 := by
    simpa only [a, map_zero] using (algebraMap ℚ p.asIdeal.ResidueField).injective.ne ht
  have hcoeff : fiberCoeff p = coeff (-(a ^ 2)) := by
    funext i
    rw [fiber_at_point]
    by_cases hi : i = 0
    · simp [coeff, hi]
    · simp [coeff, hi, a]
  have h := htot p htU (by
    rw [hcoeff]
    intro i
    by_cases hi : i = 0 <;> simp [coeff, hi, ha])
  rw [hcoeff, equation_coeff] at h
  have : CharZero p.asIdeal.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap ℚ p.asIdeal.ResidueField).injective
  exact split_reducible ha h
