import OMAStatements.S_mo_63828

namespace OMA.X_mo_63828

open OMA.S_mo_63828
open scoped Polynomial

/-- Substitute a scalar diagonal matrix for the generic matrix. -/
private noncomputable def diagonalEval (F : Type) [Field F] (n : ℕ) :
    P F n →+* F[X] :=
  MvPolynomial.eval₂Hom Polynomial.C fun ij => if ij.1 = ij.2 then Polynomial.X else 0

private theorem diagonalEval_d {F : Type} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : diagonalEval F n (d A) = A.charpoly := by
  classical
  unfold d Matrix.charpoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [diagonalEval, Matrix.charmatrix, Matrix.scalar, Matrix.diagonal_apply]

private theorem lowDegreeNonzero {F : Type} [Field F] {q : ℕ}
    (hq : 1 < q - 1) {p : F[X]} (hp : p ≠ 0) (hdeg : p.natDegree < q - 1) :
    (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : F[X]) ^ (q - 1) - Polynomial.X})) p ≠ 0 := by
  intro hz
  have hdiv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have h := Polynomial.natDegree_le_of_dvd hdiv hp
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq F hq] at h
  omega

/-- The q-th power in this quotient acts by substituting the square of the variable. -/
private theorem frob_comp_square (F : Type) [Field F] [Fintype F] (p : F[X]) :
    let q := Fintype.card F
    let J : Ideal F[X] := Ideal.span {(Polynomial.X : F[X]) ^ (q - 1) - Polynomial.X}
    let π := Ideal.Quotient.mk J
    π (p.comp (Polynomial.X ^ 2)) = π p ^ q := by
  let q := Fintype.card F
  let J : Ideal F[X] := Ideal.span {(Polynomial.X : F[X]) ^ (q - 1) - Polynomial.X}
  let π := Ideal.Quotient.mk J
  change π (p.comp (Polynomial.X ^ 2)) = π p ^ q
  have hz : π ((Polynomial.X : F[X]) ^ (q - 1) - Polynomial.X) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hpow : π Polynomial.X ^ (q - 1) = π Polynomial.X := by
    simpa only [map_sub, map_pow, sub_eq_zero] using hz
  have hpow₂ : π Polynomial.X ^ q = π Polynomial.X ^ 2 := by
    have hq : q - 1 + 1 = q := by
      have : 0 < q := Fintype.card_pos
      omega
    calc
      _ = π Polynomial.X ^ (q - 1) * π Polynomial.X := by rw [← pow_succ, hq]
      _ = _ := by rw [hpow, pow_two]
  let φ := FiniteField.frobeniusAlgHom F (F[X] ⧸ J)
  have hC : (φ.toRingHom.comp (π.comp Polynomial.C)) = π.comp Polynomial.C := by
    ext a
    change (π (Polynomial.C a)) ^ q = π (Polynomial.C a)
    rw [← map_pow, ← map_pow, FiniteField.pow_card]
  have heval (x : F[X]) : π (p.comp x) = p.eval₂ (π.comp Polynomial.C) (π x) :=
    Polynomial.hom_eval₂ p Polynomial.C π x
  have hpx : π p = p.eval₂ (π.comp Polynomial.C) (π Polynomial.X) := by
    simpa only [Polynomial.comp_X] using heval Polynomial.X
  change π (p.comp (Polynomial.X ^ 2)) = φ.toRingHom (π p)
  rw [heval, map_pow, hpx, Polynomial.hom_eval₂, hC, ← hpow₂]
  rfl

private theorem charpoly_difference_degree {F : Type} [Field F] {n : ℕ}
    (hn : 0 < n) (A : Matrix (Fin n) (Fin n) F) :
    (A.charpoly.comp (Polynomial.X ^ 2) - A.charpoly).natDegree = n * 2 := by
  have hcomp : (A.charpoly.comp (Polynomial.X ^ 2)).natDegree = n * 2 := by
    simp [Polynomial.natDegree_comp, Matrix.charpoly_natDegree_eq_dim]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, hcomp]
  rw [hcomp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  omega

theorem solve : type_of% @OMA.S_mo_63828.main := by
  classical
  intro t
  refine ⟨6 * t ^ 2 + 2, ?_⟩
  intro F _ _ hlarge A B _ hI
  let q := Fintype.card F
  let f : F[X] := Polynomial.X ^ (q - 1) - Polynomial.X
  let J : Ideal F[X] := Ideal.span {f}
  let π := Ideal.Quotient.mk J
  let e := (π.comp (diagonalEval F (2*t)))
  have he : I F (2*t) ≤ RingHom.ker e := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change e _ = 0
    simp only [e, RingHom.comp_apply, map_sub, map_pow, diagonalEval, MvPolynomial.eval₂Hom_X']
    split_ifs with hij
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
    · simp [zero_pow (show Fintype.card F - 1 ≠ 0 by omega)]
  have hzero : (∏ i, π ((A i).charpoly)) *
      (∏ i, (π ((B i).charpoly) ^ (q - 1) - 1)) = 0 := by
    have h : e ((∏ i, d (A i)) * (∏ i, (d (B i) ^ (q - 1) - 1))) = 0 := he hI
    simpa only [e, RingHom.comp_apply, map_mul, map_prod, map_sub, map_pow, map_one, diagonalEval_d]
      using h
  by_cases ht : t = 0
  · subst t
    have hone : π (1 : F[X]) ≠ 0 :=
      lowDegreeNonzero (show 1 < q - 1 by omega) one_ne_zero (by simpa using (show 0 < q - 1 by omega))
    apply hone
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, map_one] using hzero
  have hq : q - 1 + 1 = q := by omega
  have hfactors (i : Fin t) :
      (π ((B i).charpoly) ^ (q - 1) - 1) * π ((B i).charpoly) =
        π ((B i).charpoly.comp (Polynomial.X ^ 2) - (B i).charpoly) := by
    rw [sub_mul, one_mul, ← pow_succ, hq, map_sub, frob_comp_square F]
  -- Multiplying by the missing characteristic factors makes Frobenius applicable.
  let g : F[X] :=
    (∏ i, (A i).charpoly) *
      ∏ i, ((B i).charpoly.comp (Polynomial.X ^ 2) - (B i).charpoly)
  have hg0 : π g = 0 := by
    simp only [g, map_mul, map_prod, ← hfactors, Finset.prod_mul_distrib]
    rw [← mul_assoc, hzero, zero_mul]
  have hpos : 0 < 2 * t := by omega
  have hB (i : Fin t) :
      (B i).charpoly.comp (Polynomial.X ^ 2) - (B i).charpoly ≠ 0 := by
    intro h
    have := charpoly_difference_degree hpos (B i)
    rw [h, Polynomial.natDegree_zero] at this
    omega
  have hne : g ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (A i).charpoly_monic.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hB i)
  have hdeg : g.natDegree = 6 * t ^ 2 := by
    dsimp [g]
    rw [Polynomial.natDegree_mul
        (Finset.prod_ne_zero_iff.mpr fun i _ => (A i).charpoly_monic.ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun i _ => hB i),
      Polynomial.natDegree_prod _ _ (fun i _ => (A i).charpoly_monic.ne_zero),
      Polynomial.natDegree_prod _ _ (fun i _ => hB i)]
    simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, charpoly_difference_degree hpos,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    ring
  exact lowDegreeNonzero (show 1 < q - 1 by omega) hne (by rw [hdeg]; omega) hg0

end OMA.X_mo_63828

theorem OMA.solution : type_of% @OMA.S_mo_63828.main :=
  OMA.X_mo_63828.solve
