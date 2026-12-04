import OMAStatements.S_mo_401265

namespace OMA.P_mo_401265

open OMA.S_mo_401265
open scoped LaurentSeries

theorem solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _
  dsimp only
  let K := k⸨X⸩
  let x : K := HahnSeries.single 1 1
  -- X^p - C (algebraMap K (AlgebraicClosure K) x) has a root a in AlgebraicClosure K!
  let P : Polynomial (AlgebraicClosure K) :=
    Polynomial.X ^ p - Polynomial.C (algebraMap K (AlgebraicClosure K) x)
  have hdeg : P.degree ≠ 0 := by
    have hnat : P.natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        exact hp.out.pos
    have hne : P ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hnat; exact hp.out.ne_zero hnat.symm
    rw [Polynomial.degree_eq_natDegree hne, hnat]
    exact_mod_cast hp.out.ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdeg
  have hap : a ^ p = algebraMap K (AlgebraicClosure K) x := by
    simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at ha
    exact ha
  refine ⟨a, hap, ?_⟩
  let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
  rintro ⟨D, hD⟩
  -- View a as an element aL of L!
  let aL : L := ⟨a, IntermediateField.subset_adjoin K {a} rfl⟩
  have haLp : aL ^ p = algebraMap K L x := by
    ext
    exact hap
  -- Apply D to aL ^ p = algebraMap K L x!
  have h1 : D (aL ^ p) = 0 := by
    rw [D.leibniz_pow]
    have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
    have hpK : (p : K) = 0 := by
      rw [← nsmul_one]
      ext n
      rw [HahnSeries.coeff_nsmul, HahnSeries.coeff_zero, nsmul_eq_mul]
      change (p : k) * (1 : K).coeff n = 0
      rw [hpk, zero_mul]
    have hpL : (p : L) = 0 := by
      rw [← map_natCast (algebraMap K L), hpK, map_zero]
    rw [nsmul_eq_mul, hpL, zero_mul]
  have h2 : D (algebraMap K L x) = 1 := by
    rw [hD x]
    have hhasse : LaurentSeries.hasseDeriv k 1 x = 1 := by
      ext n
      rw [LaurentSeries.hasseDeriv_coeff]
      dsimp only [x]
      rw [HahnSeries.coeff_single, HahnSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn
        simp
      · have hn1 : n + 1 ≠ 1 := by omega
        simp [hn, hn1]
    rw [hhasse, map_one]
  rw [haLp] at h1
  exact zero_ne_one (h1.symm.trans h2)

end OMA.P_mo_401265

theorem OMA.solution : type_of% @OMA.S_mo_401265.main :=
  OMA.P_mo_401265.solution
