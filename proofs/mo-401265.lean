import OMAStatements.S_mo_401265
import Mathlib

open scoped LaurentSeries

theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _
  dsimp only
  set K := k⸨X⸩
  set x : K := HahnSeries.single 1 1
  have hp_pos : 0 < p := hp.out.pos
  let P : Polynomial (AlgebraicClosure K) :=
    Polynomial.X ^ p - Polynomial.C (algebraMap K (AlgebraicClosure K) x)
  have hdeg : P.degree ≠ 0 := by
    have hnat : P.natDegree = p := by
      dsimp [P]
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    have hpos : 0 < P.natDegree := by omega
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdeg
  have ha_pow : a ^ p = algebraMap K (AlgebraicClosure K) x := by
    dsimp [P] at ha
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
    exact ha
  refine ⟨a, ha_pow, ?_⟩
  rintro ⟨D, hD⟩
  let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
  let a' : L := ⟨a, IntermediateField.subset_adjoin K {a} (Set.mem_singleton a)⟩
  have ha'_pow : a' ^ p = algebraMap K L x := by
    apply Subtype.ext
    simpa [a'] using ha_pow
  have hD_pow : ∀ m : ℕ, 1 ≤ m → D (a' ^ m) = (m : L) * a' ^ (m - 1) * D a' := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
      cases m' with
      | zero => simp
      | succ m'' =>
        rw [pow_succ, D.leibniz, ih (by omega)]
        simp only [Nat.add_one_sub_one, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]
        ring
  have hpK : (p : K) = 0 := by
    have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
    rw [← map_natCast (HahnSeries.C : k →+* K), hpk, map_zero]
  have hpL : (p : L) = 0 := by
    rw [← map_natCast (algebraMap K L), hpK, map_zero]
  have hLHS : D (a' ^ p) = 0 := by
    rw [hD_pow p hp_pos, hpL, zero_mul, zero_mul]
  have hhasse : LaurentSeries.hasseDeriv k 1 x = 1 := by
    ext m
    simp [x, LaurentSeries.hasseDeriv]
    rw [HahnSeries.coeff_single]
    by_cases hm : m = 0
    · subst hm; simp
    · simp [hm]
  have hRHS : D (a' ^ p) = 1 := by
    rw [ha'_pow, hD x, hhasse, map_one]
  exact zero_ne_one (hLHS.symm.trans hRHS)
