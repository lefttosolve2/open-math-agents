import OMAStatements.S_mo_286503

open OMA.S_mo_286503
open scoped RatFunc

namespace OMA.P_mo_286503

lemma algebraMap_X_eq {F : Type*} [Field F] :
    algebraMap (Polynomial F) (LaurentSeries F) Polynomial.X = HahnSeries.single (1 : ℤ) (1 : F) := by
  rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, HahnSeries.ofPowerSeries_X]

lemma algebraMap_C_eq {F : Type*} [Field F] (c : F) :
    algebraMap (Polynomial F) (LaurentSeries F) (Polynomial.C c) = HahnSeries.single (0 : ℤ) c := by
  rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]

lemma algebraMap_monomial_eq {F : Type*} [Field F] (i : ℕ) (c : F) :
    algebraMap (Polynomial F) (LaurentSeries F) (Polynomial.monomial i c) =
      HahnSeries.single (i : ℤ) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, algebraMap_C_eq, algebraMap_X_eq,
    ← RatFunc.single_one_eq_pow, HahnSeries.single_mul_single, zero_add, mul_one]

lemma algebraMap_poly_mul_coeff {F : Type*} [Field F] (q : Polynomial F) (f : LaurentSeries F)
    (n : ℤ) :
    (algebraMap (Polynomial F) (LaurentSeries F) q * f).coeff n =
      ∑ i ∈ q.support, q.coeff i * f.coeff (n - (i : ℤ)) := by
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMap_monomial_eq, HahnSeries.coeff_single_mul]

lemma algebraMap_poly_coeff_eq_zero {F : Type*} [Field F] (p : Polynomial F) (n : ℤ)
    (hn : (p.natDegree : ℤ) + 1 ≤ n) :
    (algebraMap (Polynomial F) (LaurentSeries F) p).coeff n = 0 := by
  rw [p.as_sum_support, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [algebraMap_monomial_eq, HahnSeries.coeff_single, if_neg]
  have hle : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  omega

lemma mp_dir {F : Type*} [Field F] (f : LaurentSeries F)
    (hf : ∃ r : RatFunc F, (r : LaurentSeries F) = f) :
    ∃ q : Polynomial F, q ≠ 0 ∧ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∑ i ∈ q.support, q.coeff i * f.coeff (n - (i : ℤ)) = 0 := by
  rcases hf with ⟨r, rfl⟩
  refine ⟨r.denom, RatFunc.denom_ne_zero r, (r.num.natDegree : ℤ) + 1, fun n hn => ?_⟩
  rw [← algebraMap_poly_mul_coeff]
  have hrat : algebraMap (Polynomial F) (RatFunc F) r.denom * r =
      algebraMap (Polynomial F) (RatFunc F) r.num := by
    conv_lhs => rhs; rw [← RatFunc.num_div_denom r]
    rw [mul_comm]
    refine div_mul_cancel₀ (G₀ := RatFunc F) _ ?_
    intro h0
    exact RatFunc.denom_ne_zero r
      ((IsFractionRing.injective (Polynomial F) (RatFunc F)) (h0.trans (map_zero _).symm))
  have hmul : algebraMap (Polynomial F) (LaurentSeries F) r.denom * (r : LaurentSeries F) =
      algebraMap (Polynomial F) (LaurentSeries F) r.num := by
    have h1 := congrArg (algebraMap (RatFunc F) (LaurentSeries F)) hrat
    rw [map_mul, ← IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (LaurentSeries F),
      ← IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (LaurentSeries F)] at h1
    exact h1
  rw [hmul]
  exact algebraMap_poly_coeff_eq_zero r.num n hn

lemma mpr_dir {F : Type*} [Field F] (f : LaurentSeries F)
    (hf : ∃ q : Polynomial F, q ≠ 0 ∧ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∑ i ∈ q.support, q.coeff i * f.coeff (n - (i : ℤ)) = 0) :
    ∃ r : RatFunc F, (r : LaurentSeries F) = f := by
  rcases hf with ⟨q, hq, N, hN⟩
  set g : LaurentSeries F := algebraMap (Polynomial F) (LaurentSeries F) q * f with hg_def
  have hgN : ∀ n : ℤ, N ≤ n → g.coeff n = 0 := by
    intro n hn
    rw [hg_def, algebraMap_poly_mul_coeff]
    exact hN n hn
  set k : ℕ := (-g.order).toNat
  set h : LaurentSeries F := HahnSeries.single (k : ℤ) (1 : F) * g
  have hh_coeff : ∀ n : ℤ, h.coeff n = g.coeff (n - (k : ℤ)) := by
    intro n
    simp [h, HahnSeries.coeff_single_mul]
  set B : ℕ := (N + (k : ℤ)).toNat
  set p : Polynomial F := ∑ i ∈ Finset.range B, Polynomial.monomial i (h.coeff (i : ℤ))
  have hp : algebraMap (Polynomial F) (LaurentSeries F) p = h := by
    ext n
    rw [map_sum, HahnSeries.coeff_sum]
    by_cases hn0 : 0 ≤ n
    · by_cases hnB : n < (B : ℤ)
      · have hmem : n.toNat ∈ Finset.range B := by
          rw [Finset.mem_range]
          omega
        rw [Finset.sum_eq_single n.toNat]
        · rw [algebraMap_monomial_eq, HahnSeries.coeff_single, if_pos]
          · congr 1
            omega
          · omega
        · intro b _ hb
          rw [algebraMap_monomial_eq, HahnSeries.coeff_single, if_neg]
          omega
        · intro hnot
          exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · symm
          rw [hh_coeff]
          apply hgN
          omega
        · intro b hb
          rw [Finset.mem_range] at hb
          rw [algebraMap_monomial_eq, HahnSeries.coeff_single, if_neg]
          omega
    · rw [Finset.sum_eq_zero]
      · symm
        rw [hh_coeff]
        apply HahnSeries.coeff_eq_zero_of_lt_order
        omega
      · intro b _
        rw [algebraMap_monomial_eq, HahnSeries.coeff_single, if_neg]
        omega
  refine ⟨algebraMap (Polynomial F) (RatFunc F) p /
      algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ k * q), ?_⟩
  change algebraMap (RatFunc F) (LaurentSeries F) _ = f
  rw [RatFunc.algebraMap_apply_div]
  have hq' : Polynomial.X ^ k * q ≠ 0 := mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hq
  have hq'_ne : algebraMap (Polynomial F) (LaurentSeries F) (Polynomial.X ^ k * q) ≠ 0 := by
    intro h0
    exact hq' ((Polynomial.algebraMap_hahnSeries_injective (Γ := ℤ)) (h0.trans (map_zero _).symm))
  rw [div_eq_iff hq'_ne, hp]
  rw [map_mul, map_pow, algebraMap_X_eq, ← RatFunc.single_one_eq_pow]
  simp [h, hg_def, mul_assoc, mul_comm]

end OMA.P_mo_286503

theorem OMA.solution : type_of% @OMA.S_mo_286503.main := by
  intro F _ f
  exact ⟨OMA.P_mo_286503.mp_dir f, OMA.P_mo_286503.mpr_dir f⟩
