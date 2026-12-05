import OMAStatements.S_mo_316313

open PowerSeries OMA.S_mo_316313
open scoped BigOperators

private theorem coeff_poly_mul {F : Type*} [Field F] (Q : Polynomial F)
    (row : ℕ → F) (d n : ℕ) (hd : Q.natDegree ≤ d) (hn : d ≤ n) :
    coeff n ((Q : PowerSeries F) * PowerSeries.mk row) =
      Q.coeff 0 * row n + ∑ i ∈ Finset.range d, Q.coeff (i+1) * row (n-(i+1)) := by
  rw [coeff_mul]
  simp only [Polynomial.coeff_coe, coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * row j)]
  have hs : Finset.range (d+1) ⊆ Finset.range (n+1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hs (fun i hi hnot => by
    rw [Finset.mem_range] at hi hnot
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i)])]
  rw [Finset.sum_range_succ', Nat.sub_zero]
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_316313.main := by
  intro K _ row
  constructor
  · rintro ⟨P, Q, hQ, hPQ⟩
    refine ⟨Q.natDegree, max Q.natDegree (P.natDegree + 1),
      fun i => -(Q.coeff 0)⁻¹ * Q.coeff (i+1), le_max_left _ _, ?_⟩
    intro n hn
    have hd : Q.natDegree ≤ n := (le_max_left _ _).trans hn
    have hp : P.natDegree < n := (le_max_right _ _).trans hn
    have hc := congrArg (coeff n) hPQ
    rw [series, coeff_poly_mul _ _ _ _ le_rfl hd, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt hp] at hc
    simp only [mul_assoc, ← Finset.mul_sum]
    field_simp
    linear_combination hc
  · rintro ⟨d, N, c, hd, hrec⟩
    let Q : Polynomial (RatFunc K) :=
      Polynomial.C 1 + ∑ i ∈ Finset.range d, Polynomial.monomial (i+1) (-c i)
    have hq0 : Q.coeff 0 = 1 := by
      simp [Q, Polynomial.coeff_monomial]
    have hq (i : ℕ) (hi : i < d) : Q.coeff (i+1) = -c i := by
      simp [Q, Polynomial.coeff_monomial, Polynomial.coeff_one, hi]
    have hqd : Q.natDegree ≤ d := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      dsimp only [Q]
      rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
      have hi0 : i ≠ 0 := by omega
      rw [Polynomial.coeff_C, if_neg hi0, zero_add]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_range] at hj
      simp [Polynomial.coeff_monomial, show j+1 ≠ i by omega]
    let A := (Q : PowerSeries (RatFunc K)) * series row
    refine ⟨A.trunc N, Q, by simp [hq0], ?_⟩
    change A = (A.trunc N : PowerSeries (RatFunc K))
    ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · change coeff n ((Q : PowerSeries (RatFunc K)) * PowerSeries.mk row) = 0
      rw [coeff_poly_mul Q row d n hqd (by omega), hq0, one_mul]
      rw [Finset.sum_congr rfl (fun i hi => by rw [hq i (Finset.mem_range.mp hi)]),
        hrec n (by omega)]
      simp only [neg_mul, Finset.sum_neg_distrib, add_neg_cancel]
