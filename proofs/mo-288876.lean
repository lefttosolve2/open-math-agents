import OMAStatements.S_mo_288876

open OMA.S_mo_288876

private lemma mem_truncIdeal_iff {R : Type*} [CommRing R] (n : ℕ) (p : Polynomial R) :
    p ∈ truncIdeal R n ↔ ∀ m < n + 1, p.coeff m = 0 := by
  rw [truncIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩ m hm
    rw [Polynomial.coeff_X_pow_mul']
    exact if_neg (not_le.mpr hm)
  · intro h
    refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (p.coeff (k + (n + 1))), ?_⟩
    ext m
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hm
    · rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial]
      by_cases hdeg : m - (n + 1) < p.natDegree + 1
      · rw [Finset.sum_eq_single (m - (n + 1))]
        · simp [Nat.sub_add_cancel hm]
        · intro k _ hk
          exact if_neg hk
        · intro hmem
          exact absurd (Finset.mem_range.mpr hdeg) hmem
      · have hzero : ∀ k ∈ Finset.range (p.natDegree + 1),
            (if k = m - (n + 1) then p.coeff (k + (n + 1)) else 0) = 0 := by
          intro k hk
          have hklt : k < p.natDegree + 1 := Finset.mem_range.mp hk
          exact if_neg (by omega)
        rw [Finset.sum_eq_zero hzero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · exact h m (not_le.mp hm)

private lemma mk_eq_mk_iff_coeff_eq {R : Type*} [CommRing R] (n : ℕ) (p q : Polynomial R) :
    Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
      ∀ m < n + 1, p.coeff m = q.coeff m := by
  rw [Ideal.Quotient.eq, mem_truncIdeal_iff]
  constructor
  · intro h m hm
    have h0 := h m hm
    rw [Polynomial.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  · intro h m hm
    rw [Polynomial.coeff_sub, h m hm, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_288876.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      exact ⟨Ideal.Quotient.mk (truncIdeal R (n + 1)) p, rfl⟩
    · intro x
      rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
      refine ⟨Polynomial.coeToPowerSeries.ringHom p, ?_⟩
      unfold powerSeriesTrunc
      rw [mk_eq_mk_iff_coeff_eq]
      intro m hm
      rw [PowerSeries.coeff_trunc, if_pos hm]
      exact Polynomial.coeff_coe p m
    · unfold powerSeriesTrunc
      rw [PowerSeries.trunc_one, map_one]
    · intro f g
      unfold powerSeriesTrunc
      rw [map_add, map_add]
    · intro f g
      unfold powerSeriesTrunc
      rw [← map_mul, mk_eq_mk_iff_coeff_eq]
      intro m hm
      rw [PowerSeries.coeff_trunc, if_pos hm, PowerSeries.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl ?_
      intro ab hab
      have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      rw [PowerSeries.coeff_trunc, if_pos (by omega), PowerSeries.coeff_trunc, if_pos (by omega)]
    · intro f
      unfold powerSeriesTrunc truncMap
      rw [Ideal.Quotient.factor_mk, mk_eq_mk_iff_coeff_eq]
      intro m hm
      rw [PowerSeries.coeff_trunc, if_pos (by omega), PowerSeries.coeff_trunc, if_pos hm]
  · intro R _ c hcompat
    let p : ℕ → Polynomial R := fun n => Quotient.out (c n)
    have hp_mk : ∀ n, Ideal.Quotient.mk (truncIdeal R n) (p n) = c n := fun n =>
      Quotient.out_eq (c n)
    have hp_step : ∀ n m, m < n + 1 → (p (n + 1)).coeff m = (p n).coeff m := by
      intro n m hm
      have h1 : Ideal.Quotient.mk (truncIdeal R n) (p (n + 1)) =
          Ideal.Quotient.mk (truncIdeal R n) (p n) := by
        calc
          Ideal.Quotient.mk (truncIdeal R n) (p (n + 1))
              = truncMap R n (Ideal.Quotient.mk (truncIdeal R (n + 1)) (p (n + 1))) := rfl
          _ = truncMap R n (c (n + 1)) := by rw [hp_mk]
          _ = c n := hcompat n
          _ = Ideal.Quotient.mk (truncIdeal R n) (p n) := (hp_mk n).symm
      exact (mk_eq_mk_iff_coeff_eq n (p (n + 1)) (p n)).mp h1 m hm
    have hp_stable : ∀ m d, (p (m + d)).coeff m = (p m).coeff m := by
      intro m d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, hp_step (m + d) m (by omega), ih]
    let f : PowerSeries R := PowerSeries.mk (fun k => (p k).coeff k)
    refine ⟨f, ?_, ?_⟩
    · intro n
      rw [← hp_mk n]
      unfold powerSeriesTrunc
      rw [mk_eq_mk_iff_coeff_eq]
      intro m hm
      rw [PowerSeries.coeff_trunc, if_pos hm, PowerSeries.coeff_mk]
      have hmn : m + (n - m) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
      rw [← hmn, hp_stable m (n - m)]
    · intro g hg
      ext n
      have hgn : powerSeriesTrunc R n g = powerSeriesTrunc R n f := by
        rw [hg n, ← hp_mk n]
        unfold powerSeriesTrunc
        rw [mk_eq_mk_iff_coeff_eq]
        intro m hm
        rw [PowerSeries.coeff_trunc, if_pos hm, PowerSeries.coeff_mk]
        have hmn : m + (n - m) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
        rw [← hmn, hp_stable m (n - m)]
      unfold powerSeriesTrunc at hgn
      have hcoeff := (mk_eq_mk_iff_coeff_eq n _ _).mp hgn n (Nat.lt_succ_self n)
      simpa [PowerSeries.coeff_trunc] using hcoeff
  · intro R _
    refine ⟨?_, ?_⟩
    · ext n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
      cases n with
      | zero =>
        simp [geomSeries, PowerSeries.coeff_zero_X_mul]
      | succ n =>
        simp [geomSeries, PowerSeries.coeff_succ_X_mul]
    · intro n
      set t : K0Proj R n := Ideal.Quotient.mk (truncIdeal R n) Polynomial.X
      have ht_pow : t ^ (n + 1) = 0 := by
        change (Ideal.Quotient.mk (truncIdeal R n) Polynomial.X) ^ (n + 1) = 0
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      refine ⟨?_, ?_⟩
      · have htel : (1 - t) * (∑ k ∈ Finset.range (n + 1), t ^ k) = 1 - t ^ (n + 1) := by
          rw [sub_mul, one_mul, Finset.mul_sum]
          have hshift : ∑ k ∈ Finset.range (n + 1), t * t ^ k =
              ∑ k ∈ Finset.range (n + 1), t ^ (k + 1) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [pow_succ']
          rw [hshift, ← Finset.sum_sub_distrib]
          have hsub := Finset.sum_range_sub' (fun k => t ^ k) (n + 1)
          simpa using hsub
        rw [htel, ht_pow, sub_zero]
      · have hsum_eq : ∑ k ∈ Finset.range (n + 1), t ^ k =
            Ideal.Quotient.mk (truncIdeal R n) (∑ k ∈ Finset.range (n + 1), Polynomial.X ^ k) := by
          rw [map_sum]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [map_pow]
        rw [hsum_eq]
        unfold powerSeriesTrunc
        rw [mk_eq_mk_iff_coeff_eq]
        intro m hm
        rw [PowerSeries.coeff_trunc, if_pos hm, geomSeries, PowerSeries.coeff_mk,
          Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single m]
        · simp [Polynomial.coeff_X_pow]
        · intro k _ hk
          simp [Polynomial.coeff_X_pow, hk.symm]
        · intro hmem
          exact absurd (Finset.mem_range.mpr hm) hmem
  · intro R _ _
    refine ⟨?_, ?_⟩
    · intro p q hpq
      ext n
      have h := congrArg (PowerSeries.coeff n) hpq
      simpa [Polynomial.coeff_coe] using h
    · rintro ⟨p, hp⟩
      have h := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree),
        geomSeries, PowerSeries.coeff_mk] at h
      exact zero_ne_one h
