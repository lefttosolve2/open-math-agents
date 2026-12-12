import OMAStatements.S_mo_288876
import Mathlib
/-- Classes mod X^(n+1) are determined by coefficients ≤ n (X_pow_dvd_iff); everything reduces to coefficient comparisons of truncations; the inverse-limit power series takes its k-th coefficient from level k. -/
theorem OMA.solution : type_of% @OMA.S_mo_288876.main := by
  open OMA.S_mo_288876 in
  have mkEq : ∀ (R : Type) [CommRing R] (n : ℕ) (p q : Polynomial R),
      Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
        ∀ k ≤ n, p.coeff k = q.coeff k := by
    intro R _ n p q
    rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    simp only [Polynomial.coeff_sub, sub_eq_zero]
    exact ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ n
    refine ⟨?_, ?_, ?_, fun f g => ?_, fun f g => ?_, fun f => ?_⟩
    · intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ p, by simp [truncMap, Ideal.Quotient.factor_mk]⟩
    · intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨(p : PowerSeries R), ?_⟩
      rw [powerSeriesTrunc, mkEq]
      intro k hk
      simp [PowerSeries.coeff_trunc, Polynomial.coeff_coe, show k < n + 1 by omega]
    · rw [powerSeriesTrunc, PowerSeries.trunc_one, map_one]
    · rw [powerSeriesTrunc, powerSeriesTrunc, powerSeriesTrunc, ← map_add, mkEq]
      intro k hk
      simp [PowerSeries.coeff_trunc, show k < n + 1 by omega]
    · rw [powerSeriesTrunc, powerSeriesTrunc, powerSeriesTrunc, ← map_mul, mkEq]
      intro k hk
      rw [PowerSeries.coeff_trunc, if_pos (by omega),
        PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g (show k < n + 1 by omega),
        ← Polynomial.coe_mul, Polynomial.coeff_coe]
    · rw [powerSeriesTrunc, powerSeriesTrunc, truncMap, Ideal.Quotient.factor_mk, mkEq]
      intro k hk
      simp [PowerSeries.coeff_trunc, show k < n + 1 by omega, show k < n + 1 + 1 by omega]
  · intro R _ c hc
    choose p hp using fun n => Ideal.Quotient.mk_surjective (c n)
    have step : ∀ m, ∀ k ≤ m, (p (m + 1)).coeff k = (p m).coeff k := by
      intro m
      have := hc m
      rw [← hp, ← hp, truncMap, Ideal.Quotient.factor_mk, mkEq] at this
      exact this
    have compat : ∀ n m, n ≤ m → ∀ k ≤ n, (p m).coeff k = (p n).coeff k := by
      intro n m hnm
      induction m, hnm using Nat.le_induction with
      | base => intros; rfl
      | succ m hm ih => intro k hk; rw [step m k (by omega), ih k hk]
    have hcoef : ∀ (f : PowerSeries R) n, powerSeriesTrunc R n f = c n ↔
        ∀ k ≤ n, PowerSeries.coeff k f = (p n).coeff k := by
      intro f n
      rw [powerSeriesTrunc, ← hp, mkEq]
      refine forall_congr' fun k => forall_congr' fun hk => ?_
      rw [PowerSeries.coeff_trunc, if_pos (by omega)]
    refine ⟨PowerSeries.mk fun k => (p k).coeff k, fun n => ?_, fun g hg => ?_⟩
    · rw [hcoef]
      intro k hk
      rw [PowerSeries.coeff_mk, compat k n hk k le_rfl]
    · ext k
      have := (hcoef g k).1 (hg k) k le_rfl
      rw [this, PowerSeries.coeff_mk]
  · intro R _
    refine ⟨?_, fun n => ?_⟩
    · ext k
      rcases k with _ | k
      · simp [sub_mul, geomSeries]
      · simp [sub_mul, geomSeries, PowerSeries.coeff_succ_X_mul]
    · simp only
      have ht : (Ideal.Quotient.mk (truncIdeal R n) Polynomial.X) ^ (n + 1) = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, truncIdeal]
        exact Ideal.mem_span_singleton_self _
      refine ⟨?_, ?_⟩
      · rw [mul_neg_geom_sum, ht, sub_zero]
      · rw [powerSeriesTrunc]
        simp only [← map_pow, ← map_sum]
        rw [mkEq]
        intro k hk
        simp [PowerSeries.coeff_trunc, geomSeries, Polynomial.finset_sum_coeff,
          Polynomial.coeff_X_pow, show k < n + 1 by omega, Finset.mem_range]
  · intro R _ _
    refine ⟨?_, ?_⟩
    · intro p q h
      simpa [Polynomial.coeToPowerSeries.ringHom_apply] using h
    · rintro ⟨p, hp⟩
      have := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at this
      simp [geomSeries] at this
