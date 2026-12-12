import OMAStatements.S_mo_288876
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum

/- The quotient coefficient criterion is the crux.
   ∀ (R : Type) [CommRing R] (n : ℕ) (p q : Polynomial R),
    Ideal.Quotient.mk (OMA.S_mo_288876.truncIdeal R n) p =
      Ideal.Quotient.mk (OMA.S_mo_288876.truncIdeal R n) q ↔
        ∀ k : ℕ, k ≤ n → p.coeff k = q.coeff k. -/

open OMA.S_mo_288876

private theorem quotient_eq_iff_coeff {R : Type} [CommRing R] (n : ℕ)
    (p q : Polynomial R) :
    Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
      ∀ k : ℕ, k ≤ n → p.coeff k = q.coeff k := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub, sub_eq_zero, Nat.lt_succ_iff]

private noncomputable def quotientCoeff {R : Type} [CommRing R] (n k : ℕ) (hk : k ≤ n) :
    K0Proj R n → R :=
  Quotient.lift (fun p : Polynomial R => p.coeff k) (by
    intro p q h
    exact (quotient_eq_iff_coeff n p q).mp (Quotient.sound h) k hk)

private theorem quotientCoeff_mk {R : Type} [CommRing R] (n k : ℕ) (hk : k ≤ n)
    (p : Polynomial R) :
    quotientCoeff n k hk (Ideal.Quotient.mk (truncIdeal R n) p) = p.coeff k := rfl

private theorem quotientCoeff_trunc {R : Type} [CommRing R] (n k : ℕ) (hk : k ≤ n)
    (f : PowerSeries R) :
    quotientCoeff n k hk (powerSeriesTrunc R n f) = PowerSeries.coeff k f := by
  rw [powerSeriesTrunc, quotientCoeff_mk, PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hk)]

private theorem truncMap_mk {R : Type} [CommRing R] (n : ℕ) (p : Polynomial R) :
    truncMap R n (Ideal.Quotient.mk (truncIdeal R (n + 1)) p) =
      Ideal.Quotient.mk (truncIdeal R n) p := by
  unfold truncMap
  exact Ideal.Quotient.factor_mk _ p

private theorem quotientCoeff_transition {R : Type} [CommRing R] (n k : ℕ) (hk : k ≤ n)
    (c : K0Proj R (n + 1)) :
    quotientCoeff n k hk (truncMap R n c) = quotientCoeff (n + 1) k (Nat.le.step hk) c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [truncMap_mk, quotientCoeff_mk, quotientCoeff_mk]

private theorem quotient_ext {R : Type} [CommRing R] {n : ℕ} {c d : K0Proj R n}
    (h : ∀ (k : ℕ) (hk : k ≤ n), quotientCoeff n k hk c = quotientCoeff n k hk d) :
    c = d := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective d
  exact (quotient_eq_iff_coeff n p q).mpr h

theorem OMA.solution : type_of% @OMA.S_mo_288876.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨Ideal.Quotient.mk (truncIdeal R (n + 1)) p, truncMap_mk n p⟩
    · intro c
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨(p : PowerSeries R), (quotient_eq_iff_coeff n _ _).mpr ?_⟩
      intro k hk
      rw [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hk), Polynomial.coeff_coe]
    · simp [powerSeriesTrunc, PowerSeries.trunc_one]
    · intro f g
      simp [powerSeriesTrunc]
    · intro f g
      simp only [powerSeriesTrunc, ← map_mul, quotient_eq_iff_coeff]
      intro k hk
      rw [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hk)]
      simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using
        PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g (Nat.lt_succ_of_le hk)
    · intro f
      simp only [powerSeriesTrunc, truncMap_mk]
      apply (quotient_eq_iff_coeff n _ _).mpr
      intro k hk
      have h₁ : k < n + 1 := Nat.lt_succ_of_le hk
      have h₂ : k < n + 1 + 1 := Nat.lt_succ_of_lt h₁
      simp only [PowerSeries.coeff_trunc, if_pos h₁, if_pos h₂]
  · intro R _ c hc
    have stable (k n : ℕ) (hk : k ≤ n) :
        quotientCoeff n k hk (c n) = quotientCoeff k k le_rfl (c k) := by
      induction n, hk using Nat.le_induction with
      | base => rfl
      | succ n hk ih =>
        calc
          _ = quotientCoeff n k hk (truncMap R n (c (n + 1))) :=
            (quotientCoeff_transition n k hk _).symm
          _ = _ := (congrArg (quotientCoeff n k hk) (hc n)).trans ih
    let f : PowerSeries R := PowerSeries.mk (fun k => quotientCoeff k k le_rfl (c k))
    have hf (k : ℕ) : PowerSeries.coeff k f = quotientCoeff k k le_rfl (c k) :=
      PowerSeries.coeff_mk k (fun i => quotientCoeff i i le_rfl (c i))
    refine ⟨f, ?_, ?_⟩
    · intro n
      apply quotient_ext
      intro k hk
      rw [quotientCoeff_trunc, hf, stable k n hk]
    · intro g hg
      apply PowerSeries.ext
      intro k
      rw [← quotientCoeff_trunc k k le_rfl g, hg k, hf]
  · intro R _
    have coeffGeom (k : ℕ) : PowerSeries.coeff k (geomSeries R) = 1 :=
      PowerSeries.coeff_mk _ _
    constructor
    · apply PowerSeries.ext
      intro k
      rw [sub_mul, one_mul, map_sub, coeffGeom]
      cases k with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ k => simp [PowerSeries.coeff_succ_X_mul, coeffGeom, PowerSeries.coeff_one]
    · intro n
      dsimp only
      constructor
      · have hnil : (Ideal.Quotient.mk (truncIdeal R n) Polynomial.X) ^ (n + 1) = 0 := by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_singleton _)
        rw [mul_comm, geom_sum_mul_neg, hnil, sub_zero]
      · rw [powerSeriesTrunc, PowerSeries.trunc_apply, Nat.Ico_zero_eq_range, map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [coeffGeom, Polynomial.monomial_one_right_eq_X_pow, map_pow]
  · intro R _ _
    constructor
    · intro p q h
      apply Polynomial.ext
      intro k
      have hk := congrArg (PowerSeries.coeff k) h
      change PowerSeries.coeff k (p : PowerSeries R) = PowerSeries.coeff k (q : PowerSeries R) at hk
      simpa only [Polynomial.coeff_coe] using hk
    · rintro ⟨p, hp⟩
      have h := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
      change PowerSeries.coeff (p.natDegree + 1) (p : PowerSeries R) = _ at h
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
        geomSeries, PowerSeries.coeff_mk] at h
      exact zero_ne_one h
