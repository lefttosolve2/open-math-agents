import OMAStatements.S_mo_288876
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum

open OMA.S_mo_288876

namespace OMA.P_mo_288876

variable {R : Type} [CommRing R]

theorem quotient_eq (n : ℕ) (p q : Polynomial R) :
    Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
      ∀ k < n + 1, p.coeff k = q.coeff k := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, truncIdeal, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub, sub_eq_zero]

theorem representatives (c : ∀ n, K0Proj R n)
    (hc : ∀ n, truncMap R n (c (n + 1)) = c n) :
    ∃! f : PowerSeries R, ∀ n, powerSeriesTrunc R n f = c n := by
  classical
  choose p hp using fun n => Ideal.Quotient.mk_surjective (c n)
  have step (k n : ℕ) (h : k ≤ n) : (p (n + 1)).coeff k = (p n).coeff k := by
    apply (quotient_eq n _ _).mp _ k (Nat.lt_succ_of_le h)
    change truncMap R n (Ideal.Quotient.mk (truncIdeal R (n + 1)) (p (n + 1))) =
      Ideal.Quotient.mk (truncIdeal R n) (p n)
    rw [hp (n + 1), hp n, hc n]
  have stable (k n : ℕ) (h : k ≤ n) : (p k).coeff k = (p n).coeff k := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ih.trans (step k n h).symm
  let f : PowerSeries R := PowerSeries.mk (fun k => (p k).coeff k)
  have hf (n : ℕ) : powerSeriesTrunc R n f = c n := by
    rw [← hp n]
    apply (quotient_eq n _ _).mpr
    intro k hk
    rw [PowerSeries.coeff_trunc, if_pos hk]
    simpa only [f, PowerSeries.coeff_mk] using stable k n (Nat.le_of_lt_succ hk)
  refine ⟨f, hf, ?_⟩
  intro g hg
  apply PowerSeries.ext
  intro k
  have he : powerSeriesTrunc R k g = powerSeriesTrunc R k f := (hg k).trans (hf k).symm
  simpa only [PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_self k)] using
    (quotient_eq k _ _).mp he k (Nat.lt_succ_self k)

theorem geom_coeff (k : ℕ) : PowerSeries.coeff k (geomSeries R) = 1 :=
  PowerSeries.coeff_mk k _

end OMA.P_mo_288876

open OMA.P_mo_288876

theorem OMA.solution : type_of% @OMA.S_mo_288876.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ n
    refine ⟨Ideal.Quotient.factor_surjective _, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨(p : PowerSeries R), (quotient_eq n _ _).mpr ?_⟩
      intro k hk
      rw [PowerSeries.coeff_trunc, if_pos hk, Polynomial.coeff_coe]
    · simp [powerSeriesTrunc]
    · intro f g
      simp [powerSeriesTrunc, map_add]
    · intro f g
      rw [powerSeriesTrunc, powerSeriesTrunc, powerSeriesTrunc, ← map_mul]
      apply (quotient_eq n _ _).mpr
      intro k hk
      rw [PowerSeries.coeff_trunc, if_pos hk,
        PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hk,
        ← Polynomial.coe_mul, Polynomial.coeff_coe]
    · intro f
      change Ideal.Quotient.mk (truncIdeal R n) (PowerSeries.trunc (n + 1 + 1) f) =
        Ideal.Quotient.mk (truncIdeal R n) (PowerSeries.trunc (n + 1) f)
      apply (quotient_eq n _ _).mpr
      intro k hk
      simp only [PowerSeries.coeff_trunc, if_pos hk, if_pos (Nat.lt_succ_of_lt hk)]
  · intro R _ c hc
    exact representatives c hc
  · intro R _
    constructor
    · apply PowerSeries.ext
      intro k
      rw [sub_mul, one_mul, map_sub, geom_coeff]
      cases k with
      | zero => rw [PowerSeries.coeff_zero_X_mul, sub_zero]; simp
      | succ k => simp [PowerSeries.coeff_succ_X_mul, geom_coeff, PowerSeries.coeff_one]
    · intro n
      dsimp only
      constructor
      · have hnil : (Ideal.Quotient.mk (truncIdeal R n) Polynomial.X) ^ (n + 1) = 0 := by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, truncIdeal]
          exact Ideal.mem_span_singleton_self _
        rw [mul_comm, geom_sum_mul_neg, hnil, sub_zero]
      · unfold powerSeriesTrunc
        rw [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range, map_sum]
        simp only [geom_coeff, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul, map_pow]
  · intro R _ _
    refine ⟨Polynomial.coe_injective R, ?_⟩
    rintro ⟨p, hp⟩
    change (p : PowerSeries R) = geomSeries R at hp
    have h := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
      geom_coeff] at h
    exact zero_ne_one h
