import OMAStatements.S_mo_288876
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w7A

open OMA.S_mo_288876

theorem mkEqIff {R : Type} [CommRing R] (n : ℕ) (p q : Polynomial R) :
    Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
      ∀ d < n + 1, p.coeff d = q.coeff d := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp [sub_eq_zero]

theorem mkTruncCoe {R : Type} [CommRing R] (n : ℕ) (p : Polynomial R) :
    Ideal.Quotient.mk (truncIdeal R n) (PowerSeries.trunc (n + 1) (p : PowerSeries R)) =
      Ideal.Quotient.mk (truncIdeal R n) p := by
  rw [mkEqIff]
  intro d hd
  simp [PowerSeries.coeff_trunc, hd, Polynomial.coeff_coe]

theorem pstMul {R : Type} [CommRing R] (n : ℕ) (f g : PowerSeries R) :
    powerSeriesTrunc R n (f * g) = powerSeriesTrunc R n f * powerSeriesTrunc R n g := by
  unfold powerSeriesTrunc
  rw [← map_mul, ← mkTruncCoe n (PowerSeries.trunc (n + 1) f * PowerSeries.trunc (n + 1) g), Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc]

theorem partOne (R : Type) [CommRing R] (n : ℕ) :
      Function.Surjective (truncMap R n) ∧
      Function.Surjective (powerSeriesTrunc R n) ∧
      powerSeriesTrunc R n 1 = 1 ∧
      (∀ f g : PowerSeries R,
        powerSeriesTrunc R n (f + g) = powerSeriesTrunc R n f + powerSeriesTrunc R n g) ∧
      (∀ f g : PowerSeries R,
        powerSeriesTrunc R n (f * g) = powerSeriesTrunc R n f * powerSeriesTrunc R n g) ∧
      (∀ f : PowerSeries R,
        truncMap R n (powerSeriesTrunc R (n + 1) f) = powerSeriesTrunc R n f) := by
  refine ⟨?_, ?_, ?_, ?_, pstMul n, ?_⟩
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ p, by simp [truncMap]⟩
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(p : PowerSeries R), mkTruncCoe n p⟩
  · unfold powerSeriesTrunc
    rw [← map_one (Ideal.Quotient.mk (truncIdeal R n)), mkEqIff]
    intro d hd
    simp [PowerSeries.coeff_trunc, hd, Polynomial.coeff_one, PowerSeries.coeff_one]
  · intro f g
    unfold powerSeriesTrunc
    rw [← map_add, mkEqIff]
    intro d hd
    simp [PowerSeries.coeff_trunc, hd]
  · intro f
    unfold powerSeriesTrunc truncMap
    rw [Ideal.Quotient.factor_mk, mkEqIff]
    intro d hd
    simp [PowerSeries.coeff_trunc, hd, show d < n + 1 + 1 by omega]

theorem partTwo (R : Type) [CommRing R] (c : ∀ n : ℕ, K0Proj R n)
    (hc : ∀ n : ℕ, truncMap R n (c (n + 1)) = c n) :
    ∃! f : PowerSeries R, ∀ n : ℕ, powerSeriesTrunc R n f = c n := by
  choose p hp using fun n => Ideal.Quotient.mk_surjective (c n)
  have key : ∀ n d, d ≤ n → (p n).coeff d = (p d).coeff d := by
    intro n
    induction n with
    | zero => intro d hd; obtain rfl : d = 0 := by omega
              rfl
    | succ n ih =>
      intro d hd
      rcases Nat.lt_or_ge d (n + 1) with h | h
      · have e := hc n
        rw [← hp (n + 1), ← hp n] at e
        simp only [truncMap, Ideal.Quotient.factor_mk] at e
        rw [mkEqIff] at e
        rw [e d h, ih d (by omega)]
      · obtain rfl : d = n + 1 := by omega
        rfl
  refine ⟨PowerSeries.mk (fun d => (p d).coeff d), ?_, ?_⟩
  · intro n
    rw [← hp n]
    unfold powerSeriesTrunc
    rw [mkEqIff]
    intro d hd
    simp [PowerSeries.coeff_trunc, hd, key n d (by omega)]
  · intro g hg
    ext d
    have e := hg d
    rw [← hp d] at e
    unfold powerSeriesTrunc at e
    rw [mkEqIff] at e
    have := e d (by omega)
    simpa [PowerSeries.coeff_trunc] using this

theorem partThree (R : Type) [CommRing R] :
      ((1 - PowerSeries.X) * geomSeries R = 1) ∧
      ∀ n : ℕ,
        let t : K0Proj R n := Ideal.Quotient.mk (truncIdeal R n) Polynomial.X
        (1 - t) * (∑ k ∈ Finset.range (n + 1), t ^ k) = 1 ∧
        powerSeriesTrunc R n (geomSeries R) = ∑ k ∈ Finset.range (n + 1), t ^ k := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one R
  · intro n t
    refine ⟨?_, ?_⟩
    · rw [mul_neg_geom_sum]
      have : t ^ (n + 1) = 0 := by
        simp only [t, ← map_pow]
        rw [Ideal.Quotient.eq_zero_iff_mem, truncIdeal]
        exact Ideal.mem_span_singleton_self _
      rw [this, sub_zero]
    · simp only [t, ← map_pow, ← map_sum]
      unfold powerSeriesTrunc geomSeries
      rw [mkEqIff]
      intro d hd
      simp [PowerSeries.coeff_trunc, hd, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]

theorem partFour (R : Type) [CommRing R] [Nontrivial R] :
      Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := R)) ∧
      geomSeries R ∉ Set.range (Polynomial.coeToPowerSeries.ringHom (R := R)) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    exact Polynomial.coe_injective (R := R) h
  · rintro ⟨p, hp⟩
    have := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
    simp [geomSeries, Polynomial.coeff_coe] at this

end OMA.X186w7A

theorem OMA.solution : type_of% @OMA.S_mo_288876.main :=
  ⟨OMA.X186w7A.partOne, OMA.X186w7A.partTwo, OMA.X186w7A.partThree, OMA.X186w7A.partFour⟩
