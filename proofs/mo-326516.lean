import OMAStatements.S_mo_326516
import Mathlib

namespace OMA.S_mo_326516

universe u

lemma key {T : Type*} [CommSemiring T] [NoZeroDivisors T]
    (hT : ∀ a b : T, a + b = 0 → a = 0) (h1 : (1 : T) ≠ 0)
    (p : OrdinalCoefficients.{u})
    (Φ : PowerSeries OrdinalCoefficients.{u} →+* T)
    (hΦ : (Φ PowerSeries.X = 0 ↔ Φ (PowerSeries.C p) = 0)) :
    ¬ ∃ s : OrdinalSeriesQuotient p, 1 + s = 0 := by
  let c : RingCon (PowerSeries OrdinalCoefficients.{u}) :=
    { r := fun f g => (Φ f = 0 ↔ Φ g = 0)
      iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
      add' := by
        intro a b x y h h'
        simp only [map_add]
        constructor
        · intro hab
          have ha := hT _ _ hab
          rw [ha, zero_add] at hab
          rw [h.1 ha, h'.1 hab, add_zero]
        · intro hxy
          have hx := hT _ _ hxy
          rw [hx, zero_add] at hxy
          rw [h.2 hx, h'.2 hxy, add_zero]
      mul' := by
        intro a b x y h h'
        simp only [map_mul, mul_eq_zero]
        rw [h, h'] }
  have hle : seriesCongruence p ≤ c := by
    unfold seriesCongruence
    rw [RingCon.ringConGen_le]
    rintro a b ⟨rfl, rfl⟩
    exact hΦ
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn' with
  | h s =>
    have h2 : ((1 + s : PowerSeries OrdinalCoefficients.{u}) : OrdinalSeriesQuotient p) =
        ((0 : PowerSeries OrdinalCoefficients.{u}) : OrdinalSeriesQuotient p) := by
      rw [RingCon.coe_add, RingCon.coe_one, RingCon.coe_zero]; exact hs
    have h3 := hle ((RingCon.eq _).1 h2)
    have h4 : Φ (1 + s) = 0 := h3.2 (map_zero Φ)
    rw [map_add, map_one] at h4
    exact h1 (hT _ _ h4)

theorem sol : type_of% @main := by
  intro p
  have H : ¬ ∃ s : OrdinalSeriesQuotient p, 1 + s = 0 := by
    by_cases hp : MvPolynomial.constantCoeff p = 0
    · refine key (T := ℕ) (fun a b h => by omega) one_ne_zero p
        (MvPolynomial.constantCoeff.comp PowerSeries.constantCoeff) ?_
      simp [hp]
    · refine key (T := PowerSeries ℕ) ?_ one_ne_zero p
        (PowerSeries.map MvPolynomial.constantCoeff) ?_
      · intro a b h
        ext n
        have := congrArg (PowerSeries.coeff n) h
        simp only [map_add, map_zero] at this
        simp only [map_zero]
        omega
      · simp only [PowerSeries.map_X, PowerSeries.map_C]
        refine iff_of_false PowerSeries.X_ne_zero ?_
        intro h
        apply hp
        have := congrArg PowerSeries.constantCoeff h
        simpa using this
  refine ⟨H, ?_⟩
  rintro ⟨e⟩
  exact H ⟨e.symm (-1), by rw [← map_one e.symm, ← map_add, add_neg_cancel, map_zero]⟩

end OMA.S_mo_326516

theorem OMA.solution : type_of% @OMA.S_mo_326516.main := OMA.S_mo_326516.sol
