import Mathlib

namespace OMA.S_mo_361856

open MvPolynomial

noncomputable abbrev originIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℂ) : MvPolynomial (Fin 2) ℂ →+* ℂ)

instance originIdeal_isPrime : originIdeal.IsPrime :=
  RingHom.ker_isPrime _

noncomputable abbrev O_P := Localization.AtPrime originIdeal

noncomputable def localNormMap (k : ℕ) (hk : 0 < k) (y : PowerSeries ℂ)
    (hy : PowerSeries.constantCoeff y = 0) :
    MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] PowerSeries ℂ :=
  MvPowerSeries.substAlgHom (a := ![PowerSeries.X ^ k, y])
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      fin_cases i
      · simp [hk.ne', show MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℂ) = 0 from
          PowerSeries.constantCoeff_X]
      · exact hy)

theorem main :
    ∀ (f g : MvPolynomial (Fin 2) ℂ) (k : ℕ) (hk : 0 < k) (y : PowerSeries ℂ)
      (hy : PowerSeries.constantCoeff y = 0),
      RingHom.ker (localNormMap k hk y hy).toRingHom =
        Ideal.span {(f : MvPowerSeries (Fin 2) ℂ)} →
      FiniteDimensional ℂ
        ((PowerSeries ℂ) ⧸
          Submodule.restrictScalars ℂ
            (AlgHom.range (localNormMap k hk y hy)).toSubmodule) →
      Module.length O_P
          (O_P ⧸ Ideal.span {algebraMap (MvPolynomial (Fin 2) ℂ) O_P f,
            algebraMap (MvPolynomial (Fin 2) ℂ) O_P g}) =
        (localNormMap k hk y hy (g : MvPowerSeries (Fin 2) ℂ)).order := by
  sorry

end OMA.S_mo_361856
