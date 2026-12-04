import OMAStatements.S_mo_348002
import Mathlib

namespace OMA.X_mo_348002
open MvPowerSeries

theorem cc_kill {σ τ R : Type*} [CommRing R] (e : σ ↪ τ) (p : MvPowerSeries τ R) :
    constantCoeff (killCompl e p) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

theorem K {σ τ R : Type*} [CommRing R] (e : σ ↪ τ) {a : τ → MvPowerSeries τ R} (ha : HasSubst a)
    (hb : HasSubst (fun s => killCompl e (a s))) (p : MvPowerSeries τ R) :
    killCompl e (subst a p) = subst (fun s => killCompl e (a s)) p := by
  ext x
  rw [coeff_killCompl, coeff_subst ha, coeff_subst hb]
  apply finsum_congr
  intro d
  congr 1
  rw [← coeff_killCompl, map_finsuppProd]
  simp only [map_pow]

end OMA.X_mo_348002

open MvPowerSeries OMA.X_mo_348002 in
theorem OMA.solution : type_of% @OMA.S_mo_348002.main := by
  intro σ τ R _ _ e f g h n hf0 hfg
  intro rF rG
  haveI : Finite σ := Finite.of_injective e e.injective
  have hFs : HasSubst f := hasSubst_of_constantCoeff_zero hf0
  have hrF : HasSubst rF := hasSubst_of_constantCoeff_zero (fun i => by
    simp only [rF]; rw [cc_kill, hf0])
  have hkF : HasSubst (fun j => killCompl e (f j)) :=
    hasSubst_of_constantCoeff_zero (fun j => by rw [cc_kill, hf0])
  have hX : HasSubst (X : τ → MvPowerSeries τ R) :=
    hasSubst_of_constantCoeff_zero (fun j => constantCoeff_X j)
  have hkX : HasSubst (fun j => killCompl e (X j : MvPowerSeries τ R)) :=
    hasSubst_of_constantCoeff_zero (fun j => by rw [cc_kill, constantCoeff_X])
  have hoff : ∀ j, j ∉ Set.range e → killCompl e (f j) = 0 := by
    intro j hj; rw [hfg j, map_mul, killCompl_X_eq_zero hj, zero_mul]
  have J : ∀ q : MvPowerSeries τ R, subst (fun j => killCompl e (f j)) q = subst rF (killCompl e q) := by
    intro q
    have hq : killCompl e q = subst (fun j => killCompl e (X j : MvPowerSeries τ R)) q := by
      have hs : subst (X : τ → MvPowerSeries τ R) q = q := by rw [subst_self]; rfl
      calc killCompl e q = killCompl e (subst (X : τ → MvPowerSeries τ R) q) := by rw [hs]
        _ = _ := K e hX hkX q
    rw [hq, subst_comp_subst_apply hkX hrF]
    congr 1
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [killCompl_X, subst_X hrF]
    · rw [killCompl_X_eq_zero hj, hoff j hj, ← substAlgHom_apply hrF, map_zero]
  constructor
  · intro i
    show killCompl e (f (e i)) = X i * subst rF (killCompl e (g (e i)))
    rw [hfg (e i), map_mul, killCompl_X, K e hFs hkF, J]
  · rw [← coeff_killCompl, K e hFs hkF, J]
