import OMAStatements.S_mo_120589
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Factorization.Basic

-- f and g stay coprime in ℚ[X] (Gauss's lemma), so a f + b g = 1 there; clearing denominators
-- gives A f + B g = N in ℤ[X] with N ≠ 0, and a common prime divisor of f(n), g(n) divides N.

namespace OMA.P120589

open Polynomial

theorem coprime_map (f g : ℤ[X]) (hf : Irreducible f) (hg : Irreducible g)
    (hfg : ¬ Associated f g) :
    IsCoprime (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) := by
  by_cases hd : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd, Polynomial.map_C]
    have hc : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf.ne_zero
      rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]
    have hu : IsUnit (C (algebraMap ℤ ℚ (f.coeff 0))) := by
      rw [isUnit_C, isUnit_iff_ne_zero]
      simpa using hc
    obtain ⟨w, hw⟩ := hu
    exact ⟨((w⁻¹ : (ℚ[X])ˣ) : ℚ[X]), 0, by rw [← hw]; simp⟩
  · have hfp := hf.isPrimitive hd
    have hF := (hfp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hf
    rcases hF.isCoprime_or_dvd (g.map (algebraMap ℤ ℚ)) with h | h
    · exact h
    · exact absurd (hf.associated_of_dvd hg
        ((hfp.dvd_iff_fraction_map_dvd_fraction_map ℚ).2 h)) hfg

theorem bezout (f g : ℤ[X]) (hf : Irreducible f) (hg : Irreducible g)
    (hfg : ¬ Associated f g) :
    ∃ A B : ℤ[X], ∃ N : ℤ, N ≠ 0 ∧ A * f + B * g = (N : ℤ[X]) := by
  obtain ⟨a, b, hab⟩ := coprime_map f g hf hg hfg
  obtain ⟨u, hu, hua⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨v, hv, hvb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  refine ⟨(v : ℤ[X]) * IsLocalization.integerNormalization (nonZeroDivisors ℤ) a,
    (u : ℤ[X]) * IsLocalization.integerNormalization (nonZeroDivisors ℤ) b, u * v,
    mul_ne_zero (nonZeroDivisors.ne_zero hu) (nonZeroDivisors.ne_zero hv), ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, hua, hvb, Polynomial.map_intCast, Polynomial.map_intCast,
    Polynomial.map_intCast, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  linear_combination ((u : ℚ[X]) * (v : ℚ[X])) * hab

end OMA.P120589

open Polynomial OMA.P120589 in
theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hfg
  obtain ⟨A, B, N, hN, hAB⟩ := bezout f g hf hg hfg
  refine (Nat.divisors N.natAbs).finite_toSet.subset ?_
  rintro p ⟨_, n, h1, h2⟩
  have he := congrArg (Polynomial.eval n) hAB
  rw [eval_add, eval_mul, eval_mul, eval_intCast] at he
  have hp : (p : ℤ) ∣ N := by
    have hd := dvd_add (dvd_mul_of_dvd_right h1 (eval n A)) (dvd_mul_of_dvd_right h2 (eval n B))
    rw [he, Int.cast_id] at hd
    exact hd
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 hp), Int.natAbs_ne_zero.2 hN⟩
