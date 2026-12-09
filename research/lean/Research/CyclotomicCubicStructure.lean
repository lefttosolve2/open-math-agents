import Research.CyclotomicRootPrimeDensity
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Irreducibility and the conjugates of the real cubic of conductor seven. -/

open Polynomial

namespace CubeCheck.Density

theorem real_seventh_cubic_irreducible : Irreducible (realSeventhCubic.map (algebraMap ℤ ℚ)) := by
  have mon : realSeventhCubic.Monic := by unfold realSeventhCubic; monicity!
  have deg : realSeventhCubic.natDegree = 3 := by unfold realSeventhCubic; compute_degree!
  apply (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply (mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  obtain h := (mem_roots mon.ne_zero).mp hx
  have h0 : x^3+x^2-2*x-1 = 0 := by simpa [IsRoot,realSeventhCubic] using h
  have one : x ∣ 1 := ⟨x^2+x-2, by linear_combination -h0⟩
  obtain rfl | rfl := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr one) <;> norm_num at h0

/-- Once a field contains any one root x, it also contains the other two. -/
theorem real_seventh_cubic_linear_factors {K : Type*} [Field K] (x : K)
    (hx : x^3+x^2-2*x-1 = 0) :
    (X^3+X^2-2*X-1 : K[X]) =
    (X-C x)*(X-C (x^2-2))*(X-C (1-x-x^2)) := by
  have eq := congrArg (C : K → K[X]) hx
  simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_one, map_zero] at eq ⊢
  linear_combination (C x*X+1-(C x)^2) * eq

end CubeCheck.Density
#print axioms CubeCheck.Density.real_seventh_cubic_irreducible
#print axioms CubeCheck.Density.real_seventh_cubic_linear_factors
