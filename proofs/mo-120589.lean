import OMAStatements.S_mo_120589
import Mathlib

/-!
Gauss's lemma makes the images of `f, g` in `ℚ[X]` coprime; clearing denominators in a Bézout
identity gives `A f + B g = D` with `D ∈ ℤ \ {0}`, so every such prime divides `D`.
Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_120589

open Polynomial

lemma map_isUnit_of_natDegree_zero {f : ℤ[X]} (hf : f ≠ 0) (h0 : f.natDegree = 0) :
    IsUnit (f.map (algebraMap ℤ ℚ)) := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.map_C]
  apply Polynomial.isUnit_C.mpr
  apply Ne.isUnit
  intro h
  apply hf
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
  have : f.coeff 0 = 0 := (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero])
  rw [this, map_zero]

lemma isCoprime_of_isUnit_left {F G : ℚ[X]} (hF : IsUnit F) : IsCoprime F G := by
  obtain ⟨u, rfl⟩ := hF
  exact ⟨↑u⁻¹, 0, by simp⟩

lemma isCoprime_of_isUnit_right {F G : ℚ[X]} (hG : IsUnit G) : IsCoprime F G := by
  obtain ⟨u, rfl⟩ := hG
  exact ⟨0, ↑u⁻¹, by simp⟩

lemma coprime_map {f g : ℤ[X]} (hf : Irreducible f) (hg : Irreducible g)
    (hfg : ¬ Associated f g) :
    IsCoprime (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ)) := by
  by_cases hf0 : f.natDegree = 0
  · exact isCoprime_of_isUnit_left (map_isUnit_of_natDegree_zero hf.ne_zero hf0)
  by_cases hg0 : g.natDegree = 0
  · exact isCoprime_of_isUnit_right (map_isUnit_of_natDegree_zero hg.ne_zero hg0)
  have hfp := hf.isPrimitive hf0
  have hF : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (hfp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hf
  rw [hF.coprime_iff_not_dvd]
  intro hdvd
  have hdvd' : f ∣ g := (hfp.dvd_iff_fraction_map_dvd_fraction_map ℚ).2 hdvd
  exact hfg (hf.associated_of_dvd hg hdvd')

lemma clear (a : ℚ[X]) : ∃ d : ℤ, d ≠ 0 ∧ ∃ a' : ℤ[X],
    a'.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ d) * a := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors ℤ) a,
    ?_⟩
  rw [h, ← algebraMap_smul ℚ b a, smul_eq_C_mul]

end OMA.P_mo_120589

open OMA.P_mo_120589 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hfg
  obtain ⟨a, b, hab⟩ := coprime_map hf hg hfg
  obtain ⟨d1, hd1, a', ha'⟩ := clear a
  obtain ⟨d2, hd2, b', hb'⟩ := clear b
  have key : (C d2 * a') * f + (C d1 * b') * g = C (d1 * d2) := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha', hb', map_mul,
      C_mul]
    linear_combination (C (algebraMap ℤ ℚ d1) * C (algebraMap ℤ ℚ d2)) * hab
  have hne : d1 * d2 ≠ 0 := mul_ne_zero hd1 hd2
  apply (Set.finite_le_nat (Int.natAbs (d1 * d2))).subset
  rintro p ⟨hp, n, hpf, hpg⟩
  have hdvd : (p : ℤ) ∣ d1 * d2 := by
    have h := congrArg (Polynomial.eval n) key
    simp only [eval_add, eval_mul, eval_C] at h
    rw [← h]
    exact dvd_add (Dvd.dvd.mul_left hpf _) (Dvd.dvd.mul_left hpg _)
  have h2 := Int.natAbs_dvd_natAbs.2 hdvd
  rw [Int.natAbs_natCast] at h2
  exact Nat.le_of_dvd (Int.natAbs_pos.2 hne) h2
