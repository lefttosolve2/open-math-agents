import OMAStatements.S_mo_120589
import Mathlib

open Polynomial

namespace OMA.X_mo_120589

private theorem finite_divisors (z : ℤ) (hz : z ≠ 0) :
    {p : ℕ | (p:ℤ) ∣ z}.Finite := by
  apply (Set.finite_Iic z.natAbs).subset
  intro p hp
  change p ≤ z.natAbs
  have hd := Int.natAbs_dvd_natAbs.mpr hp
  rw [Int.natAbs_natCast] at hd
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd

private theorem constant_certificate {q : ℤ[X]} (hq : q ≠ 0) (h : q.natDegree = 0) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ x : ℤ, q.eval x = z := by
  let z := q.coeff 0
  have he : q = C z := eq_C_of_natDegree_eq_zero h
  refine ⟨z,?_,fun x => ?_⟩
  · intro hz
    apply hq
    rw [he,hz,map_zero]
  · rw [he,eval_C]

end OMA.X_mo_120589

open OMA.X_mo_120589

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hfg
  by_cases hf₀ : f.natDegree = 0
  · obtain ⟨z,hz,he⟩ := constant_certificate hf.ne_zero hf₀
    refine (finite_divisors z hz).subset ?_
    rintro p ⟨_,x,hp,_⟩
    simpa only [Set.mem_setOf_eq,he] using hp
  by_cases hg₀ : g.natDegree = 0
  · obtain ⟨z,hz,he⟩ := constant_certificate hg.ne_zero hg₀
    refine (finite_divisors z hz).subset ?_
    rintro p ⟨_,x,_,hp⟩
    simpa only [Set.mem_setOf_eq,he] using hp
  let φ := algebraMap ℤ ℚ
  let F := f.map φ
  let G := g.map φ
  have hfP := hf.isPrimitive hf₀
  have hfQ : Irreducible F := hfP.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hnD : ¬F ∣ G := by
    rintro ⟨q,hq⟩
    have hqL : F*q ∈ Polynomial.lifts φ := ⟨g,hq⟩
    obtain ⟨q₀,hq₀⟩ := (hfP.map_mul_mem_lifts_iff (K := ℚ)).mp hqL
    have hdiv : f ∣ g := by
      refine ⟨q₀,map_injective φ (IsFractionRing.injective ℤ ℚ) ?_⟩
      change q₀.map φ = q at hq₀
      rw [Polynomial.map_mul,hq₀]
      exact hq
    exact hfg (hf.associated_of_dvd hg hdiv)
  obtain ⟨A,B,hAB⟩ := (hfQ.isCoprime_or_dvd G).resolve_right hnD
  let A₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) A
  let B₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) B
  obtain ⟨a,ha,hA⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) A
  obtain ⟨b,hb,hB⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) B
  have hAc : A₀.map φ = C (φ a) * A := by
    change _ = _
    rw [hA,← algebraMap_smul ℚ,← C_mul']
  have hBc : B₀.map φ = C (φ b) * B := by
    change _ = _
    rw [hB,← algebraMap_smul ℚ,← C_mul']
  have he : (C b * A₀) * f + (C a * B₀) * g = C (a*b) := by
    apply map_injective φ (IsFractionRing.injective ℤ ℚ)
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hAc,hBc,map_mul]
    change C (φ b) * (C (φ a) * A) * F + C (φ a) * (C (φ b) * B) * G =
      C (φ a) * C (φ b)
    linear_combination (C (φ a) * C (φ b)) * hAB
  have hn : a*b ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb)
  refine (finite_divisors (a*b) hn).subset ?_
  rintro p ⟨_,x,hfx,hgx⟩
  have hx := congrArg (Polynomial.eval x) he
  simp only [eval_add,eval_mul,eval_C] at hx
  change (p:ℤ) ∣ a*b
  rw [← hx]
  exact dvd_add (dvd_mul_of_dvd_right hfx _) (dvd_mul_of_dvd_right hgx _)
