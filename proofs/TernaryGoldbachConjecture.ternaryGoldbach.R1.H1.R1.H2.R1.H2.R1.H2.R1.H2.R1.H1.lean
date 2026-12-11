import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves exact residue-class periodicity `e(a r₀ / q) = e((a % q) r₀ / q)` on `AddCircle (1 : ℝ)` and
partitions exponential sums over `Ioc 0 n` into arithmetic progressions modulo `q`.
-/

namespace AuxMajorArcResidueSplit

open Finset
open scoped BigOperators

lemma fourier_mod_rat_eq {q : ℕ} (hq : 1 ≤ q) (r0 a : ℕ) :
    fourier (T := (1 : ℝ)) (a : ℤ) (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      fourier (T := (1 : ℝ)) ((a % q : ℕ) : ℤ) (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := by
  set quo : ℕ := a / q
  set rem : ℕ := a % q
  have hdiv : q * quo + rem = a := Nat.div_add_mod a q
  have hzsmul : (a : ℤ) • (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      (rem : ℤ) • (((r0 : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨-((quo * r0 : ℕ) : ℤ), ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    have hdiv_R : (q : ℝ) * (quo : ℝ) + (rem : ℝ) = (a : ℝ) := by exact_mod_cast hdiv
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    push_cast
    field_simp [hq_ne]
    rw [← hdiv_R]
    ring
  simp only [fourier_apply, hzsmul]

end AuxMajorArcResidueSplit

open Finset AuxMajorArcResidueSplit in
open scoped BigOperators in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r0 n w β hq
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range q) (g := fun a => a % q)
    (fun a _ => Finset.mem_range.mpr (Nat.mod_lt a (by omega)))]
  refine Finset.sum_congr rfl fun res _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_filter] at ha
  rw [fourier_mod_rat_eq hq r0 a, ha.2]
  ring
