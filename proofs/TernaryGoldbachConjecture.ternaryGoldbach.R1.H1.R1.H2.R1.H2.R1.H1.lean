import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `TernaryGoldbachConjecture...H2.R1.H1` (`0 sorryAx`, Farey Major-Arc Geometry)

Proves measurability, pairwise disjointness on `AddCircle (1 : ℝ)`, and exact integral additivity
of Farey major arcs around reduced rationals `a / q` (`1 ≤ q ≤ Q, 0 ≤ a < q, gcd(a, q) = 1`)
whenever `2 * Q² * δ < 1`.
-/

namespace AuxFareyMajorArcGeometry

open Finset MeasureTheory Set
open scoped BigOperators

def fareySet (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Q ×ˢ Finset.range Q).filter (fun qa : ℕ × ℕ => qa.2 < qa.1 ∧ Nat.Coprime qa.2 qa.1)

def fareyArc (qa : ℕ × ℕ) (δ : ℝ) : Set (AddCircle (1 : ℝ)) :=
  ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc ((qa.2 : ℝ) / qa.1 - δ) ((qa.2 : ℝ) / qa.1 + δ)

lemma continuous_coe_addCircle : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  continuous_quotient_mk'

lemma measurableSet_fareyArc (qa : ℕ × ℕ) (δ : ℝ) : MeasurableSet (fareyArc qa δ) :=
  (isCompact_Icc.image continuous_coe_addCircle).isClosed.measurableSet

lemma coe_eq_imp_int_sub {x y : ℝ} (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    ∃ k : ℤ, x - y = k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  simp only [zsmul_one] at hk
  push_cast
  linarith

lemma farey_int_numer_ne_zero {q1 a1 q2 a2 : ℕ} (k : ℤ)
    (hq1 : 1 ≤ q1) (ha1 : a1 < q1) (hcop1 : Nat.Coprime a1 q1)
    (hq2 : 1 ≤ q2) (ha2 : a2 < q2) (hcop2 : Nat.Coprime a2 q2)
    (hne : (q1, a1) ≠ (q2, a2)) :
    (a1 : ℤ) * q2 - (a2 : ℤ) * q1 - k * q1 * q2 ≠ 0 := by
  intro heq
  have hrel : (a1 : ℤ) * q2 = (a2 : ℤ) * q1 + k * q1 * q2 := by linarith
  have hdvd1_Z : (q1 : ℤ) ∣ (a1 : ℤ) * q2 := ⟨(a2 : ℤ) + k * q2, by linarith⟩
  have hdvd1_N : q1 ∣ a1 * q2 := by exact_mod_cast hdvd1_Z
  have hq1_dvd_q2 : q1 ∣ q2 := hcop1.symm.dvd_of_dvd_mul_left hdvd1_N
  have hdvd2_Z : (q2 : ℤ) ∣ (a2 : ℤ) * q1 := ⟨(a1 : ℤ) - k * q1, by linarith⟩
  have hdvd2_N : q2 ∣ a2 * q1 := by exact_mod_cast hdvd2_Z
  have hq2_dvd_q1 : q2 ∣ q1 := hcop2.symm.dvd_of_dvd_mul_left hdvd2_N
  have hq_eq : q1 = q2 := Nat.dvd_antisymm hq1_dvd_q2 hq2_dvd_q1
  subst hq_eq
  have hq_pos : (0 : ℤ) < q1 := by exact_mod_cast hq1
  have hsub_mul : ((a1 : ℤ) - a2 - k * q1) * q1 = 0 := by linarith
  have hsub_zero : (a1 : ℤ) - a2 = k * q1 := by
    rcases mul_eq_zero.mp hsub_mul with h0 | hq0
    · linarith
    · linarith
  by_cases hk0 : k = 0
  · subst hk0
    have ha_eq : a1 = a2 := by omega
    exact hne (Prod.ext rfl ha_eq)
  · rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
    · have hk_le : k * (q1 : ℤ) ≤ -1 * (q1 : ℤ) := mul_le_mul_of_nonneg_right (by omega) hq_pos.le
      omega
    · have hk_ge : 1 * (q1 : ℤ) ≤ k * (q1 : ℤ) := mul_le_mul_of_nonneg_right (by omega) hq_pos.le
      omega

lemma disjoint_fareyArc {Q : ℕ} {δ : ℝ} (hδQ : 2 * (Q : ℝ) ^ 2 * δ < 1)
    {p1 p2 : ℕ × ℕ} (hp1 : p1 ∈ fareySet Q) (hp2 : p2 ∈ fareySet Q) (hne : p1 ≠ p2) :
    Disjoint (fareyArc p1 δ) (fareyArc p2 δ) := by
  rw [Set.disjoint_left]
  rintro z ⟨x1, hx1, rfl⟩ ⟨x2, hx2, heq⟩
  obtain ⟨k, hk⟩ := coe_eq_imp_int_sub heq.symm
  rcases p1 with ⟨q1, a1⟩
  rcases p2 with ⟨q2, a2⟩
  simp only [fareySet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp1 hp2
  rcases hp1 with ⟨⟨⟨hq1_lo, hq1_hi⟩, _⟩, ha1_lt, hcop1⟩
  rcases hp2 with ⟨⟨⟨hq2_lo, hq2_hi⟩, _⟩, ha2_lt, hcop2⟩
  simp only [Set.mem_Icc] at hx1 hx2
  have hq1_pos : (0 : ℝ) < q1 := by exact_mod_cast hq1_lo
  have hq2_pos : (0 : ℝ) < q2 := by exact_mod_cast hq2_lo
  have hq12_pos : (0 : ℝ) < (q1 : ℝ) * q2 := mul_pos hq1_pos hq2_pos
  have hdiff_le : |(a1 : ℝ) / q1 - (a2 : ℝ) / q2 - k| ≤ 2 * δ := by
    rw [abs_le]
    constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2, hk]
  have hnum_lt1 : |(((a1 : ℤ) * q2 - (a2 : ℤ) * q1 - k * q1 * q2 : ℤ) : ℝ)| < (1 : ℝ) := by
    have hident : ((a1 : ℝ) / q1 - (a2 : ℝ) / q2 - k) * ((q1 : ℝ) * q2) =
        (((a1 : ℤ) * q2 - (a2 : ℤ) * q1 - k * q1 * q2 : ℤ) : ℝ) := by
      push_cast
      field_simp [hq1_pos.ne', hq2_pos.ne']
    have habs_eq : |(((a1 : ℤ) * q2 - (a2 : ℤ) * q1 - k * q1 * q2 : ℤ) : ℝ)| =
        |(a1 : ℝ) / q1 - (a2 : ℝ) / q2 - k| * ((q1 : ℝ) * q2) := by
      rw [← hident, abs_mul, abs_of_pos hq12_pos]
    have hq12_le_Q2 : (q1 : ℝ) * q2 ≤ (Q : ℝ) ^ 2 := by
      have h1 : (q1 : ℝ) ≤ Q := by exact_mod_cast hq1_hi
      have h2 : (q2 : ℝ) ≤ Q := by exact_mod_cast hq2_hi
      rw [sq]
      exact mul_le_mul h1 h2 hq2_pos.le (by positivity)
    have hprod_lt1 : |(a1 : ℝ) / q1 - (a2 : ℝ) / q2 - k| * ((q1 : ℝ) * q2) < 1 := by
      have hδ_nn : 0 ≤ 2 * δ := by linarith [abs_nonneg ((a1 : ℝ) / q1 - (a2 : ℝ) / q2 - k)]
      calc |(a1 : ℝ) / q1 - (a2 : ℝ) / q2 - k| * ((q1 : ℝ) * q2)
          ≤ (2 * δ) * ((q1 : ℝ) * q2) := mul_le_mul_of_nonneg_right hdiff_le hq12_pos.le
        _ ≤ (2 * δ) * ((Q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hq12_le_Q2 hδ_nn
        _ = 2 * (Q : ℝ) ^ 2 * δ := by ring
        _ < 1 := hδQ
    rwa [habs_eq]
  have hnz := farey_int_numer_ne_zero k hq1_lo ha1_lt hcop1 hq2_lo ha2_lt hcop2 hne
  have hge1 : (1 : ℤ) ≤ |(a1 : ℤ) * q2 - (a2 : ℤ) * q1 - k * q1 * q2| := Int.one_le_abs hnz
  have hge1_R : (1 : ℝ) ≤ |(((a1 : ℤ) * q2 - (a2 : ℤ) * q1 - k * q1 * q2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hge1
  linarith

end AuxFareyMajorArcGeometry

open Finset MeasureTheory Set AuxFareyMajorArcGeometry in
open scoped BigOperators in
theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro Q δ _hQ _hδ0 hδQ
  refine ⟨?_, ?_⟩
  · exact MeasurableSet.biUnion (fareySet Q).countable_toSet (fun qa _ => measurableSet_fareyArc qa δ)
  · intro G hG_cont
    have hint : Integrable G AddCircle.haarAddCircle :=
      hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact MeasureTheory.integral_biUnion_finset (fareySet Q)
      (fun qa _ => measurableSet_fareyArc qa δ)
      (fun p1 hp1 p2 hp2 hne => disjoint_fareyArc hδQ hp1 hp2 hne)
      (fun qa _ => hint.integrableOn)
