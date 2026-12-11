import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Swaps `∑_{d} (log d / d) ∑_{e ∣ d} 1 / φ(e)` into `∑_{e} (1 / (e φ(e))) ∑_{f ≤ D / e, Odd f} (log e + log f) / f`.
-/

namespace AuxTotientFubiniSwap

open Finset
open scoped BigOperators

end AuxTotientFubiniSwap

open Finset in
open scoped BigOperators in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D
  set S3 := (Finset.Icc 3 D).filter (fun d => Odd d ∧ Squarefree d)
  set E1 := (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e)
  have hsub : S3 ⊆ E1 := by
    intro d hd
    simp only [S3, E1, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨by omega, hd.1.2⟩, hd.2⟩
  have hle1 :
      (∑ d ∈ S3, (Real.log (d : ℝ) / (d : ℝ)) * (∑ e ∈ d.divisors, 1 / (Nat.totient e : ℝ))) ≤
      ∑ d ∈ E1, (Real.log (d : ℝ) / (d : ℝ)) * (∑ e ∈ d.divisors, 1 / (Nat.totient e : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => ?_
    simp only [E1, Finset.mem_filter, Finset.mem_Icc] at hd
    refine mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hd.1.1)) (by positivity)) ?_
    exact Finset.sum_nonneg fun e _ => by positivity
  refine hle1.trans ?_
  have hexp : ∀ d ∈ E1,
      (Real.log (d : ℝ) / (d : ℝ)) * (∑ e ∈ d.divisors, 1 / (Nat.totient e : ℝ)) =
      ∑ e ∈ E1, if e ∣ d then (Real.log (d : ℝ) / (d : ℝ)) * (1 / (Nat.totient e : ℝ)) else 0 := by
    intro d hd
    simp only [E1, Finset.mem_filter, Finset.mem_Icc] at hd
    have hdiv_eq : d.divisors = E1.filter (fun e => e ∣ d) := by
      ext e
      simp only [E1, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨hed, _⟩
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hed (by omega)
        have heD : e ≤ D := (Nat.le_of_dvd (by omega) hed).trans hd.1.2
        obtain ⟨c, hc⟩ := hed
        have hodd_e : Odd e := by
          rw [hc, Nat.odd_mul] at hd
          exact hd.2.1.1
        have hsq_e : Squarefree e := hd.2.2.squarefree_of_dvd ⟨c, hc⟩
        exact ⟨⟨⟨he1, heD⟩, hodd_e, hsq_e⟩, ⟨c, hc⟩⟩
      · rintro ⟨_, hed⟩
        exact ⟨hed, by omega⟩
    rw [hdiv_eq, Finset.sum_filter (s := E1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_le_sum fun e he => ?_
  simp only [E1, Finset.mem_filter, Finset.mem_Icc] at he
  rw [← Finset.sum_filter]
  have hinj : ∀ d1 ∈ E1.filter (fun d => e ∣ d), ∀ d2 ∈ E1.filter (fun d => e ∣ d),
      d1 / e = d2 / e → d1 = d2 := by
    intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_filter] at hd1 hd2
    rw [← Nat.mul_div_cancel' hd1.2, ← Nat.mul_div_cancel' hd2.2, heq]
  have himg_sub : (E1.filter (fun d => e ∣ d)).image (fun d => d / e) ⊆
      (Finset.Icc 1 (D / e)).filter Odd := by
    intro f hf
    simp only [E1, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hf ⊢
    rcases hf with ⟨d, ⟨⟨⟨hd1, hdD⟩, hodd_d, _⟩, hed⟩, rfl⟩
    have hmul : e * (d / e) = d := Nat.mul_div_cancel' hed
    have hf1 : 1 ≤ d / e := Nat.div_pos (Nat.le_of_dvd hd1 hed) (by omega)
    have hfD : d / e ≤ D / e := Nat.div_le_div_right hdD
    have hodd_f : Odd (d / e) := by
      rw [← hmul, Nat.odd_mul] at hodd_d
      exact hodd_d.2
    exact ⟨⟨hf1, hfD⟩, hodd_f⟩
  have hrw_term :
      (∑ d ∈ E1.filter (fun d => e ∣ d), (Real.log (d : ℝ) / (d : ℝ)) * (1 / (Nat.totient e : ℝ))) =
      ∑ f ∈ (E1.filter (fun d => e ∣ d)).image (fun d => d / e),
        (1 / ((e : ℝ) * (Nat.totient e : ℝ))) * ((Real.log (e : ℝ) + Real.log (f : ℝ)) / (f : ℝ)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [E1, Finset.mem_filter, Finset.mem_Icc] at hd
    set f := d / e
    have hmul : e * f = d := Nat.mul_div_cancel' hd.2
    have he_pos : (0 : ℝ) < e := by exact_mod_cast he.1.1
    have hf_pos : (0 : ℝ) < f := by
      have hf1 : 1 ≤ f := Nat.div_pos (Nat.le_of_dvd hd.1.1.1 hd.2) he.1.1
      exact_mod_cast hf1
    have hphie_pos : (0 : ℝ) < Nat.totient e := by
      exact_mod_cast Nat.totient_pos.mpr he.1.1
    have hd_cast : (d : ℝ) = (e : ℝ) * (f : ℝ) := by exact_mod_cast hmul.symm
    have hlog_ef : Real.log (d : ℝ) = Real.log (e : ℝ) + Real.log (f : ℝ) := by
      rw [hd_cast, Real.log_mul he_pos.ne' hf_pos.ne']
    rw [hlog_ef, hd_cast]
    field_simp [he_pos.ne', hf_pos.ne', hphie_pos.ne']
  rw [hrw_term, Finset.mul_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun f hf _ => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hf
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he.1.1
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast hf.1.1
  refine mul_nonneg (by positivity) (div_nonneg ?_ (by positivity))
  exact add_nonneg (Real.log_nonneg he1) (Real.log_nonneg hf1)
