import OMAStatements.S_mo_159999
import Mathlib

open MvPolynomial Filter
open scoped Topology
open OMA.S_mo_159999

namespace Mo159999Proof

private noncomputable def tPoly : MvPolynomial (Fin 2) ℂ :=
  X 0 - (X 1) ^ 2

private noncomputable def counterF : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  fun i => if i = 0 then tPoly + tPoly ^ 2 else tPoly

private lemma counterF_zero : counterF 0 = tPoly + tPoly ^ 2 := by
  simp [counterF]

private lemma counterF_one : counterF 1 = tPoly := by
  simp [counterF]

private lemma eval_tPoly (v : Fin 2 → ℂ) : eval v tPoly = v 0 - (v 1) ^ 2 := by
  simp [tPoly]

private lemma nonreducible_counterF : Nonreducible counterF := by
  intro i
  fin_cases i
  · refine ⟨fun _ => 0, fun j => if j = 1 then 2 else 0, by simp, ?_⟩
    simp [counterF_zero, tPoly]
    norm_num
  · refine ⟨fun _ => 0, fun j => if j = 0 then 1 else 0, by simp, ?_⟩
    simp [counterF_one, tPoly]

private lemma eval₂_counterF_tPoly : eval₂Hom C counterF tPoly = tPoly := by
  simp [tPoly, counterF_zero, counterF_one]

private lemma eval₂_counterF_self (i : Fin 2) :
    eval₂Hom C counterF (counterF i) = counterF i := by
  fin_cases i
  · change eval₂Hom C counterF (counterF 0) = counterF 0
    rw [counterF_zero, map_add, map_pow, eval₂_counterF_tPoly]
  · change eval₂Hom C counterF (counterF 1) = counterF 1
    rw [counterF_one, eval₂_counterF_tPoly]

private lemma coordinates_counterF_succ (k : ℕ) :
    coordinates counterF (k + 1) = counterF := by
  induction k with
  | zero =>
    funext i
    simp [coordinates]
  | succ k ih =>
    funext i
    change eval₂Hom C (coordinates counterF (k + 1)) (counterF i) = counterF i
    rw [ih]
    exact eval₂_counterF_self i

private lemma totalDegree_tPoly : totalDegree tPoly = 2 := by
  apply le_antisymm
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · refine (totalDegree_pow _ _).trans ?_
      rw [totalDegree_X]
  · have hcoeff : coeff (Finsupp.single 1 2) tPoly = -1 := by
      have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 1) 1 := by
        rw [X]
      have hX1 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2) = monomial (Finsupp.single 1 2) 1 := by
        rw [X_pow_eq_monomial]
      rw [tPoly, hX0, hX1, coeff_sub, coeff_monomial, coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 2 := by
        intro h
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp at this
      simp [hne]
    have hmem : Finsupp.single (1 : Fin 2) 2 ∈ tPoly.support := by
      rw [mem_support_iff, hcoeff]
      norm_num
    have hle := le_totalDegree hmem
    simpa using hle

private lemma totalDegree_counterF_zero : totalDegree (counterF 0) = 4 := by
  rw [counterF_zero]
  apply le_antisymm
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_tPoly]; omega
    · refine (totalDegree_pow _ _).trans ?_
      rw [totalDegree_tPoly]
  · have hexpand : tPoly + tPoly ^ 2 =
        monomial (Finsupp.single 0 1) (1 : ℂ) +
        monomial (Finsupp.single 1 2) (-1 : ℂ) +
        monomial (Finsupp.single 0 2) (1 : ℂ) +
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) (-2 : ℂ) +
        monomial (Finsupp.single 1 4) (1 : ℂ) := by
      have hm01 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 1) 1 := by rw [X]
      have hm12 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2) = monomial (Finsupp.single 1 2) 1 := by
        rw [X_pow_eq_monomial]
      have hm02 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2) = monomial (Finsupp.single 0 2) 1 := by
        rw [X_pow_eq_monomial]
      have hm14 : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 4) = monomial (Finsupp.single 1 4) 1 := by
        rw [X_pow_eq_monomial]
      have hm12neg : -((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2) = monomial (Finsupp.single 1 2) (-1) := by
        rw [hm12, ← map_neg]
      have hmix : -2 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) * (X (1 : Fin 2)) ^ 2 =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 2) (-2) := by
        rw [hm01, hm12]
        have hC : (-2 : MvPolynomial (Fin 2) ℂ) = monomial 0 (-2) := by
          rw [monomial_zero', map_neg, map_ofNat]
        rw [hC, monomial_mul, monomial_mul]
        simp
      have halg : tPoly + tPoly ^ 2 =
          X 0 + -(X 1) ^ 2 + (X 0) ^ 2 + (-2 * X 0 * (X 1) ^ 2) + (X 1) ^ 4 := by
        unfold tPoly; ring
      rw [halg, hmix, hm02, hm14, hm12neg, hm01]
    have hcoeff : coeff (Finsupp.single 1 4) (tPoly + tPoly ^ 2) = 1 := by
      rw [hexpand, coeff_add, coeff_add, coeff_add, coeff_add,
          coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial, coeff_monomial]
      have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 4 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have hne2 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 4 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have hne3 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 4 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      have hne4 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 4 := by
        intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
      simp [hne1, hne2, hne3, hne4]
    have hmem : Finsupp.single (1 : Fin 2) 4 ∈ (tPoly + tPoly ^ 2).support := by
      rw [mem_support_iff, hcoeff]
      norm_num
    have hle := le_totalDegree hmem
    simpa using hle

end Mo159999Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159999.main) := by
  intro hmain
  have htend := hmain Mo159999Proof.counterF Mo159999Proof.nonreducible_counterF
  have hshift : Tendsto
      (fun k => Real.log (totalDegree (coordinates Mo159999Proof.counterF (k + 1) 0) : ℝ) /
        Real.log (totalDegree (coordinates Mo159999Proof.counterF (k + 1) 1) : ℝ))
      atTop (𝓝 1) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hconst : (fun k => Real.log (totalDegree (coordinates Mo159999Proof.counterF (k + 1) 0) : ℝ) /
        Real.log (totalDegree (coordinates Mo159999Proof.counterF (k + 1) 1) : ℝ)) =
      fun _ => (2 : ℝ) := by
    funext k
    rw [Mo159999Proof.coordinates_counterF_succ k, Mo159999Proof.totalDegree_counterF_zero,
        Mo159999Proof.counterF_one, Mo159999Proof.totalDegree_tPoly]
    have h4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log ((2 : ℕ) : ℝ) := by
      have hpow : ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    have hlog2 : Real.log ((2 : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
      exact this.ne'
    rw [h4, mul_div_cancel_right₀ _ hlog2]
  rw [hconst] at hshift
  have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hshift
  norm_num at h21
