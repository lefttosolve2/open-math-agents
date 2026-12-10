import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Complete Proof of `RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`: 2D Prime-Power Sheet to 1D Mangoldt Beam

Establishes the exact bijection `(p, k) ↦ p ^ (k + 1)` between the 2D sigma-sheet
`(Nat.primesLE ⌊x⌋₊).sigma (fun p => Finset.range (Nat.log p ⌊x⌋₊))` and the prime-power
support of the 1D von Mangoldt beam `Finset.Icc 1 ⌊x⌋₊`.
-/

namespace V45LagariasSheetHelpers

open Finset Real ArithmeticFunction

noncomputable def beamLoad (n : ℕ) : ℝ :=
  vonMangoldt n / ((n : ℝ) * Real.log n)

lemma beamLoad_eq_zero_of_not_isPrimePow {n : ℕ} (hn : ¬ IsPrimePow n) :
    beamLoad n = 0 := by
  simp [beamLoad, vonMangoldt_eq_zero_iff.mpr hn]

lemma beamLoad_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    beamLoad (p ^ (k + 1)) = ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1) := by
  unfold beamLoad
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp_gt1).ne'
  have hL : vonMangoldt (p ^ (k + 1)) = Real.log p := by
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime hp]
  rw [hL, Nat.cast_pow, Real.log_pow, one_div, inv_pow]
  push_cast
  field_simp [hlogp, hp_pos.ne']

lemma prime_pow_coords_inj {p₁ p₂ k₁ k₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h : p₁ ^ (k₁ + 1) = p₂ ^ (k₂ + 1)) : p₁ = p₂ ∧ k₁ = k₂ := by
  have hdvd : p₁ ∣ p₂ ^ (k₂ + 1) := h ▸ dvd_pow_self p₁ (Nat.succ_ne_zero k₁)
  have hdvd' : p₁ ∣ p₂ := hp₁.dvd_of_dvd_pow hdvd
  have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd'
  subst hp_eq
  have hk : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective hp₁.two_le h
  exact ⟨rfl, by omega⟩

end V45LagariasSheetHelpers

open Finset Real ArithmeticFunction V45LagariasSheetHelpers in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x
  classical
  set N := ⌊x⌋₊
  change (∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.range (Nat.log p N),
      ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)) =
    ∑ n ∈ Finset.Icc 1 N, beamLoad n
  have hsig :
      ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.range (Nat.log p N),
        ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1) =
      ∑ a ∈ (Nat.primesLE N).sigma (fun p => Finset.range (Nat.log p N)),
        ((1 : ℝ) / a.1) ^ (a.2 + 1) / ((a.2 : ℝ) + 1) :=
    (Finset.sum_sigma _ _ (fun a : (_ : ℕ) × ℕ => ((1 : ℝ) / a.1) ^ (a.2 + 1) / ((a.2 : ℝ) + 1))).symm
  have hfilt : ∑ n ∈ Finset.Icc 1 N, beamLoad n = ∑ n ∈ (Finset.Icc 1 N).filter IsPrimePow, beamLoad n :=
    (Finset.sum_filter_of_ne fun n _ hn => by
      by_contra hnot
      exact hn (beamLoad_eq_zero_of_not_isPrimePow hnot)).symm
  rw [hsig, hfilt]
  refine Finset.sum_bij (fun a _ => a.1 ^ (a.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨p, k⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_range] at ha
    have hp : p.Prime := Nat.prime_of_mem_primesLE ha.1
    have hpN : p ≤ N := Nat.le_of_mem_primesLE ha.1
    have hN0 : N ≠ 0 := by have := hp.pos; omega
    have hpow : p ^ (k + 1) ≤ N :=
      (Nat.le_log_iff_pow_le hp.one_lt hN0).mp (Nat.succ_le_of_lt ha.2)
    have hpos_pow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hp.pos
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpos_pow, hpow⟩, hp.isPrimePow.pow (Nat.succ_ne_zero k)⟩
  · rintro ⟨p₁, k₁⟩ ha₁ ⟨p₂, k₂⟩ ha₂ h
    simp only [Finset.mem_sigma] at ha₁ ha₂
    obtain ⟨hp, hk⟩ := prime_pow_coords_inj (Nat.prime_of_mem_primesLE ha₁.1)
      (Nat.prime_of_mem_primesLE ha₂.1) h
    subst hp; subst hk; rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨p, m, hp_nat, hm_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hn.2
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hpow_le : p ^ (k + 1) ≤ N := by simpa [hk_eq] using hn.1.2
    have hN0 : N ≠ 0 := by
      have : 0 < p ^ (k + 1) := pow_pos hp_nat.pos _
      omega
    have hp_le : p ≤ N := (Nat.le_self_pow (Nat.succ_ne_zero k) p).trans hpow_le
    have hk_lt : k < Nat.log p N :=
      Nat.lt_of_succ_le ((Nat.le_log_iff_pow_le hp_nat.one_lt hN0).mpr hpow_le)
    refine ⟨⟨p, k⟩, ?_, by simp [hk_eq]⟩
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp_nat⟩, hk_lt⟩
  · rintro ⟨p, k⟩ ha
    simp only [Finset.mem_sigma] at ha
    exact (beamLoad_prime_pow (Nat.prime_of_mem_primesLE ha.1) k).symm
