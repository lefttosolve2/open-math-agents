import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1
import Mathlib

-- Reduction of R3_H1_R3_H4_R1_H1 to R1
-- Credit: @LiJiaHua1024

/-!
# Absolute convergence at s = 3 from multiplicativity and prime-power bounds

Reduces `LSeriesSummable (fun n => (E.LFunction n : ℂ)) 3` to:
1. `H1`: multiplicativity of `E.LFunction` on coprime integers with `E.LFunction 1 = 1`.
2. `H2`: linear growth bounds on prime powers, with at most finitely many exceptional primes
   exceeding constant 1.

Strong induction over prime-power factorizations yields `‖a_n‖ ≤ C^P * n`, which gives absolute
convergence at `s = 3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1_R1

private lemma mult_bound {f : ℕ → ℤ} {C : ℝ} {P : ℕ}
    (h1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    (hC : 1 ≤ C)
    (hsmall : ∀ p k : ℕ, p.«Prime» → 1 ≤ k →
      ‖(f (p ^ k) : ℂ)‖ ≤ C * ((p ^ k : ℕ) : ℝ))
    (hlarge : ∀ p k : ℕ, p.«Prime» → P ≤ p → 1 ≤ k →
      ‖(f (p ^ k) : ℂ)‖ ≤ ((p ^ k : ℕ) : ℝ)) :
    ∀ n : ℕ, n ≠ 0 →
      ‖(f n : ℂ)‖ ≤ C ^ ((n.primeFactors.filter (· < P)).card) * (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [h1]
    · let p := n.minFac
      let k := n.factorization p
      let m := ordCompl[p] n
      have hp : p.«Prime» := Nat.minFac_prime hn1
      have hk : 1 ≤ k := hp.factorization_pos_of_dvd hn (Nat.minFac_dvd n)
      have hm_pos : 0 < m := Nat.ordCompl_pos p hn
      have hm0 : m ≠ 0 := hm_pos.«ne'»
      have hfac : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn).pow_left k
      have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.«one_lt» (by omega)
      have hmlt : m < n := by
        rw [← hfac]
        exact lt_mul_of_one_lt_left hm_pos hpk_gt
      have hfn : ‖(f n : ℂ)‖ = ‖(f (p ^ k) : ℂ)‖ * ‖(f m : ℂ)‖ := by
        rw [← hfac, hmul _ _ hcop, Int.cast_mul, norm_mul]
      have him : ‖(f m : ℂ)‖ ≤ C ^ ((m.primeFactors.filter (· < P)).card) * (m : ℝ) :=
        ih m hmlt hm0
      have hsub : m.primeFactors.filter (· < P) ⊆ n.primeFactors.filter (· < P) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        refine ⟨?_, hq.2⟩
        have hqm := Nat.mem_primeFactors.«mp» hq.1
        exact Nat.mem_primeFactors.mpr ⟨hqm.1, hqm.2.1.trans (Nat.ordCompl_dvd n p), hn⟩
      have hcast : ((p ^ k : ℕ) : ℝ) * (m : ℝ) = (n : ℝ) := by
        exact_mod_cast hfac
      by_cases hpP : p < P
      · have hp_in : p ∈ n.primeFactors.filter (· < P) := by
          rw [Finset.mem_filter]
          exact ⟨Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn⟩, hpP⟩
        have hp_notin : p ∉ m.primeFactors.filter (· < P) := by
          intro hmem
          rw [Finset.mem_filter] at hmem
          exact Nat.not_dvd_ordCompl hp hn (Nat.mem_primeFactors.«mp» hmem.1).2.1
        have hcard_lt : (m.primeFactors.filter (· < P)).card <
            (n.primeFactors.filter (· < P)).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨p, hp_in, hp_notin⟩)
        have hpow_le : C ^ ((m.primeFactors.filter (· < P)).card + 1) ≤
            C ^ ((n.primeFactors.filter (· < P)).card) :=
          pow_le_pow_right₀ hC hcard_lt
        calc ‖(f n : ℂ)‖
            = ‖(f (p ^ k) : ℂ)‖ * ‖(f m : ℂ)‖ := hfn
          _ ≤ (C * ((p ^ k : ℕ) : ℝ)) *
                (C ^ ((m.primeFactors.filter (· < P)).card) * (m : ℝ)) :=
              mul_le_mul (hsmall p k hp hk) him (norm_nonneg _) (by positivity)
          _ = C ^ ((m.primeFactors.filter (· < P)).card + 1) *
                (((p ^ k : ℕ) : ℝ) * (m : ℝ)) := by
              rw [pow_succ']
              ring
          _ ≤ C ^ ((n.primeFactors.filter (· < P)).card) * (n : ℝ) := by
              rw [hcast]
              exact mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg n)
      · have hPp : P ≤ p := Nat.le_of_not_lt hpP
        have hpow_le : C ^ ((m.primeFactors.filter (· < P)).card) ≤
            C ^ ((n.primeFactors.filter (· < P)).card) :=
          pow_le_pow_right₀ hC (Finset.card_le_card hsub)
        calc ‖(f n : ℂ)‖
            = ‖(f (p ^ k) : ℂ)‖ * ‖(f m : ℂ)‖ := hfn
          _ ≤ ((p ^ k : ℕ) : ℝ) *
                (C ^ ((m.primeFactors.filter (· < P)).card) * (m : ℝ)) :=
              mul_le_mul (hlarge p k hp hPp hk) him (norm_nonneg _) (Nat.cast_nonneg _)
          _ = C ^ ((m.primeFactors.filter (· < P)).card) *
                (((p ^ k : ℕ) : ℝ) * (m : ℝ)) := by ring
          _ ≤ C ^ ((n.primeFactors.filter (· < P)).card) * (n : ℝ) := by
              rw [hcast]
              exact mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg n)

/-- Multiplicativity of the Dirichlet coefficients on coprime integers. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ NumberField.IsTotallyReal K → ¬ NumberField.IsCMField K →
    E.LFunction 1 = 1 ∧
      ∀ m n : ℕ, Nat.Coprime m n → E.LFunction (m * n) = E.LFunction m * E.LFunction n

/-- Prime-power linear growth bound with finitely many exceptional primes. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ NumberField.IsTotallyReal K → ¬ NumberField.IsCMField K →
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧
      (∀ p k : ℕ, p.«Prime» → 1 ≤ k →
        ‖(E.LFunction (p ^ k) : ℂ)‖ ≤ C * ((p ^ k : ℕ) : ℝ)) ∧
      (∀ p k : ℕ, p.«Prime» → P ≤ p → 1 ≤ k →
        ‖(E.LFunction (p ^ k) : ℂ)‖ ≤ ((p ^ k : ℕ) : ℝ))

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1.H1 := by
  intro hmult hpp K _ _ _ E _ hreal hcm
  obtain ⟨h1, hmul⟩ := hmult K E hreal hcm
  obtain ⟨C, P, hC, hsmall, hlarge⟩ := hpp K E hreal hcm
  apply LSeriesSummable_of_le_const_mul_rpow (x := (2 : ℝ)) (by norm_num)
  refine ⟨C ^ P, fun n hn => ?_⟩
  have hsubP : n.primeFactors.filter (· < P) ⊆ Finset.range P := by
    intro q hq
    rw [Finset.mem_range]
    exact (Finset.mem_filter.«mp» hq).2
  have hcardP : (n.primeFactors.filter (· < P)).card ≤ P := by
    simpa only [Finset.card_range] using Finset.card_le_card hsubP
  have hpowP : C ^ ((n.primeFactors.filter (· < P)).card) ≤ C ^ P :=
    pow_le_pow_right₀ hC hcardP
  have hmb := mult_bound h1 hmul hC hsmall hlarge n hn
  have hstep : ‖(E.LFunction n : ℂ)‖ ≤ C ^ P * (n : ℝ) :=
    hmb.trans (mul_le_mul_of_nonneg_right hpowP (Nat.cast_nonneg n))
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hstep

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H1_R1
