import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H3:
-- hypothesis H3 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1
-- Credit: @meat-daemon-404

/-!
# Multiplicative assembly of divisor-weighted square-root bounds
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H3

lemma prod_factorization_rpow_sqrt {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, Real.sqrt p ^ (n.factorization p)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  calc ∏ p ∈ n.primeFactors, Real.sqrt p ^ (n.factorization p)
      = ∏ p ∈ n.primeFactors, Real.sqrt ((p ^ n.factorization p : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
    _ = Real.sqrt (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ)) := by
        rw [Real.sqrt_prod _ fun p _ ↦ Nat.cast_nonneg _]
    _ = Real.sqrt (n : ℝ) := by
        norm_cast
        rw [hprod]

lemma divisorsAntidiagonal_card_eq_divisors_card (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  refine Finset.card_bij (fun ab _ ↦ ab.1) (fun ab hab ↦ ?_) (fun a₁ h₁ a₂ h₂ h ↦ ?_)
    (fun d hd ↦ ?_)
  · exact Nat.mem_divisors.mpr ⟨dvd_of_mul_right_eq _ (Nat.mem_divisorsAntidiagonal.mp hab).1,
      (Nat.mem_divisorsAntidiagonal.mp hab).2⟩
  · obtain ⟨h1, hne⟩ := Nat.mem_divisorsAntidiagonal.mp h₁
    obtain ⟨h2, _⟩ := Nat.mem_divisorsAntidiagonal.mp h₂
    have ha1 : a₁.1 ≠ 0 := left_ne_zero_of_mul (h1.symm ▸ hne)
    ext
    · exact h
    · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha1) (by rw [h1, h, h2])
  · obtain ⟨⟨k, hk⟩, hne⟩ := Nat.mem_divisors.mp hd
    exact ⟨(d, k), Nat.mem_divisorsAntidiagonal.mpr ⟨hk.symm, hne⟩, rfl⟩

lemma card_divisorsAntidiagonal_eq_prod (n : ℕ) (hn : 0 < n) :
    n.divisorsAntidiagonal.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [divisorsAntidiagonal_card_eq_divisors_card, Nat.card_divisors hn.ne']

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H3 := by
  intro f hf hpp n hn
  have hf_prod : f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) :=
    hf.multiplicative_factorization f hn.ne'
  rw [hf_prod, Int.cast_prod, Finset.abs_prod]
  have hle : ∏ p ∈ n.primeFactors, |(f (p ^ n.factorization p) : ℝ)| ≤
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) * Real.sqrt p ^ (n.factorization p) := by
    refine Finset.prod_le_prod (fun p _ ↦ abs_nonneg _) fun p hp ↦ ?_
    exact hpp p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
  refine hle.trans_eq ?_
  rw [Finset.prod_mul_distrib,
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H3.prod_factorization_rpow_sqrt hn,
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H3.card_divisorsAntidiagonal_eq_prod n hn]
  push_cast
  rfl
