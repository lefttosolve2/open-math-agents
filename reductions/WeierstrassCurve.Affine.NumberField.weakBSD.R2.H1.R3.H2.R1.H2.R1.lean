import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1
import Mathlib

/-!
Split the abscissa of absolute convergence bound `abscissaOfAbsConv (E.LFunction) ≤ 3/2`
over a number field `K` of degree `d = [K : ℚ]` into two arithmetic hypotheses:
- H1: Multiplicativity of `E.LFunction`.
- H2: Prime-power Hasse-Deligne bound `|E.LFunction (p^k)| ≤ (k + 1)^(2d) * √p^k`.
From H1 and H2 we assemble the global bound `‖E.LFunction n‖ ≤ d(n)^(2d) * √n` via
prime factorization, prove the classical divisor bound `d(n) ≤ C_ε * n^ε` for every
`ε > 0`, and deduce `LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ 3/2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1

private lemma prod_factorization_rpow_sqrt {n : ℕ} (hn : 0 < n) :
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

private lemma prime_power_divisor_bound {p k : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    (k : ℝ) + 1 ≤ (1 / (ε * Real.log 2) + 1) * ((p ^ k : ℕ) : ℝ) ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < ε * Real.log 2 := mul_pos hε hlog2
  have hexp : 1 + (k : ℝ) * (ε * Real.log 2) ≤ Real.exp ((k : ℝ) * (ε * Real.log 2)) :=
    by linarith [Real.add_one_le_exp ((k : ℝ) * (ε * Real.log 2))]
  have h2pow : Real.exp ((k : ℝ) * (ε * Real.log 2)) = ((2 : ℝ) ^ (k : ℝ)) ^ ε := by
    rw [← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hrpow : ((2 : ℝ) ^ (k : ℝ)) ^ ε ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
    rw [Nat.cast_pow]
    refine Real.rpow_le_rpow (by positivity) ?_ (le_of_lt hε)
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hp2 k
  have hbase : 1 + (k : ℝ) * (ε * Real.log 2) ≤ ((p ^ k : ℕ) : ℝ) ^ ε :=
    hexp.trans (h2pow ▸ hrpow)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmul : (k : ℝ) + 1 ≤ (1 / (ε * Real.log 2) + 1) * (1 + (k : ℝ) * (ε * Real.log 2)) := by
    have hdiv : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = (k : ℝ) := by
      field_simp [ht.ne']
    nlinarith [div_nonneg zero_le_one (le_of_lt ht)]
  exact hmul.trans (mul_le_mul_of_nonneg_left hbase (by positivity))

private lemma prime_power_divisor_large {p k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hp : 2 ^ (1 / ε) ≤ (p : ℝ)) :
    (k : ℝ) + 1 ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  have h2p : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    have h1 := Real.rpow_le_rpow (by positivity) hp (le_of_lt hε)
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    exact h1
  have hk2_nat : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hk2 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hk2_nat
  refine hk2.trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (le_of_lt hp_pos),
    mul_comm (k : ℝ) ε, Real.rpow_mul (le_of_lt hp_pos), Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) h2p k

private lemma card_divisors_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  let C₁ : ℝ := 1 / (ε * Real.log 2) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₁ : 1 ≤ C₁ := by
    have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
    linarith
  refine ⟨C₁ ^ P₀, by positivity, fun n hn ↦ ?_⟩
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  let small := n.primeFactors.filter (fun p ↦ p < P₀)
  let large := n.primeFactors.filter (fun p ↦ ¬ p < P₀)
  have hpart : (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) =
      (∏ p ∈ small, ((n.factorization p : ℝ) + 1)) *
      (∏ p ∈ large, ((n.factorization p : ℝ) + 1)) :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p < P₀)
      (fun p ↦ (n.factorization p : ℝ) + 1)).symm
  have hsmall : ∏ p ∈ small, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ small, (C₁ * ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) := by
    refine Finset.prod_le_prod (fun p _ ↦ by positivity) fun p hp ↦ ?_
    exact prime_power_divisor_bound (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hε
  have hlarge : ∏ p ∈ large, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε := by
    refine Finset.prod_le_prod (fun p _ ↦ by positivity) fun p hp ↦ ?_
    have hge : P₀ ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
    have hge' : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hge)
    exact prime_power_divisor_large hε hge'
  have hsmall_card : small.card ≤ P₀ := by
    have hsub : small ⊆ Finset.range P₀ := fun p hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hCpow : C₁ ^ small.card ≤ C₁ ^ P₀ := pow_le_pow_right₀ hC₁ hsmall_card
  have hprod_rpow : (∏ p ∈ small, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) *
      (∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) = (n : ℝ) ^ ε := by
    rw [Finset.prod_filter_mul_prod_filter_not,
      Real.finsetProd_rpow n.primeFactors (fun p ↦ ((p ^ n.factorization p : ℕ) : ℝ))
        (fun p _ ↦ Nat.cast_nonneg _) ε]
    congr 1
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn.ne'
  push_cast
  rw [hpart]
  calc (∏ p ∈ small, ((n.factorization p : ℝ) + 1)) *
        (∏ p ∈ large, ((n.factorization p : ℝ) + 1))
      ≤ (∏ p ∈ small, (C₁ * ((p ^ n.factorization p : ℕ) : ℝ) ^ ε)) *
        (∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) :=
        mul_le_mul hsmall hlarge (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = C₁ ^ small.card *
        ((∏ p ∈ small, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε) *
         (∏ p ∈ large, ((p ^ n.factorization p : ℕ) : ℝ) ^ ε)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    _ = C₁ ^ small.card * (n : ℝ) ^ ε := by rw [hprod_rpow]
    _ ≤ C₁ ^ P₀ * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right hCpow (by positivity)

/-- Multiplicativity of the L-function of an elliptic curve over a number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.LFunction.IsMultiplicative

/-- Prime-power Hasse-Deligne bound for the L-function of an elliptic curve over a
number field `K` of degree `d = [K : ℚ]`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (p k : ℕ), p.Prime →
    |(E.LFunction (p ^ k) : ℝ)| ≤
      ((k + 1 : ℝ) ^ (2 * Module.finrank ℚ K)) * (Real.sqrt p) ^ k

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E hE
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hmult : E.LFunction.IsMultiplicative := h1 K E
  have hglobal : ∀ n : ℕ, 0 < n →
      ‖(E.LFunction n : ℂ)‖ ≤ (n.divisors.card : ℝ) ^ (2 * d) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    intro n hn
    rw [Complex.norm_intCast]
    have hf_prod : E.LFunction n = ∏ p ∈ n.primeFactors, E.LFunction (p ^ n.factorization p) :=
      hmult.multiplicative_factorization E.LFunction hn.ne'
    rw [hf_prod, Int.cast_prod, Finset.abs_prod]
    have hle : ∏ p ∈ n.primeFactors, |(E.LFunction (p ^ n.factorization p) : ℝ)| ≤
        ∏ p ∈ n.primeFactors,
          (((n.factorization p : ℝ) + 1) ^ (2 * d) * Real.sqrt p ^ (n.factorization p)) := by
      refine Finset.prod_le_prod (fun p _ ↦ abs_nonneg _) fun p hp ↦ ?_
      exact h2 K E p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
    refine hle.trans_eq ?_
    rw [Finset.prod_mul_distrib, prod_factorization_rpow_sqrt hn, Finset.prod_pow,
      Nat.card_divisors hn.ne', Nat.cast_prod]
    push_cast
    rfl
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real hlt
  have hy1' : (3 / 2 : ℝ) < y := EReal.coe_lt_coe_iff.mp hy1
  have hδ : 0 < (y - 3 / 2) / 2 := by linarith
  have hε : 0 < (y - 3 / 2) / (4 * (d : ℝ)) := by positivity
  obtain ⟨C, hC0, hC⟩ := card_divisors_le_const_mul_rpow hε
  have habs_le : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) ≤
      ((1 / 2 + (y - 3 / 2) / 2 : ℝ) + 1 : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨C ^ (2 * d), fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h1n := hglobal n hn_pos
    have h2n := hC n hn_pos
    have hpow : (n.divisors.card : ℝ) ^ (2 * d) ≤
        (C * (n : ℝ) ^ ((y - 3 / 2) / (4 * (d : ℝ)))) ^ (2 * d) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h2n (2 * d)
    have hrpow_mul : ((n : ℝ) ^ ((y - 3 / 2) / (4 * (d : ℝ)))) ^ (2 * d) =
        (n : ℝ) ^ ((y - 3 / 2) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      push_cast
      field_simp [hd_ne]
      ring
    calc ‖(E.LFunction n : ℂ)‖
        ≤ (n.divisors.card : ℝ) ^ (2 * d) * (n : ℝ) ^ (1 / 2 : ℝ) := h1n
      _ ≤ (C * (n : ℝ) ^ ((y - 3 / 2) / (4 * (d : ℝ)))) ^ (2 * d) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = C ^ (2 * d) * ((n : ℝ) ^ ((y - 3 / 2) / 2) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [mul_pow, hrpow_mul, mul_assoc]
      _ = C ^ (2 * d) * (n : ℝ) ^ (1 / 2 + (y - 3 / 2) / 2) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hn_pos), add_comm]
  have hlt_y : ((1 / 2 + (y - 3 / 2) / 2 : ℝ) + 1 : EReal) < (y : EReal) := by
    have hreal : (1 / 2 + (y - 3 / 2) / 2 : ℝ) + 1 < y := by linarith
    exact_mod_cast hreal
  exact not_lt_of_ge habs_le (lt_trans hlt_y hy2)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H2_R1
