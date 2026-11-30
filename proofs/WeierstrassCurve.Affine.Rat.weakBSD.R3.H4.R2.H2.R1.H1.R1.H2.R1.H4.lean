import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
From `|f(p^k)| ≤ (k + 1) p^k` and `(k + 1)^2 ≤ c_p p^k` with `c_p = 4` for `p ≤ 3` and `c_p = 1`
for `p ≥ 5` (since `(k + 1)^2 ≤ 4 · 2^k` and `(k + 1)^2 ≤ 4^k`), multiplicativity over the prime
factorization gives `f(n)^2 ≤ 16 n^3`, i.e. `|f(n)| ≤ 4 n^(3/2)`. Then
`LSeriesSummable_of_le_const_mul_rpow` with exponent `5/2 < 3` finishes.
-/

namespace A5Mult

lemma nat_aux (k : ℕ) : (k + 1) ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ 2 k]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num
    · nlinarith

lemma nat_aux2 (k : ℕ) : (k + 1) ^ 2 ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (k + 1 + 1) ^ 2 ≤ (2 * (k + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [mul_pow] at h1
    calc (k + 1 + 1) ^ 2 ≤ 2 ^ 2 * (k + 1) ^ 2 := h1
      _ ≤ 2 ^ 2 * 4 ^ k := Nat.mul_le_mul_left _ ih
      _ = 4 ^ (k + 1) := by ring

lemma c_bound (p k : ℕ) (hp : p.Prime) :
    ((k : ℝ) + 1) ^ 2 ≤ (if p ≤ 3 then (4 : ℝ) else 1) * (p : ℝ) ^ k := by
  split_ifs with h
  · have h1 : (k + 1) ^ 2 ≤ 4 * 2 ^ k := nat_aux k
    have h2 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) k
    have h1' : ((k : ℝ) + 1) ^ 2 ≤ 4 * 2 ^ k := by exact_mod_cast h1
    linarith
  · have h1 : (k + 1) ^ 2 ≤ 4 ^ k := nat_aux2 k
    have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
    have h2 : (4 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) h4 k
    have h1' : ((k : ℝ) + 1) ^ 2 ≤ 4 ^ k := by exact_mod_cast h1
    linarith

lemma pp_bound (f : ArithmeticFunction ℤ)
    (hb : ∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * (p : ℝ) ^ k)
    (p k : ℕ) (hp : p.Prime) :
    ((f (p ^ k) : ℤ) : ℝ) ^ 2 ≤ (if p ≤ 3 then (4 : ℝ) else 1) * ((p : ℝ) ^ k) ^ 3 := by
  have h := hb p k hp
  have hc := c_bound p k hp
  have hsq : ((f (p ^ k) : ℤ) : ℝ) ^ 2 ≤ (((k : ℝ) + 1) * (p : ℝ) ^ k) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpk : 0 ≤ ((p : ℝ) ^ k) ^ 2 := by positivity
  calc ((f (p ^ k) : ℤ) : ℝ) ^ 2 ≤ (((k : ℝ) + 1) * (p : ℝ) ^ k) ^ 2 := hsq
    _ = ((k : ℝ) + 1) ^ 2 * ((p : ℝ) ^ k) ^ 2 := by ring
    _ ≤ ((if p ≤ 3 then (4 : ℝ) else 1) * (p : ℝ) ^ k) * ((p : ℝ) ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_right hc hpk
    _ = (if p ≤ 3 then (4 : ℝ) else 1) * ((p : ℝ) ^ k) ^ 3 := by ring

lemma prod_c_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (if p ≤ 3 then (4 : ℝ) else 1) ≤ 16 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsub : S.filter (fun p => p ≤ 3) ⊆ {2, 3} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have h2 := (hS p hp.1).two_le
    have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl <;> simp
  have hc : (S.filter (fun p => p ≤ 3)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide)
  calc (4 : ℝ) ^ (S.filter (fun p => p ≤ 3)).card ≤ 4 ^ 2 :=
        pow_le_pow_right₀ (by norm_num) hc
    _ = 16 := by norm_num

lemma sq_bound (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hb : ∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * (p : ℝ) ^ k)
    (n : ℕ) (hn : n ≠ 0) :
    ((f n : ℤ) : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ 3 := by
  have hfn := ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hn
  have hnn : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  rw [hfn, Finsupp.prod, Nat.support_factorization, Int.cast_prod, ← Finset.prod_pow, hnn,
    ← Finset.prod_pow]
  calc ∏ p ∈ n.primeFactors, ((f (p ^ n.factorization p) : ℤ) : ℝ) ^ 2
      ≤ ∏ p ∈ n.primeFactors,
          ((if p ≤ 3 then (4 : ℝ) else 1) * ((p : ℝ) ^ n.factorization p) ^ 3) :=
        Finset.prod_le_prod (fun p _ => sq_nonneg _)
          (fun p hp => pp_bound f hb p _ (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ n.primeFactors, (if p ≤ 3 then (4 : ℝ) else 1)) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ 3 := Finset.prod_mul_distrib
    _ ≤ 16 * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ 3 := by
        apply mul_le_mul_of_nonneg_right
          (prod_c_le _ (fun p hp => Nat.prime_of_mem_primeFactors hp))
        exact Finset.prod_nonneg (fun p _ => by positivity)

theorem summable3 (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hb : ∀ p k : ℕ, p.Prime → |(f (p ^ k) : ℝ)| ≤ (k + 1) * (p : ℝ) ^ k) :
    LSeriesSummable (fun n : ℕ ↦ (f n : ℂ)) 3 := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 5 / 2) (by norm_num) ⟨4, fun n hn => ?_⟩
  rw [Complex.norm_intCast]
  have h := sq_bound f hf hb n hn
  have hB : 0 ≤ 4 * (n : ℝ) ^ ((5 / 2 : ℝ) - 1) := by positivity
  have hB2 : (4 * (n : ℝ) ^ ((5 / 2 : ℝ) - 1)) ^ 2 = 16 * (n : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((5 / 2 : ℝ) - 1)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    have he : ((5 / 2 : ℝ) - 1) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_natCast]
    norm_num
  have hsa := sq_abs ((f n : ℤ) : ℝ)
  nlinarith [abs_nonneg ((f n : ℤ) : ℝ)]

end A5Mult

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H4 := by
  intro f hf hb
  exact A5Mult.summable3 f hf hb
