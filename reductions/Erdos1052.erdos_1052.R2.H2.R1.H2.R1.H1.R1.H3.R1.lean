import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H3
-- Credit: @pabloruizetc

/-!
# Compactness and Prime-Successor Forest Tail Reduction for Even Exponents

We eliminate the exponent `a` and the binary seed `1 + 2 ^ a` from
`Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H3` by splitting into two independent hypotheses:

1. `H1` (Forest reciprocal tail bound): for any finite set `S` of odd primes `≠ q` whose
   prime-successor relation `r ∣ p + 1` forms a pairwise-disjoint squarefree forest with
   `∑ p ∈ S, (p + 1).factorization q ≤ e`, and any cutoffs `2 ≤ M ≤ B`,
   `∑_{p ∈ S, B < p} 1 / (p - 1) ≤ 2 * (4 + e + M) / B + ∑_{r ∈ S, M < r ≤ B} 1 / (r - 1)`.
2. `H2` (No infinite prime-successor forest at the target abundance): for a fixed admissible
   even-power single-prime core `q ^ e`, there is no infinite set of odd primes `≠ q` satisfying
   the induced local forest, `q`-valuation, core-divisor, and mod-3 residue-2 constraints whose
   partial abundance products converge to `2 * q ^ e / (1 + q ^ e)`.

In `main`, assuming infinitely many valid exponents `a`, we extract a pointwise convergent
subsequence of indicator functions in the compact space `ℕ → Bool`, transfer the local forest
constraints to the limit `f`, use `H1` to pass the abundance product identity to the limit
`2 * q ^ e / (1 + q ^ e)`, rule out finiteness of `{p | f p = true}` since every finite solution
lies strictly below `2 * q ^ e / (1 + q ^ e)`, and contradict `H2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H3_R1

open scoped BigOperators
open Filter Topology

/-- Forest reciprocal tail bound for a finite pairwise-disjoint prime-successor forest with
bounded `q`-valuation budget `e`. -/
def H1 : Prop :=
  ∀ q e M B : ℕ, q.Prime → q ≠ 2 → 2 ≤ M → M ≤ B →
    ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (∀ p ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 → r ∈ S ∧ ¬ r ^ 2 ∣ p + 1) →
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ p₁ + 1 ∧ r ∣ p₂ + 1)) →
      (∑ p ∈ S, (p + 1).factorization q) ≤ e →
      (∑ p ∈ S.filter (fun p => B < p), (1 : ℝ) / ((p : ℝ) - 1)) ≤
        (2 * (4 + e + M : ℝ)) / (B : ℝ) +
          ∑ r ∈ S.filter (fun r => M < r ∧ r ≤ B), (1 : ℝ) / ((r : ℝ) - 1)

/-- Nonexistence of an infinite prime-successor forest whose partial abundance products converge
to `2 * q ^ e / (1 + q ^ e)`. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 → (1 + q ^ e) % 4 = 2 →
    (∀ r, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ¬ ∃ f : ℕ → Bool, {p | f p = true}.Infinite ∧
      (∀ p, f p = true → p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (∀ p, f p = true → ∀ r, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 →
        f r = true ∧ ¬ r ^ 2 ∣ p + 1) ∧
      (∀ p₁ p₂, f p₁ = true → f p₂ = true → p₁ ≠ p₂ →
        ∀ r, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ p₁ + 1 ∧ r ∣ p₂ + 1)) ∧
      (∀ r, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e →
        f r = true ∧ ∀ p, f p = true → ¬ r ∣ p + 1) ∧
      (∀ F : Finset ℕ, (∀ p ∈ F, f p = true) →
        (∑ p ∈ F, (p + 1).factorization q) ≤ e ∧
        (F.filter (fun p => p % 3 = 2)).card ≤ if q = 3 then e else 1) ∧
      Tendsto (fun B => ∏ p ∈ (Finset.range (B + 1)).filter (fun p => f p = true),
        ((1 : ℝ) + 1 / (p : ℝ))) atTop (nhds (2 * (q : ℝ) ^ e / (1 + (q : ℝ) ^ e)))

section Helpers

private lemma prime_product_val (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hpS => (hp p hpS).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S r _

private lemma rhs_val_other {a q e r : ℕ} {S : Finset ℕ} (hq : q.Prime) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrq : r ≠ q) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) :
    (2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  have h2ne : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hqne : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hSne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hnr2 : ¬ r ∣ 2 ^ (a + 1) := fun h =>
    hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  have hnrq : ¬ r ∣ q ^ e := fun h =>
    hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul (mul_ne_zero h2ne hqne) hSne, Finsupp.add_apply,
    Nat.factorization_mul h2ne hqne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnr2,
    Nat.factorization_eq_zero_of_not_dvd hnrq, zero_add, zero_add,
    prime_product_val S (fun p hp => (hS p hp).1) r]

private lemma rhs_val_q {a q e : ℕ} {S : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) :
    (2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p).factorization q = e := by
  have h2ne : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hqne : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hSne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hnq2 : ¬ q ∣ 2 ^ (a + 1) := fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  have hqnotS : q ∉ S := fun hqS => (hS q hqS).2.2 rfl
  rw [Nat.factorization_mul (mul_ne_zero h2ne hqne) hSne, Finsupp.add_apply,
    Nat.factorization_mul h2ne hqne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnq2, zero_add,
    hq.factorization_pow, Finsupp.single_eq_same,
    prime_product_val S (fun p hp => (hS p hp).1) q, if_neg hqnotS, add_zero]

private lemma lhs_val_eq {a q e r : ℕ} {S : Finset ℕ} :
    ((1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p)).factorization r =
      (1 + 2 ^ a).factorization r + (1 + q ^ e).factorization r +
        ∑ p ∈ S, (p + 1).factorization r := by
  have h1 : 1 + 2 ^ a ≠ 0 := by positivity
  have h2 : 1 + q ^ e ≠ 0 := by positivity
  have h3 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  rw [Nat.factorization_mul (mul_ne_zero h1 h2) h3, Finsupp.add_apply,
    Nat.factorization_mul h1 h2, Finsupp.add_apply,
    Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [add_comm]

private lemma forest_properties {a q e : ℕ} {S : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    (∀ p ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 → r ∈ S ∧ ¬ r ^ 2 ∣ p + 1) ∧
    (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ p₁ + 1 ∧ r ∣ p₂ + 1)) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e →
      ∀ p ∈ S, ¬ r ∣ p + 1) ∧
    (∑ p ∈ S, (p + 1).factorization q) ≤ e := by
  have hval_r : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q →
      (1 + 2 ^ a).factorization r + (1 + q ^ e).factorization r +
        ∑ p ∈ S, (p + 1).factorization r = if r ∈ S then 1 else 0 := by
    intro r hr hr2 hrq
    rw [← lhs_val_eq, hbal, rhs_val_other hq hr hr2 hrq hS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hpS r hr hr2 hrq hrp
    have hge1 : 1 ≤ (p + 1).factorization r :=
      hr.factorization_pos_of_dvd (by positivity) hrp
    have hsum : (p + 1).factorization r ≤ ∑ x ∈ S, (x + 1).factorization r :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization r) (fun _ _ => Nat.zero_le _) hpS
    have hv := hval_r r hr hr2 hrq
    have hrS : r ∈ S := by
      by_contra hnot
      rw [if_neg hnot] at hv
      omega
    refine ⟨hrS, ?_⟩
    intro hr2dvd
    have hge2 : 2 ≤ (p + 1).factorization r :=
      (hr.pow_dvd_iff_le_factorization (by positivity)).mp hr2dvd
    rw [if_pos hrS] at hv
    omega
  · intro p₁ hp₁ p₂ hp₂ hne r hr hr2 hrq ⟨hd₁, hd₂⟩
    have h1 : 1 ≤ (p₁ + 1).factorization r :=
      hr.factorization_pos_of_dvd (by positivity) hd₁
    have h2 : 1 ≤ (p₂ + 1).factorization r :=
      hr.factorization_pos_of_dvd (by positivity) hd₂
    have hpair : (p₁ + 1).factorization r + (p₂ + 1).factorization r ≤
        ∑ x ∈ S, (x + 1).factorization r := by
      have hsub : ({p₁, p₂} : Finset ℕ) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hp₁
        · rw [Finset.mem_singleton.mp hx2]; exact hp₂
      calc (p₁ + 1).factorization r + (p₂ + 1).factorization r
          = ∑ x ∈ ({p₁, p₂} : Finset ℕ), (x + 1).factorization r := by
              rw [Finset.sum_pair hne]
        _ ≤ ∑ x ∈ S, (x + 1).factorization r :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hv := hval_r r hr hr2 hrq
    split_ifs at hv <;> omega
  · intro r hr hr2 hrq hrcore p hpS hrp
    have h1 : 1 ≤ (1 + q ^ e).factorization r :=
      hr.factorization_pos_of_dvd (by positivity) hrcore
    have h2 : 1 ≤ (p + 1).factorization r :=
      hr.factorization_pos_of_dvd (by positivity) hrp
    have hsum : (p + 1).factorization r ≤ ∑ x ∈ S, (x + 1).factorization r :=
      Finset.single_le_sum (f := fun x => (x + 1).factorization r) (fun _ _ => Nat.zero_le _) hpS
    have hv := hval_r r hr hr2 hrq
    split_ifs at hv <;> omega
  · have hvq : (1 + 2 ^ a).factorization q + (1 + q ^ e).factorization q +
        ∑ p ∈ S, (p + 1).factorization q = e := by
      rw [← lhs_val_eq, hbal, rhs_val_q hq hq2 hS]
    omega

private lemma prod_abundance_eq {a q e : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    (∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ))) =
      (2 * (q : ℝ) ^ e / (1 + (q : ℝ) ^ e)) * ((2 : ℝ) ^ a / (1 + (2 : ℝ) ^ a)) := by
  have hcast : ((1 : ℝ) + (2 : ℝ) ^ a) * ((1 : ℝ) + (q : ℝ) ^ e) *
      (∏ p ∈ S, ((1 : ℝ) + (p : ℝ))) =
      2 * (2 : ℝ) ^ a * (q : ℝ) ^ e * (∏ p ∈ S, (p : ℝ)) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hbal
    push_cast at h
    rw [pow_succ'] at h
    linarith
  have hPpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hS p hp).1.pos
  have hprod_div : (∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ))) =
      (∏ p ∈ S, ((1 : ℝ) + (p : ℝ))) / (∏ p ∈ S, (p : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).1.ne_zero
    field_simp [hp0]
    ring
  rw [hprod_div]
  have h1 : (1 : ℝ) + (q : ℝ) ^ e ≠ 0 := by positivity
  have h2 : (1 : ℝ) + (2 : ℝ) ^ a ≠ 0 := by positivity
  have hPne : (∏ p ∈ S, (p : ℝ)) ≠ 0 := hPpos.ne'
  field_simp [h1, h2, hPne]
  linarith

private lemma one_add_sum_le_prod (F : Finset ℕ) (hpos : ∀ p ∈ F, (0 : ℝ) ≤ 1 / (p : ℝ)) :
    (1 : ℝ) + ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ ∏ p ∈ F, ((1 : ℝ) + 1 / (p : ℝ)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : (0 : ℝ) ≤ 1 / (a : ℝ) := hpos a (Finset.mem_insert_self a s)
    have hs0 : ∀ p ∈ s, (0 : ℝ) ≤ 1 / (p : ℝ) :=
      fun p hp => hpos p (Finset.mem_insert_of_mem hp)
    have hsum0 : (0 : ℝ) ≤ ∑ p ∈ s, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg hs0
    have hih := ih hs0
    nlinarith

private lemma tendsto_two_pow_div_one_add {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => (2 : ℝ) ^ (u n) / (1 + (2 : ℝ) ^ (u n))) atTop (nhds 1) := by
  have hpow : Tendsto (fun n => (2 : ℝ) ^ (u n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hu
  have hinv : Tendsto (fun n => ((2 : ℝ) ^ (u n))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hden : Tendsto (fun n => (1 : ℝ) + ((2 : ℝ) ^ (u n))⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hrew : (fun n => (2 : ℝ) ^ (u n) / (1 + (2 : ℝ) ^ (u n))) =
      fun n => (1 + ((2 : ℝ) ^ (u n))⁻¹)⁻¹ := by
    ext n
    have hne : (2 : ℝ) ^ (u n) ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [hrew]
  simpa using hden.inv₀ (by norm_num)

private lemma real_one_le_prod (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ x ∈ t, f x := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma real_prod_le_prod_of_subset {s t : Finset ℕ} (hst : s ⊆ t)
    (f : ℕ → ℝ) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  classical
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x :=
    real_one_le_prod _ _ fun x hx => hf x (Finset.sdiff_subset hx)
  have h2 : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => by linarith [hf x (hst hx)]
  nlinarith

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro h1 h2 q e hq hq2 he2 heven hne9 hmod4 hobs
  by_contra hnotfin
  have hinf : Set.Infinite {a : ℕ | 5 ≤ a ∧ Even a ∧
      (q ≠ 3 → ∀ m : ℕ, Odd m → a = 2 * m →
        ∀ d : ℕ, d.Prime → d ≠ 5 → d ∣ m → d % 8 ≠ 5 ∧ d % 8 ≠ 7) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)} := hnotfin
  let A : Set ℕ := {a : ℕ | 5 ≤ a ∧ Even a ∧
      (q ≠ 3 → ∀ m : ℕ, Odd m → a = 2 * m →
        ∀ d : ℕ, d.Prime → d ≠ 5 → d ∣ m → d % 8 ≠ 5 ∧ d % 8 ≠ 7) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  have ha_mono : StrictMono a := Nat.nth_strictMono hinf
  have ha_mem : ∀ n, a n ∈ A := fun n => Nat.nth_mem_of_infinite hinf n
  let S : ℕ → Finset ℕ := fun n => Classical.choose (ha_mem n).2.2.2.2.2
  have hS_spec : ∀ n, 4 ≤ (S n).card ∧
      S n ⊆ Finset.Icc 3 ((1 + 2 ^ a n) * (1 + q ^ e)) ∧
      (∀ p ∈ S n, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      ((S n).filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a n → r ∈ S n) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S n) ∧
      (1 + 2 ^ a n) * (1 + q ^ e) * (∏ p ∈ S n, (1 + p)) =
        2 ^ (a n + 1) * q ^ e * (∏ p ∈ S n, p) :=
    fun n => Classical.choose_spec (ha_mem n).2.2.2.2.2
  have hforest : ∀ n,
      (∀ p ∈ S n, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 → r ∈ S n ∧ ¬ r ^ 2 ∣ p + 1) ∧
      (∀ p₁ ∈ S n, ∀ p₂ ∈ S n, p₁ ≠ p₂ →
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ p₁ + 1 ∧ r ∣ p₂ + 1)) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e →
        ∀ p ∈ S n, ¬ r ∣ p + 1) ∧
      (∑ p ∈ S n, (p + 1).factorization q) ≤ e :=
    fun n => forest_properties hq hq2 (hS_spec n).2.2.1 (hS_spec n).2.2.2.2.2.2
  let g : ℕ → (ℕ → Bool) := fun n p => decide (p ∈ S n)
  obtain ⟨f, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := g) (fun _ => Set.mem_univ _)
  have hpt : ∀ p : ℕ, ∀ᶠ k in atTop, (p ∈ S (φ k)) ↔ (f p = true) := by
    intro p
    have hlimp : Tendsto (fun k => g (φ k) p) atTop (nhds (f p)) :=
      (tendsto_pi_nhds.mp hφ_lim) p
    have hev : ∀ᶠ k in atTop, g (φ k) p = f p := by
      rw [nhds_discrete, tendsto_pure] at hlimp
      exact hlimp
    exact hev.mono fun k hk => by
      dsimp [g] at hk
      rw [← hk, decide_eq_true_iff]
  have hprefix : ∀ B : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ p ≤ B, (p ∈ S (φ k)) ↔ (f p = true) := by
    intro B
    have hall : ∀ᶠ k in atTop, ∀ p ∈ Finset.range (B + 1), (p ∈ S (φ k)) ↔ (f p = true) :=
      (Finset.eventually_all (Finset.range (B + 1))).mpr fun p _ => hpt p
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall
    exact ⟨N, fun k hk p hp => hN k hk p (Finset.mem_range.mpr (by omega))⟩
  let F : ℕ → Finset ℕ := fun B => (Finset.range (B + 1)).filter (fun p => f p = true)
  have hfilter_eq : ∀ B : ℕ, ∃ N : ℕ, ∀ k ≥ N, (S (φ k)).filter (fun p => p ≤ B) = F B := by
    intro B
    obtain ⟨N, hN⟩ := hprefix B
    refine ⟨N, fun k hk => ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, F]
    constructor
    · rintro ⟨hpS, hpB⟩
      exact ⟨by omega, (hN k hk p hpB).mp hpS⟩
    · rintro ⟨hpB, hfp⟩
      exact ⟨(hN k hk p (by omega)).mpr hfp, by omega⟩
  have hf_prime : ∀ p : ℕ, f p = true → p.Prime ∧ p ≠ 2 ∧ p ≠ q := by
    intro p hfp
    obtain ⟨N, hN⟩ := hprefix p
    exact (hS_spec (φ N)).2.2.1 p ((hN N le_rfl p le_rfl).mpr hfp)
  have hf_closed : ∀ p : ℕ, f p = true → ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 →
      f r = true ∧ ¬ r ^ 2 ∣ p + 1 := by
    intro p hfp r hr hr2 hrq hrp
    obtain ⟨N, hN⟩ := hprefix (max p r)
    have hpS : p ∈ S (φ N) := (hN N le_rfl p (le_max_left p r)).mpr hfp
    obtain ⟨hrS, hnsq⟩ := (hforest (φ N)).1 p hpS r hr hr2 hrq hrp
    exact ⟨(hN N le_rfl r (le_max_right p r)).mp hrS, hnsq⟩
  have hf_disj : ∀ p₁ p₂ : ℕ, f p₁ = true → f p₂ = true → p₁ ≠ p₂ →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ p₁ + 1 ∧ r ∣ p₂ + 1) := by
    intro p₁ p₂ hf₁ hf₂ hne r hr hr2 hrq
    obtain ⟨N, hN⟩ := hprefix (max p₁ p₂)
    exact (hforest (φ N)).2.1 p₁ ((hN N le_rfl p₁ (le_max_left _ _)).mpr hf₁)
      p₂ ((hN N le_rfl p₂ (le_max_right _ _)).mpr hf₂) hne r hr hr2 hrq
  have hf_core : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e →
      f r = true ∧ ∀ p : ℕ, f p = true → ¬ r ∣ p + 1 := by
    intro r hr hr2 hrq hrcore
    refine ⟨?_, ?_⟩
    · obtain ⟨N, hN⟩ := hprefix r
      exact (hN N le_rfl r le_rfl).mp ((hS_spec (φ N)).2.2.2.2.2.1 r hr hr2 hrq hrcore)
    · intro p hfp
      obtain ⟨N, hN⟩ := hprefix (max p r)
      exact (hforest (φ N)).2.2.1 r hr hr2 hrq hrcore p
        ((hN N le_rfl p (le_max_left _ _)).mpr hfp)
  have hf_sub : ∀ G : Finset ℕ, (∀ p ∈ G, f p = true) → ∃ k : ℕ, G ⊆ S (φ k) := by
    intro G hG
    let B := G.sup id
    obtain ⟨N, hN⟩ := hprefix B
    refine ⟨N, fun p hpG => ?_⟩
    have hpB : p ≤ B := Finset.le_sup (f := id) hpG
    exact (hN N le_rfl p hpB).mpr (hG p hpG)
  have hf_qbud : ∀ G : Finset ℕ, (∀ p ∈ G, f p = true) →
      (∑ p ∈ G, (p + 1).factorization q) ≤ e := by
    intro G hG
    obtain ⟨k, hk⟩ := hf_sub G hG
    exact (Finset.sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => Nat.zero_le _)).trans
      (hforest (φ k)).2.2.2
  have hf_mod3 : ∀ G : Finset ℕ, (∀ p ∈ G, f p = true) →
      (G.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) := by
    intro G hG
    obtain ⟨k, hk⟩ := hf_sub G hG
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hk)).trans (hS_spec (φ k)).2.2.2.1
  let L : ℝ := 2 * (q : ℝ) ^ e / (1 + (q : ℝ) ^ e)
  have hLpos : 0 < L := by
    have hqpos : (0 : ℝ) < (q : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr hq.pos) e
    positivity
  have hLlt2 : L < 2 := by
    dsimp [L]
    have hden : (0 : ℝ) < 1 + (q : ℝ) ^ e := by positivity
    rw [div_lt_iff₀ hden]
    linarith
  let P : ℕ → ℝ := fun B => ∏ p ∈ F B, ((1 : ℝ) + 1 / (p : ℝ))
  have hP_mono : Monotone P := by
    intro B₁ B₂ hB
    have hsub : F B₁ ⊆ F B₂ := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, F] at hp ⊢
      exact ⟨by omega, hp.2⟩
    exact real_prod_le_prod_of_subset hsub _ fun p _ => by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
  have hprod_S : ∀ n, (∏ p ∈ S n, ((1 : ℝ) + 1 / (p : ℝ))) =
      L * ((2 : ℝ) ^ (a n) / (1 + (2 : ℝ) ^ (a n))) :=
    fun n => prod_abundance_eq (hS_spec n).2.2.1 (hS_spec n).2.2.2.2.2.2
  have hprod_S_lt : ∀ n, (∏ p ∈ S n, ((1 : ℝ) + 1 / (p : ℝ))) < L := by
    intro n
    rw [hprod_S n]
    have hfrac : (2 : ℝ) ^ (a n) / (1 + (2 : ℝ) ^ (a n)) < 1 := by
      have hden : (0 : ℝ) < 1 + (2 : ℝ) ^ (a n) := by positivity
      rw [div_lt_one hden]
      linarith
    nlinarith
  have hP_le : ∀ B, P B ≤ L := by
    intro B
    obtain ⟨N, hN⟩ := hfilter_eq B
    have hsub : F B ⊆ S (φ N) := by
      rw [← hN N le_rfl]
      exact Finset.filter_subset _ _
    calc P B ≤ ∏ p ∈ S (φ N), ((1 : ℝ) + 1 / (p : ℝ)) :=
          real_prod_le_prod_of_subset hsub _ fun p _ => by
            have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
            linarith
      _ ≤ L := le_of_lt (hprod_S_lt (φ N))
  let R : ℕ → ℝ := fun B => ∑ p ∈ F B, (1 : ℝ) / ((p : ℝ) - 1)
  have hR_mono : Monotone R := by
    intro B₁ B₂ hB
    have hsub : F B₁ ⊆ F B₂ := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, F] at hp ⊢
      exact ⟨by omega, hp.2⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    have hfp := (Finset.mem_filter.mp hp).2
    have hp3 : 3 ≤ p := by
      have ⟨hpr, hne2, _⟩ := hf_prime p hfp
      have := hpr.two_le
      omega
    have : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    positivity
  have hR_le : ∀ B, R B ≤ 3 := by
    intro B
    have h1 : ∀ p ∈ F B, (1 : ℝ) / ((p : ℝ) - 1) ≤ (3 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      have hfp := (Finset.mem_filter.mp hp).2
      have hp3 : 3 ≤ p := by
        have ⟨hpr, hne2, _⟩ := hf_prime p hfp
        have := hpr.two_le
        omega
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [div_le_iff₀ hp1]
      have : (3 / 2 : ℝ) * (1 / (p : ℝ)) * ((p : ℝ) - 1) = (3 * (p : ℝ) - 3) / (2 * (p : ℝ)) := by
        field_simp [hp0.ne']
      rw [this, le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (p : ℝ))]
      linarith
    have hsum_le : R B ≤ (3 / 2 : ℝ) * ∑ p ∈ F B, (1 : ℝ) / (p : ℝ) := by
      calc R B ≤ ∑ p ∈ F B, (3 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum h1
        _ = (3 / 2 : ℝ) * ∑ p ∈ F B, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]
    have hprod_ge : 1 + ∑ p ∈ F B, (1 : ℝ) / (p : ℝ) ≤ P B :=
      one_add_sum_le_prod (F B) fun p _ => by positivity
    have hPL : P B ≤ L := hP_le B
    linarith
  have hR_bdd : BddAbove (Set.range R) := ⟨3, by rintro _ ⟨B, rfl⟩; exact hR_le B⟩
  have hR_lim : Tendsto R atTop (nhds (⨆ B, R B)) := tendsto_atTop_ciSup hR_mono hR_bdd
  have hP_bdd : BddAbove (Set.range P) := ⟨L, by rintro _ ⟨B, rfl⟩; exact hP_le B⟩
  have hP_lim : Tendsto P atTop (nhds (⨆ B, P B)) := tendsto_atTop_ciSup hP_mono hP_bdd
  have hP_sup_le : (⨆ B, P B) ≤ L := ciSup_le hP_le
  have hP_sup_eq : (⨆ B, P B) = L := by
    apply le_antisymm hP_sup_le
    by_contra hlt
    push Not at hlt
    have hP0_pos : (0 : ℝ) < ⨆ B, P B := by
      have h0 : (1 : ℝ) ≤ P 0 := by
        dsimp [P]
        exact real_one_le_prod _ _ fun p _ => by
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith
      exact lt_of_lt_of_le (by norm_num) (h0.trans (le_ciSup hP_bdd 0))
    have hratio : 1 < L / (⨆ B, P B) := (one_lt_div hP0_pos).mpr hlt
    have hlog_pos : 0 < Real.log (L / (⨆ B, P B)) := Real.log_pos hratio
    let δ : ℝ := Real.log (L / (⨆ B, P B)) / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hR_ev : ∀ᶠ B in atTop, |(⨆ n, R n) - R B| < δ := by
      have := Metric.tendsto_atTop.mp hR_lim δ hδ_pos
      refine eventually_atTop.mpr ?_
      obtain ⟨M₀, hM₀⟩ := this
      refine ⟨M₀, fun B hB => ?_⟩
      simpa [Real.dist_eq, abs_sub_comm] using hM₀ B hB
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hR_ev
    let M : ℕ := max 2 M₀
    have hM2 : 2 ≤ M := le_max_left 2 M₀
    have hRM : ∀ B ≥ M, R B - R M < δ := by
      intro B hB
      have h1 : (⨆ n, R n) - R M < δ := by
        have hle : R M ≤ ⨆ n, R n := le_ciSup hR_bdd M
        have habs := hM₀ M (le_max_right 2 M₀)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs
        exact habs
      have h2 : R B ≤ ⨆ n, R n := le_ciSup hR_bdd B
      linarith
    let B : ℕ := max M (Nat.ceil ((2 * (4 + e + M : ℝ)) / δ) + 1)
    have hMB : M ≤ B := le_max_left _ _
    have hB_bound : (2 * (4 + e + M : ℝ)) / (B : ℝ) < δ := by
      have hBgt : (2 * (4 + e + M : ℝ)) / δ < (B : ℝ) := by
        have h1 : (Nat.ceil ((2 * (4 + e + M : ℝ)) / δ) : ℝ) + 1 ≤ (B : ℝ) := by
          dsimp [B]
          exact_mod_cast le_max_right M (Nat.ceil ((2 * (4 + e + M : ℝ)) / δ) + 1)
        have h2 : (2 * (4 + e + M : ℝ)) / δ ≤ (Nat.ceil ((2 * (4 + e + M : ℝ)) / δ) : ℝ) :=
          Nat.le_ceil _
        linarith
      have hBpos : (0 : ℝ) < (B : ℝ) := by
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hM2.trans hMB
        linarith
      rw [div_lt_iff₀ hBpos]
      have := (div_lt_iff₀ hδ_pos).mp hBgt
      linarith
    obtain ⟨N, hN⟩ := hfilter_eq B
    have hstep_le : ∀ k ≥ N,
        L * ((2 : ℝ) ^ (a (φ k)) / (1 + (2 : ℝ) ^ (a (φ k)))) ≤
          (⨆ n, P n) * Real.exp (2 * δ) := by
      intro k hk
      rw [← hprod_S (φ k)]
      have hsplit : (∏ p ∈ S (φ k), ((1 : ℝ) + 1 / (p : ℝ))) =
          (∏ p ∈ (S (φ k)).filter (fun p => p ≤ B), ((1 : ℝ) + 1 / (p : ℝ))) *
          (∏ p ∈ (S (φ k)).filter (fun p => B < p), ((1 : ℝ) + 1 / (p : ℝ))) := by
        have hnot : (S (φ k)).filter (fun p => ¬ p ≤ B) = (S (φ k)).filter (fun p => B < p) := by
          ext p; simp
        rw [← hnot, Finset.prod_filter_mul_prod_filter_not]
      rw [hsplit, hN k hk]
      have htail_sum : (∑ p ∈ (S (φ k)).filter (fun p => B < p), (1 : ℝ) / ((p : ℝ) - 1)) < 2 * δ := by
        have htail_h1 := h1 q e M B hq hq2 hM2 hMB (S (φ k))
          (hS_spec (φ k)).2.2.1 (hforest (φ k)).1 (hforest (φ k)).2.1 (hforest (φ k)).2.2.2
        have hmid_eq : (S (φ k)).filter (fun r => M < r ∧ r ≤ B) =
            (F B).filter (fun r => M < r) := by
          rw [← hN k hk]
          ext r
          simp only [Finset.mem_filter]
          tauto
        have hmid_diff : (∑ r ∈ (F B).filter (fun r => M < r), (1 : ℝ) / ((r : ℝ) - 1)) =
            R B - R M := by
          have hFM : (F B).filter (fun r => ¬ M < r) = F M := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_range, F]
            constructor
            · rintro ⟨⟨_, hfr⟩, hle⟩; exact ⟨by omega, hfr⟩
            · rintro ⟨hrM, hfr⟩; exact ⟨⟨by omega, hfr⟩, by omega⟩
          have hsum_split : (∑ r ∈ (F B).filter (fun r => M < r), (1 : ℝ) / ((r : ℝ) - 1)) +
              (∑ r ∈ (F B).filter (fun r => ¬ M < r), (1 : ℝ) / ((r : ℝ) - 1)) = R B :=
            Finset.sum_filter_add_sum_filter_not (F B) (fun r => M < r) _
          rw [hFM] at hsum_split
          dsimp [R] at hsum_split ⊢
          linarith
        rw [hmid_eq, hmid_diff] at htail_h1
        have hRM_B := hRM B hMB
        linarith
      have htail_prod : (∏ p ∈ (S (φ k)).filter (fun p => B < p), ((1 : ℝ) + 1 / (p : ℝ))) ≤
          Real.exp (2 * δ) := by
        calc (∏ p ∈ (S (φ k)).filter (fun p => B < p), ((1 : ℝ) + 1 / (p : ℝ)))
            ≤ ∏ p ∈ (S (φ k)).filter (fun p => B < p), Real.exp ((1 : ℝ) / ((p : ℝ) - 1)) := by
              refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
              have hpS := (Finset.mem_filter.mp hp).1
              have hp3 : 3 ≤ p := by
                have ⟨hpr, hne2, _⟩ := (hS_spec (φ k)).2.2.1 p hpS
                have := hpr.two_le
                omega
              have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
              have hinv : (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) :=
                one_div_le_one_div_of_le (by linarith) (by linarith)
              calc (1 : ℝ) + 1 / (p : ℝ) ≤ 1 + 1 / ((p : ℝ) - 1) := by linarith
                _ = 1 / ((p : ℝ) - 1) + 1 := by ring
                _ ≤ Real.exp (1 / ((p : ℝ) - 1)) := Real.add_one_le_exp _
          _ = Real.exp (∑ p ∈ (S (φ k)).filter (fun p => B < p), (1 : ℝ) / ((p : ℝ) - 1)) := by
              rw [Real.exp_sum]
          _ ≤ Real.exp (2 * δ) := Real.exp_le_exp.mpr (le_of_lt htail_sum)
      have hPB_le : P B ≤ ⨆ n, P n := le_ciSup hP_bdd B
      have hPB_nn : 0 ≤ P B := Finset.prod_nonneg fun p _ => by positivity
      have hexp_nn : 0 ≤ Real.exp (2 * δ) := by positivity
      calc P B * (∏ p ∈ (S (φ k)).filter (fun p => B < p), ((1 : ℝ) + 1 / (p : ℝ)))
          ≤ P B * Real.exp (2 * δ) := mul_le_mul_of_nonneg_left htail_prod hPB_nn
        _ ≤ (⨆ n, P n) * Real.exp (2 * δ) := mul_le_mul_of_nonneg_right hPB_le hexp_nn
    have haφ_top : Tendsto (fun k => a (φ k)) atTop atTop :=
      (ha_mono.comp hφ_mono).tendsto_atTop
    have hlhs_lim : Tendsto (fun k => L * ((2 : ℝ) ^ (a (φ k)) / (1 + (2 : ℝ) ^ (a (φ k)))))
        atTop (nhds L) := by
      simpa using tendsto_const_nhds.mul (tendsto_two_pow_div_one_add haφ_top)
    have hL_le : L ≤ (⨆ n, P n) * Real.exp (2 * δ) :=
      le_of_tendsto hlhs_lim (eventually_atTop.mpr ⟨N, hstep_le⟩)
    have hexp_lt : Real.exp (2 * δ) < L / (⨆ n, P n) := by
      have h2δ : 2 * δ < Real.log (L / (⨆ n, P n)) := by
        dsimp [δ]; linarith
      calc Real.exp (2 * δ) < Real.exp (Real.log (L / (⨆ n, P n))) := Real.exp_lt_exp.mpr h2δ
        _ = L / (⨆ n, P n) := Real.exp_log (div_pos hLpos hP0_pos)
    have : (⨆ n, P n) * Real.exp (2 * δ) < L := by
      have := mul_lt_mul_of_pos_left hexp_lt hP0_pos
      rwa [mul_div_cancel₀ _ hP0_pos.ne'] at this
    linarith
  have hP_lim_L : Tendsto P atTop (nhds L) := by rwa [hP_sup_eq] at hP_lim
  have hf_inf : {p : ℕ | f p = true}.Infinite := by
    intro hfin
    obtain ⟨B₀, hB₀⟩ := hfin.bddAbove
    have hP_const : ∀ B ≥ B₀, P B = P B₀ := by
      intro B hB
      have hFeq : F B = F B₀ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, F]
        constructor
        · rintro ⟨_, hfp⟩
          have hpB₀ : p ≤ B₀ := hB₀ hfp
          exact ⟨by omega, hfp⟩
        · rintro ⟨hpB₀, hfp⟩
          exact ⟨by omega, hfp⟩
      dsimp [P]
      rw [hFeq]
    have hP_lim_B₀ : Tendsto P atTop (nhds (P B₀)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨B₀, fun B hB => (hP_const B hB).symm⟩)
    have hPB₀_eq : P B₀ = L := tendsto_nhds_unique hP_lim_B₀ hP_lim_L
    obtain ⟨N, hN⟩ := hfilter_eq B₀
    have hsub : F B₀ ⊆ S (φ N) := by
      rw [← hN N le_rfl]
      exact Finset.filter_subset _ _
    have hle : P B₀ ≤ ∏ p ∈ S (φ N), ((1 : ℝ) + 1 / (p : ℝ)) :=
      real_prod_le_prod_of_subset hsub _ fun p _ => by
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
    have hlt := hprod_S_lt (φ N)
    linarith
  exact h2 q e hq hq2 he2 heven hne9 hmod4 hobs
    ⟨f, hf_inf, hf_prime, hf_closed, hf_disj, hf_core,
      fun F hF => ⟨hf_qbud F hF, hf_mod3 F hF⟩, hP_lim_L⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H3_R1
