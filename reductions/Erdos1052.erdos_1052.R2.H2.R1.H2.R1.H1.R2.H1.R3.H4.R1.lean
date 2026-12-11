import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R2.H1.R3.H4.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R2.H1.R3.H4
-- Credit: @vovakirdan

/-!
# Recover the exponent of two from the odd support

The exact product identity determines a as the sum of the 2-adic
valuations of the successors of the primes in S. Thus it suffices to
control the supports. The valuation at three separates three regimes.
When q is 3, lifting the exponent charges 1 + v₃(a) against e.
Otherwise at most one factor of 3 can occur on the right, and for
odd a this entire allowance is used up by the binary term.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R3_H4_R1

open Finset

def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
  (1 + q ^ e) % 4 = 2 →
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
  {S : Finset ℕ | q = 3 ∧ ∃ a : ℕ,
  Odd a ∧ 1 + a.factorization 3 + (S.filter (fun p => p % 3 = 2)).card ≤ e ∧
  ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a ∧
  5 ≤ a ∧ q ∣ 1 + 2 ^ a ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
  4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
  (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
  (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ 1 + q ^ e < m ∧ m ∣ 1 + 2 ^ a) ∧
  (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
  2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
  (1 + q ^ e) % 4 = 2 →
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
  {S : Finset ℕ | q ≠ 3 ∧ ∃ a : ℕ,
  Odd a ∧ 3 ∈ S ∧ ¬ 3 ∣ a ∧ (S.filter (fun p => p % 3 = 2)).card = 0 ∧
  ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a ∧
  5 ≤ a ∧ q ∣ 1 + 2 ^ a ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
  4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
  (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
  (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ 1 + q ^ e < m ∧ m ∣ 1 + 2 ^ a) ∧
  (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
  2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
  (1 + q ^ e) % 4 = 2 →
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
  {S : Finset ℕ | q ≠ 3 ∧ ∃ a : ℕ,
  Even a ∧ (S.filter (fun p => p % 3 = 2)).card ≤ 1 ∧
  ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a ∧
  5 ≤ a ∧ q ∣ 1 + 2 ^ a ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
  4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
  (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
  (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ 1 + q ^ e < m ∧ m ∣ 1 + 2 ^ a) ∧
  (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
  2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

lemma vprod {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (h p hp).ne_zero)]
  apply Eq.trans (b := ∑ p ∈ S, if r = p then (1 : ℕ) else 0)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [(h p hp).factorization, Finsupp.single_apply]; split <;> simp_all [eq_comm]
  · simp

lemma vpower {p : ℕ} (hp : p.Prime) (a r : ℕ) :
    (p ^ a).factorization r = if r = p then a else 0 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
    Finsupp.single_apply]
  by_cases h : r = p
  · subst r; simp
  · simp [h, Ne.symm h]

lemma binary_three {a : ℕ} (ha : Odd a) :
    (1 + 2 ^ a).factorization 3 = 1 + a.factorization 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (p := 3) (x := 1) (y := 2)
    (by decide : Odd 3) (by decide) (by decide) ha
  rw [one_pow, ← Nat.factorization_def _ Nat.prime_three,
    ← Nat.factorization_def _ Nat.prime_three,
    ← Nat.factorization_def _ Nat.prime_three] at h
  exact h.trans (by rw [show (1 + 2 : ℕ) = 3 from rfl, Nat.prime_three.factorization_self])

lemma odd_of_three {a : ℕ} (hd : 3 ∣ 1 + 2 ^ a) : Odd a := by
  rcases Nat.even_or_odd a with ha|ha
  · obtain ⟨k,rfl⟩ := ha
    rw [← two_mul, pow_mul] at hd
    have hh : (2^2 : ℕ)^k ≡ 1 [MOD 3] := by
      simpa using (show (2^2 : ℕ) ≡ 1 [MOD 3] by decide).pow k
    unfold Nat.ModEq at hh
    omega
  · exact ha

lemma charge {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hp : ∀ p ∈ S, p.Prime)
    (heq : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) (r : ℕ) :
    (1 + 2 ^ a).factorization r + (1 + q ^ e).factorization r +
      (∏ p ∈ S, (1 + p)).factorization r =
      (if r = 2 then a + 1 else 0) + (if r = q then e else 0) + (if r ∈ S then 1 else 0) := by
  have hq0 := hq.pos
  have hp0 : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p h => (hp p h).pos)
  have hs0 : 0 < ∏ p ∈ S, (1 + p) := Finset.prod_pos (by intros; omega)
  have h := congrArg (fun z : ℕ => z.factorization r) heq
  rw [Nat.factorization_mul (by positivity) hs0.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_mul (by positivity) hp0.ne', Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      vpower Nat.prime_two, vpower hq, vprod hp] at h
  exact h

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R3.H4 := by
  intro h₁ h₂ h₃ vt vb _ q e hq hq2 he heven hnine hmod hsq
  have f₁ := h₁ q e hq hq2 he heven hnine hmod hsq
  have f₂ := h₂ q e hq hq2 he heven hnine hmod hsq
  have f₃ := h₃ q e hq hq2 he heven hnine hmod hsq
  apply (((f₁.union f₂).union f₃).image
    (fun S : Finset ℕ => ∑ p ∈ S, (1+p).factorization 2)).subset
  intro a ha
  obtain ⟨hl,ha5,hqdiv,hsqa,hpair,S,hsize,hrange,hsp,hsa,hseq,hmax,heq⟩ := ha
  have hp : ∀ p ∈ S, p.Prime := fun p h => (hsp p h).1
  have h2S : 2 ∉ S := fun h => (hsp 2 h).2.1 rfl
  have hw : q ∉ S := fun h => (hsp q h).2.2 rfl
  have hc := charge hq hp heq 2
  have hu : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hh : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    omega
  rw [hu, vt q e hq hq2 (Or.inl heven),
    Nat.factorization_prod_apply (fun p _ => by omega)] at hc
  rw [if_pos rfl, if_neg (Ne.symm hq2), if_neg h2S] at hc
  refine ⟨S, ?_, by dsimp; omega⟩
  have common : ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a ∧
    5 ≤ a ∧ q ∣ 1 + 2 ^ a ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
    4 ≤ S.card ∧ S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
    (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ 1 + q ^ e < m ∧ m ∣ 1 + 2 ^ a) ∧
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
    2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) :=
    ⟨hl,ha5,hqdiv,hsqa,hpair,hsize,hrange,hsp,hsa,hseq,hmax,heq⟩
  have ht := charge hq hp heq 3
  have hb : (S.filter (fun p => p % 3 = 2)).card ≤
      (∏ p ∈ S, (1 + p)).factorization 3 := by
    simpa using vb S (fun _ => 1)
  rw [if_neg (by decide : (3 : ℕ) ≠ 2)] at ht
  by_cases h3 : q = 3
  · have ho := odd_of_three (h3 ▸ hqdiv : 3 ∣ 1 + 2^a)
    have h3S : 3 ∉ S := h3 ▸ hw
    rw [binary_three ho, if_pos h3.symm, if_neg h3S] at ht
    exact Or.inl (Or.inl ⟨h3, a, ho, by omega, common⟩)
  · rw [if_neg (Ne.symm h3)] at ht
    have hmax3 : (if 3 ∈ S then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
    rcases Nat.even_or_odd a with hev|ho
    · exact Or.inr ⟨h3,a,hev,by omega,common⟩
    · rw [binary_three ho] at ht
      have hm : 3 ∈ S := by
        by_contra hn
        rw [if_neg hn] at ht
        omega
      have hnd : ¬ 3 ∣ a := by
        intro hd
        have hpos := Nat.prime_three.factorization_pos_of_dvd (show a ≠ 0 by omega) hd
        omega
      exact Or.inl (Or.inr ⟨h3,a,ho,hm,hnd,by omega,common⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R3_H4_R1
