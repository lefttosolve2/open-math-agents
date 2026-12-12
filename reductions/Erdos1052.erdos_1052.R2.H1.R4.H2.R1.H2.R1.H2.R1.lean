import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1
import Mathlib

/-! Bound the odd quotient product through its receiving primes and their local valuations. -/

-- Source: reductions/Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.lean
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2

private lemma quotient_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (R : Finset ℕ) (sub : R ⊆ n.primeFactors) (three : 3 ∈ R)
    (odd : ∀ q ∈ R, Odd (n.factorization q))
    (hv : (∏ q ∈ R, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R, (1 + q).factorization 2) :
    let Q := ∏ q ∈ R, ((1 + q ^ n.factorization q) / (1 + q))
    2 * Q ∣ n ∧ Q.factorization 2 = 0 := by
  let Q := ∏ q ∈ R, ((1 + q ^ n.factorization q) / (1 + q))
  let D := ∏ q ∈ R, (1 + q)
  have hprod : D * Q = ∏ q ∈ R, (1 + q ^ n.factorization q) := by
    unfold D Q
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro q hq
    apply Nat.mul_div_cancel'
    simpa only [one_pow] using (odd q hq).nat_add_dvd_pow_add_pow 1 q
  have hbal : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n := by
    rw [← sum_udiv_eq_prod hn.2.ne']
    exact (sum_udiv_of_isUnitaryPerfect hn).2
  have htotal : D * Q ∣ 2 * n := by
    rw [hprod, ← hbal]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  have hfour : 4 ∣ D := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q) three
  have hd : 2 * Q ∣ n := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ))
    rw [← mul_assoc]
    exact (Nat.mul_dvd_mul hfour (dvd_refl Q)).trans htotal
  have hQ : Q ≠ 0 := (Nat.pos_of_dvd_of_pos ((dvd_mul_left Q 2).trans hd) hn.2).ne'
  have hD : D ≠ 0 := by
    have h : 0 < D := Finset.prod_pos fun q _ => by omega
    exact h.ne'
  have hsum : D.factorization 2 = ∑ q ∈ R, (1 + q).factorization 2 :=
    Nat.factorization_prod_apply (g := fun q : ℕ => 1 + q) (fun q _ => by omega)
  rw [← hprod, Nat.factorization_mul hD hQ, Finsupp.add_apply, hsum] at hv
  exact ⟨hd, by change Q.factorization 2 = 0; omega⟩

/-- Only finitely many odd primes of n divide any individual quotient. -/
def H1 : Prop :=
  ∃ F : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    ∀ p ∈ n.primeFactors, p ≠ 2 →
      (∃ q ∈ R_odd, p ∣ (1 + q ^ n.factorization q) / (1 + q)) → p ∈ F

/-- The valuation bound may depend on the receiving prime. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    p ∈ n.primeFactors → p ≠ 2 →
    (∏ q ∈ R_odd, ((1 + q ^ n.factorization q) / (1 + q))).factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1.H2 := by
  rintro ⟨F, hF⟩ localBound
  unfold H2 at localBound
  choose E hE using localBound
  refine ⟨∏ p ∈ F, (p + 1) ^ E p, ?_⟩
  intro n hn S R c hs hthree htwo hd hv ha
  let f := fun q : ℕ => (1 + q ^ n.factorization q) / (1 + q)
  let Q := ∏ q ∈ R, f q
  have sub : R ⊆ n.primeFactors := fun _ h => (Finset.mem_filter.mp h).1
  have odd : ∀ q ∈ R, Odd (n.factorization q) := fun _ h => (Finset.mem_filter.mp h).2.2.2
  obtain ⟨hdvd, hzero⟩ := quotient_data hn R sub hthree odd hv
  change Q.factorization 2 = 0 at hzero
  have hQ : Q ∣ n := (dvd_mul_left Q 2).trans hdvd
  have hpos := Nat.pos_of_dvd_of_pos hQ hn.2
  have inc : Q.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hQ hn.2.ne'
  have ne (p : ℕ) (hp : p ∈ Q.primeFactors) : p ≠ 2 := by
    rintro rfl
    have he := Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hsub : Q.primeFactors ⊆ F := by
    intro p hp
    apply hF n hn hs hthree htwo hd hv ha p (inc hp) (ne p hp)
    exact ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff (S := R) f).mp
      (Nat.dvd_of_mem_primeFactors hp)
  change Q ≤ _
  calc
    Q = ∏ p ∈ Q.primeFactors, p ^ Q.factorization p := (prod_primeFactors_pow_self hpos.ne').symm
    _ ≤ ∏ p ∈ Q.primeFactors, (p + 1) ^ E p := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos p) (hE p n hn hs hthree htwo hd hv ha (inc hp) (ne p hp)))
    _ ≤ ∏ p ∈ F, (p + 1) ^ E p := by
      rw [← Finset.prod_sdiff hsub]
      exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun p _ => by positivity)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1
