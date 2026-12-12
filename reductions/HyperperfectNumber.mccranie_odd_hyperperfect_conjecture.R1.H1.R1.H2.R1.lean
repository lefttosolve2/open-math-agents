import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H1_R1
import Mathlib

-- Credit: @billylubanski

/-
# Two explicit Euler-prime tests for the three-prime case

Remove the prime q of odd exponent c and write A=n/q^c, X=kσ(A),
D=(k+1)A-X. Then Dq^c+k=1+X(1+q+...+q^(c-1)). In particular D>0.
If c=1 this determines q immediately. Otherwise (q-1)D < X < qD,
so q is fixed by integer division. The positive remainder E=X-(q-1)D
satisfies E q^c=X+(k-1)(q-1). Thus c too is fixed by A and k.
Each input below concerns just a two-prime square and a bounded odd k.
-/

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H1_R1_H2_R1

open ArithmeticFunction HyperperfectNumber
open scoped ArithmeticFunction.sigma

/-- The candidate with Euler exponent one. -/
def H1 : Prop :=
  ∀ k A : ℕ, Odd k → 1 < k → A.primeFactors.card = 2 →
    (∀ p, Even (A.factorization p)) → (∀ p ∈ A.primeFactors, k < p) →
    let X := k * σ 1 A
    let D := (k+1)*A - X
    let q := (X+1-k)/D
    0 < D → D ∣ X+1-k → k < q → q.Prime → q % 4 = 1 → q ∣ A

/-- The higher exponent test uses only one floor quotient and one integer
logarithm. Even the exponent is reconstructed without a search. -/
def H2 : Prop :=
  ∀ k A : ℕ, Odd k → 1 < k → A.primeFactors.card = 2 →
    (∀ p, Even (A.factorization p)) → (∀ p ∈ A.primeFactors, k < p) →
    let X := k * σ 1 A
    let D := (k+1)*A - X
    let q := X/D+1
    let E := X-(q-1)*D
    let M := X+(k-1)*(q-1)
    let c := Nat.log q (M/E)
    0 < D → k < q → q.Prime → q % 4 = 1 → q ∣ X+1-k →
    0 < E → E*q^c = M → 5 ≤ c → c % 4 = 1 → q ∣ A

lemma base_eq {k n q : ℕ} (h : IsHyperperfect k n) (hq : q.Prime)
    (hn : n ≠ 0) :
    let c := n.factorization q
    let A := n/q^c
    let X := k * σ 1 A
    (k+1)*A*q^c + k = 1 + X * (q^c + ∑ i ∈ Finset.range c, q^i) := by
  intro c A X
  have hmul : q^c*A = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : Nat.Coprime (q^c) A := (Nat.coprime_ordCompl hq hn).pow_left _
  have he := OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1.general_eq h
  rw [← sigma_one_apply, ← hmul, isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow hq, geom_sum_succ'] at he
  unfold X
  nlinarith only [he]

lemma deficit {T X q c k : ℕ} (hc : 0 < c) (hx : k ≤ X)
    (h : T*q^c + k = 1 + X * (q^c + ∑ i ∈ Finset.range c, q^i)) :
    0 < T-X ∧ (T-X)*q^c + k = 1 + X * ∑ i ∈ Finset.range c, q^i := by
  have hs : 1 ≤ ∑ i ∈ Finset.range c, q^i := by
    simpa using Finset.single_le_sum (f := fun i => q^i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hc)
  have hx' := (Nat.mul_le_mul_left X hs)
  rw [mul_one] at hx'
  rw [mul_add] at h
  have hlt : X < T := by
    by_contra! hle
    have := Nat.mul_le_mul_right (q^c) hle
    omega
  exact ⟨by omega, by rw [Nat.sub_mul]; omega⟩

lemma higher {X D q c k : ℕ} (hc : 2 ≤ c) (hk : 1 < k)
    (hx : k ≤ X) (hq : 1 < q) (_hd : 0 < D)
    (h : D*q^c + k = 1 + X * ∑ i ∈ Finset.range c, q^i) :
    let E := X-(q-1)*D
    X/D+1 = q ∧ 0 < E ∧ E*q^c = X+(k-1)*(q-1) := by
  have geom : q * (∑ i ∈ Finset.range c, q^i) + 1 =
      q^c + ∑ i ∈ Finset.range c, q^i := by
    rw [← geom_sum_succ, geom_sum_succ']
  have heq : X*q^c = (q-1)*D*q^c + (X+(k-1)*(q-1)) := by
    zify [show 1 ≤ k by omega, show 1 ≤ q by omega] at geom h ⊢
    linear_combination (1-q)*h - X*geom
  have low : (q-1)*D < X := by
    by_contra! hle
    have := Nat.mul_le_mul_right (q^c) hle
    omega
  have up : X < q*D := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
    have hs : 1 ≤ ∑ i ∈ Finset.range b, q^i := by
      simpa using Finset.single_le_sum (f := fun i => q^i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < b by omega))
    have hx' := Nat.mul_le_mul_left X hs
    rw [mul_one] at hx'
    rw [geom_sum_succ', pow_succ', mul_add X, ← mul_assoc D, mul_comm D q] at h
    by_contra! hn
    have := Nat.mul_le_mul_right (q^b) hn
    omega
  intro E
  have hu : X < (q-1+1)*D := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  refine ⟨by rw [Nat.div_eq_of_lt_le low.le hu]; omega, Nat.sub_pos_of_lt low, ?_⟩
  unfold E
  rw [Nat.sub_mul]
  omega

theorem main : H1 → H2 →
    OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H1_R1.H2 := by
  intro one many k n hkodd hk hyp hlarge _hs heuler hlocal hcard
  obtain ⟨q,hq,hq4,hc4,heven⟩ := heuler
  let c := n.factorization q
  let A := n/q^c
  let X := k * σ 1 A
  let D := (k+1)*A-X
  change c % 4 = 1 at hc4
  have hc : 0 < c := by omega
  have hn : n ≠ 0 := by have := hyp.2.1; omega
  have hqn : q ∣ n := (hq.dvd_iff_one_le_factorization hn).mpr hc
  have hqA : ¬ q ∣ A := Nat.not_dvd_ordCompl hq hn
  have hfac : A.factorization = n.factorization.erase q := Nat.factorization_ordCompl n q
  have hA : A.primeFactors.card = 2 := by
    rw [← Nat.support_factorization, hfac, Finsupp.support_erase,
      Nat.support_factorization, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn⟩),
      hcard]
  have hsq : ∀ p, Even (A.factorization p) := by
    intro p
    rw [hfac]
    by_cases h : p = q
    · simp [h]
    rw [Finsupp.erase_ne h]
    exact heven p h
  have hl : ∀ p ∈ A.primeFactors, k < p := by
    intro p hp
    obtain ⟨hpp,hpa,_⟩ := Nat.mem_primeFactors.mp hp
    exact hlarge p hpp (hpa.trans (Nat.ordCompl_dvd n q))
  have hx : k ≤ X := by
    have hs : 1 ≤ σ 1 A := by
      rw [sigma_one_apply]
      have ha : A ≠ 0 := (Nat.ordCompl_pos q hn).ne'
      exact Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨one_dvd _,ha⟩)
    exact (mul_one k).symm.le.trans (Nat.mul_le_mul_left k hs)
  have hb : (k+1)*A*q^c + k = 1 + X * (q^c + ∑ i ∈ Finset.range c, q^i) :=
    base_eq hyp hq hn
  obtain ⟨hD,h⟩ := deficit hc hx hb
  change 0 < D at hD
  change D * q^c + k = 1 + X * ∑ i ∈ Finset.range c, q^i at h
  have hkq := hlarge q hq hqn
  apply hqA
  by_cases hc1 : c = 1
  · simp [hc1] at h
    have he : X+1-k = D*q := by omega
    have hdiv : D ∣ X+1-k := ⟨q,he⟩
    have hu : (X+1-k)/D = q := by rw [he, Nat.mul_div_cancel_left _ hD]
    have ho := one k A hkodd hk hA hsq hl
    change 0 < D → D ∣ X+1-k → k < (X+1-k)/D → ((X+1-k)/D).Prime →
      ((X+1-k)/D)%4 = 1 → (X+1-k)/D ∣ A at ho
    rw [hu] at ho
    exact ho hD hdiv hkq hq hq4
  · obtain ⟨hfloor,hE,hpower⟩ := higher (show 2 ≤ c by omega) hk hx hq.one_lt hD h
    let E := X-(q-1)*D
    let M := X+(k-1)*(q-1)
    have hlog : Nat.log q (M/E) = c := by
      have hm : M = E*q^c := hpower.symm
      rw [hm, Nat.mul_div_cancel_left _ hE, Nat.log_pow hq.one_lt]
    have hdvd : q ∣ X+1-k := by
      have he : X+1-k = 1+k*(σ 1 A - 1) := by
        rw [Nat.mul_sub, mul_one]
        change X+1-k = 1+(X-k)
        omega
      rw [he]
      exact hlocal q hq hqn
    have hm := many k A hkodd hk hA hsq hl
    dsimp only at hm
    unfold X D at hfloor
    rw [hfloor] at hm
    unfold M E D X at hlog
    rw [hlog] at hm
    exact hm hD hkq hq hq4 hdvd hE hpower (by omega) hc4

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H1_R1_H2_R1
