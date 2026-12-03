import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1
import Mathlib

-- Credit: @4399-png
-- A three-prime counterexample has a square cofactor M with two prime factors.
-- For fixed M and k, division determines the distinguished prime and, in the
-- higher-power case, determines its exponent as well.

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H1_R2

open HyperperfectNumber ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma
open OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1 (hyp_eq)

/-- Exclude a prime completion of exponent one by a single exact division. -/
def H1 : Prop :=
  ∀ k M : ℕ, Odd k → 1 < k → IsSquare M → M.primeFactors.card = 2 →
    (∀ p ∈ M.primeFactors, k < p) →
    let S := k * σ 1 M
    let D := (k + 1) * M - S
    let B := S + 1 - k
    let q := B / D
    ¬ (0 < D ∧ D ∣ B ∧ q.Prime ∧ q % 4 = 1 ∧ k < q ∧ M.Coprime q)

/-- For every higher exponent there is a single candidate base and exponent. -/
def H2 : Prop :=
  ∀ k M : ℕ, Odd k → 1 < k → IsSquare M → M.primeFactors.card = 2 →
    (∀ p ∈ M.primeFactors, k < p) →
    let S := k * σ 1 M
    let D := (k + 1) * M - S
    let q := S / D + 1
    let w := S % D
    let T := S + (k - 1) * (q - 1)
    let e := Nat.log q (T / w)
    ¬ (0 < D ∧ 0 < w ∧ q.Prime ∧ q % 4 = 1 ∧ k < q ∧ M.Coprime q ∧
       5 ≤ e ∧ e % 4 = 1 ∧ q ^ e * w = T)

lemma completion_equation {k M q e : ℕ} (hk : 1 < k) (hM : 0 < M)
    (hq : q.Prime) (he : 0 < e) (hc : M.Coprime q) (h : IsHyperperfect k (M * q ^ e)) :
    let S := k * σ 1 M
    let D := (k + 1) * M - S
    0 < D ∧ D * q ^ e + (k - 1) = S * ∑ i ∈ range e, q ^ i := by
  intro S D
  have hs : k ≤ S := Nat.le_mul_of_pos_right _ (sigma_pos 1 _ hM.ne')
  have hmaster : (k + 1) * (M * q ^ e) + k = k * σ 1 (M * q ^ e) + 1 := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    linear_combination hyp_eq h
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e),
    sigma_one_apply_prime_pow hq, sum_range_succ] at hmaster
  have hmaster' : ((k + 1) * M) * q ^ e + k =
      S * (∑ i ∈ range e, q ^ i) + S * q ^ e + 1 := by
    simpa only [S, mul_add, mul_assoc] using hmaster
  have hsum : 1 ≤ ∑ i ∈ range e, q ^ i := by
    simpa using (single_le_sum (f := fun i : ℕ => q ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr he) : q ^ 0 ≤ ∑ i ∈ range e, q ^ i)
  have hkSum := hs.trans (Nat.le_mul_of_pos_right S hsum)
  have hlt : S < (k + 1) * M := by
    by_contra! bad
    have := Nat.mul_le_mul_right (q ^ e) bad
    omega
  have hD : D + S = (k + 1) * M := Nat.sub_add_cancel hlt.le
  refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
  rw [← hD, add_mul] at hmaster'
  omega

/-- The geometric sum puts S/D strictly between q-1 and q when e ≥ 2. -/
lemma higher_completion {S D k q e : ℕ} (hD : 0 < D) (hk : 1 < k) (hS : k ≤ S)
    (hq : 1 < q) (he : 2 ≤ e)
    (eqn : D * q ^ e + (k - 1) = S * ∑ i ∈ range e, q ^ i) :
    S / D + 1 = q ∧ 0 < S % D ∧ q ^ e * (S % D) = S + (k - 1) * (q - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  have g := geom_sum_mul_add t e
  have balance : S * (t + 1) ^ e =
      (D * t) * (t + 1) ^ e + (k - 1) * t + S := by
    nlinarith only [congrArg (fun x : ℕ => x * t) eqn,
      congrArg (fun x : ℕ => S * x) g]
  have below : D * t < S := by
    by_contra! bad
    have := Nat.mul_le_mul_right ((t + 1) ^ e) bad
    omega
  have above : S < D * (t + 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 2 := ⟨e - 2, by omega⟩
    have hprev : 1 ≤ ∑ i ∈ range (j + 1), (t + 1) ^ i := by
      simpa using (single_le_sum (f := fun i : ℕ => (t + 1) ^ i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ j)) :
        (t + 1) ^ 0 ≤ ∑ i ∈ range (j + 1), (t + 1) ^ i)
    have large := hS.trans (Nat.le_mul_of_pos_right S hprev)
    rw [sum_range_succ, mul_add, pow_succ (t + 1) (j + 1)] at eqn
    by_contra! bad
    have bad' := Nat.mul_le_mul_right ((t + 1) ^ (j + 1)) bad
    nlinarith only [bad', eqn, large, Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have lower : t ≤ S / D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using below.le)
  have upper : S / D < t + 1 := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using above)
  have quotient : S / D = t := by omega
  have rem := Nat.mod_add_div S D
  rw [quotient] at rem
  refine ⟨by omega, by omega, ?_⟩
  simp only [Nat.add_sub_cancel]
  nlinarith only [balance, congrArg (fun x : ℕ => x * (t + 1) ^ e) rem]

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1.H1 := by
  intro first higher k n odd hk hn rough _ euler three
  obtain ⟨q, hq, qmod, emod, evenRest⟩ := euler
  let e := n.factorization q
  let M := n / q ^ e
  have hn0 : n ≠ 0 := by have := hn.2.1; omega
  have he : 0 < e := by dsimp [e]; omega
  have hM : 0 < M := Nat.ordCompl_pos q hn0
  have hc : M.Coprime q := (Nat.coprime_ordCompl hq hn0).symm
  have fact : M * q ^ e = n := by
    exact Nat.div_mul_cancel (Nat.ordProj_dvd n q)
  have qmem : q ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact he.ne'
  have hpf : M.primeFactors = n.primeFactors.erase q := by
    rw [← Nat.support_factorization, ← Nat.support_factorization,
      Nat.factorization_ordCompl n q, Finsupp.support_erase]
  have two : M.primeFactors.card = 2 := by
    rw [hpf, card_erase_of_mem qmem, three]
  have sq : IsSquare M := by
    apply Nat.isSquare_iff_even_factorization.mpr
    intro p _
    change Even ((n / q ^ n.factorization q).factorization p)
    rw [Nat.factorization_ordCompl n q]
    by_cases same : p = q
    · subst p; simp
    · rw [Finsupp.erase_ne same]; exact evenRest p same
  have roughM : ∀ p ∈ M.primeFactors, k < p := by
    intro p hp
    rw [hpf] at hp
    have hpn := mem_of_mem_erase hp
    exact rough p (Nat.prime_of_mem_primeFactors hpn) (Nat.dvd_of_mem_primeFactors hpn)
  have kq := rough q hq (Nat.dvd_of_mem_primeFactors qmem)
  let S := k * σ 1 M
  let D := (k + 1) * M - S
  have hS : k ≤ S := Nat.le_mul_of_pos_right _ (sigma_pos 1 _ hM.ne')
  obtain ⟨hD, eqn⟩ := completion_equation hk hM hq he hc (fact ▸ hn)
  change 0 < D at hD
  change D * q ^ e + (k - 1) = S * ∑ i ∈ range e, q ^ i at eqn
  by_cases one : e = 1
  · rw [one] at eqn
    simp only [pow_one, sum_range_one, pow_zero, mul_one] at eqn
    have b : S + 1 - k = D * q := by omega
    have candidate : (S + 1 - k) / D = q := by rw [b, Nat.mul_div_cancel_left _ hD]
    have test := first k M odd hk sq two roughM
    change ¬ (_ ∧ _ ∧ ((S + 1 - k) / D).Prime ∧ _ ∧ _ ∧ _) at test
    rw [candidate] at test
    exact test ⟨hD, ⟨q, b⟩, hq, qmod, kq, hc⟩
  · obtain ⟨candidate, hw, power⟩ := higher_completion hD hk hS hq.one_lt (by omega) eqn
    let T := S + (k - 1) * (q - 1)
    have divpower : T / (S % D) = q ^ e := by
      change (S + (k - 1) * (q - 1)) / (S % D) = _
      rw [← power, Nat.mul_div_cancel _ hw]
    have exponent : Nat.log q (T / (S % D)) = e := by rw [divpower, Nat.log_pow hq.one_lt]
    have test := higher k M odd hk sq two roughM
    change ¬ (0 < D ∧ 0 < S % D ∧ (S / D + 1).Prime ∧ _) at test
    rw [candidate] at test
    change ¬ (0 < D ∧ 0 < S % D ∧ q.Prime ∧ q % 4 = 1 ∧ k < q ∧ M.Coprime q ∧
      5 ≤ Nat.log q (T / (S % D)) ∧ Nat.log q (T / (S % D)) % 4 = 1 ∧
      q ^ Nat.log q (T / (S % D)) * (S % D) = T) at test
    rw [exponent] at test
    change e % 4 = 1 at emod
    exact test ⟨hD, hw, hq, qmod, kq, hc, by omega, emod, power⟩

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H1_R2
