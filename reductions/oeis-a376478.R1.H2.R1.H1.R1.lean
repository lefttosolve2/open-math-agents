import OMAReductions.R_oeis_a376478_R1_H2_R1

/-!
For three distinct prime factors, upper bounds for the geometric divisor sums
force the two least prime factors to be 5 and 7, and the third to be at most 31.
Credit: @Tina-Sprant
-/

namespace OMA.R_oeis_a376478_R1_H2_R1_H1_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ r ∈ ({11, 13, 17, 19, 23, 29, 31} : Finset ℕ),
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      2 * σ 1 (5^a * 7^b * r^c) + 1 ≠ 3 * (5^a * 7^b * r^c)

def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → ¬ 3 ∣ m → 4 ≤ m.primeFactors.card →
    2 * σ 1 m + 1 ≠ 3*m

private theorem ordered_three {s : Finset ℕ} (hs : s.card = 3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ s = {p,q,r} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hs
  have perm : ∀ a b c : ℕ, ({a,b,c} : Finset ℕ) = {a,c,b} ∧
      ({a,b,c} : Finset ℕ) = {b,a,c} ∧ ({a,b,c} : Finset ℕ) = {b,c,a} ∧
      ({a,b,c} : Finset ℕ) = {c,a,b} ∧ ({a,b,c} : Finset ℕ) = {c,b,a} := by
    intros
    repeat' constructor
    all_goals ext t; simp only [mem_insert,mem_singleton]; tauto
  obtain ⟨s1,s2,s3,s4,s5⟩ := perm x y z
  rcases lt_or_gt_of_ne hxy with h | h
  · rcases lt_or_gt_of_ne hyz with j | j
    · exact ⟨x,y,z,h,j,rfl⟩
    · rcases lt_or_gt_of_ne hxz with k | k
      · exact ⟨x,z,y,k,j,s1⟩
      · exact ⟨z,x,y,k,h,s4⟩
  · rcases lt_or_gt_of_ne hxz with j | j
    · exact ⟨y,x,z,h,j,s2⟩
    · rcases lt_or_gt_of_ne hyz with k | k
      · exact ⟨y,z,x,k,j,s3⟩
      · exact ⟨z,y,x,k,h,s5⟩

theorem sigma_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^(e+1)) = p * σ 1 (p^e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  simp [pow_succ, Finset.mul_sum, mul_comm]

private theorem sigma_bound {p : ℕ} (hp : p.Prime) (e t : ℕ) (ht : t < p) :
    t * σ 1 (p^e) < (t+1)*p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sigma_succ hp, pow_succ]
    have h := Nat.mul_le_mul_right p (show t * σ 1 (p^e) + 1 ≤ (t+1)*p^e by omega)
    nlinarith

theorem sigma_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (a b c : ℕ) :
    σ 1 (p^a*q^b*r^c) = σ 1 (p^a)*σ 1 (q^b)*σ 1 (r^c) := by
  have h1 := ((Nat.coprime_primes hp hq).mpr pq.ne).pow a b
  have h2 := ((Nat.coprime_primes hp hr).mpr (lt_trans pq qr).ne).pow a c
  have h3 := ((Nat.coprime_primes hq hr).mpr qr.ne).pow b c
  rw [isMultiplicative_sigma.map_mul_of_coprime (h2.mul_left h3),
    isMultiplicative_sigma.map_mul_of_coprime h1]

private theorem classification {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lo : 5 ≤ p) (pq : p < q) (qr : q < r) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (eqn : 2 * σ 1 (p^a*q^b*r^c) + 1 = 3 * (p^a*q^b*r^c)) :
    p = 5 ∧ q = 7 ∧ r ∈ ({11,13,17,19,23,29,31} : Finset ℕ) := by
  have prodBound (i j k : ℕ) (hi : i < p) (hj : j < q) (hk : k < r) :
      (i*j*k) * (σ 1 (p^a*q^b*r^c)) ≤ ((i+1)*(j+1)*(k+1)) * (p^a*q^b*r^c) := by
    rw [sigma_three hp hq hr pq qr]
    have h := Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound hp a i hi).le
      (sigma_bound hq b j hj).le) (sigma_bound hr c k hk).le
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  have big : p*q*r ≤ p^a*q^b*r^c :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) (Nat.le_self_pow hb.ne' _))
      (Nat.le_self_pow hc.ne' _)
  have hpo := hp.eq_two_or_odd
  have hqo := hq.eq_two_or_odd
  have hro := hr.eq_two_or_odd
  have hp5 : p = 5 := by
    by_contra h
    have h7 : 7 ≤ p := by omega
    have h9 : 9 ≤ q := by omega
    have h11 : 11 ≤ r := by omega
    have hmin := Nat.mul_le_mul (Nat.mul_le_mul h7 h9) h11
    have hu := prodBound 6 8 10 (by omega) (by omega) (by omega)
    norm_num at hu hmin
    omega
  subst p
  have hq7 : q = 7 := by
    by_contra h
    have h9 : q ≠ 9 := by rintro rfl; norm_num at hq
    have h11 : 11 ≤ q := by omega
    have h13 : 13 ≤ r := by omega
    have hmin := Nat.mul_le_mul (Nat.mul_le_mul (le_refl 5) h11) h13
    have hu := prodBound 4 10 12 (by omega) (by omega) (by omega)
    norm_num at hu hmin
    omega
  subst q
  have hr37 : r < 37 := by
    by_contra! h
    have hmin := Nat.mul_le_mul (le_refl (5*7)) h
    have hu := prodBound 4 6 36 (by omega) (by omega) (by omega)
    norm_num at hu hmin
    omega
  refine ⟨rfl,rfl,?_⟩
  interval_cases r <;> norm_num at *

theorem main : H1 → H2 → OMA.R_oeis_a376478_R1_H2_R1.H1 := by
  intro small large m hm odd h3 hc eqn
  by_cases many : 4 ≤ m.primeFactors.card
  · exact large m hm odd h3 many eqn
  obtain ⟨p,q,r,hpq,hqr,hs⟩ := ordered_three (by omega : m.primeFactors.card = 3)
  have hp : p ∈ m.primeFactors := by simp [hs]
  have hq : q ∈ m.primeFactors := by simp [hs]
  have hr : r ∈ m.primeFactors := by simp [hs]
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have rp := Nat.prime_of_mem_primeFactors hr
  have lo : 5 ≤ p := by
    have d := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat d
    have h3' : p ≠ 3 := by rintro rfl; exact h3 d
    have := pp.eq_two_or_odd
    have := pp.two_le
    omega
  have facts := Nat.prod_primeFactors_pow_factorization (show m ≠ 0 by omega)
  rw [hs, prod_insert (by simp [hpq.ne,(lt_trans hpq hqr).ne]),
    prod_insert (by simpa using hqr.ne),prod_singleton] at facts
  rw [← mul_assoc] at facts
  have hA := pp.factorization_pos_of_dvd (show m ≠ 0 by omega) (Nat.dvd_of_mem_primeFactors hp)
  have hB := qp.factorization_pos_of_dvd (show m ≠ 0 by omega) (Nat.dvd_of_mem_primeFactors hq)
  have hC := rp.factorization_pos_of_dvd (show m ≠ 0 by omega) (Nat.dvd_of_mem_primeFactors hr)
  have eqn' := eqn
  rw [facts] at eqn'
  obtain ⟨rfl,rfl,mem⟩ := classification pp qp rp lo hpq hqr hA hB hC eqn'
  exact small r mem _ _ _ hA hB hC eqn'

end OMA.R_oeis_a376478_R1_H2_R1_H1_R1
