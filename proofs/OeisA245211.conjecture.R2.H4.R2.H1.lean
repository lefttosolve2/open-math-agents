import OMAReductions.R_OeisA245211_conjecture_R2_H4_R2

-- Step OeisA245211.conjecture.R2.H4.R2.H1: hypothesis H1 of reduction OeisA245211.conjecture.R2.H4.R2
-- Credit: @thehalvo
-- H1 := ∀ n : ℕ, 0 < n → n.primeFactors.card = 2 → ¬ Squarefree n → OeisA245211.a n ≠ n

/-
Write n = p^a q^b with p < q. The total divisor moment W on each prime power
is the leading term plus a tail R. The fixed point equation forces each prime
power to divide the opposite moment and gives a strict bound on each tail.

For b at least four, clearing the squared geometric denominator in each moment
leaves a positive remainder strictly smaller than n that must be divisible by n.
For b equal to two or three, parity suffices. For b equal to one, a sharper
tail estimate bounds a positive divisor of 2a + 3 from below.
-/

namespace TwinMoment

open Finset

def R (p a : ℕ) := ∑ j ∈ range a, p^j * (j+1)

def W (p a : ℕ) := R p (a+1)

def Fixed (p q a b : ℕ) : Prop :=
  W p a * W q b = ((a+1)*(b+1)+1) * (p^a*q^b)

variable {p q a b : ℕ}

lemma split (p a : ℕ) : R p (a+1) = (a+1)*p^a + R p a := by
  rw [R, R, sum_range_succ]
  ring

lemma decomp (p a : ℕ) : W p a = (a+1)*p^a + R p a := split p a

lemma tail_pos (p : ℕ) (ha : 1 ≤ a) : 0 < R p a := by
  have h := single_le_sum (f := fun j => p^j*(j+1)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr ha : 0 ∈ range a)
  change 1 ≤ R p a
  simpa [R] using h

lemma moment_pos (p a : ℕ) : 0 < W p a := tail_pos p (Nat.succ_pos a)

lemma coprime (p a : ℕ) : (p^a).Coprime (W p a) := by
  apply Nat.Coprime.pow_left
  unfold W R
  rw [sum_range_succ']
  simp only [pow_zero, zero_add, one_mul, pow_succ', mul_assoc, ← mul_sum]
  rw [add_comm, Nat.coprime_add_mul_left_right]
  exact Nat.coprime_one_right _

lemma Fixed.flip (h : Fixed p q a b) : Fixed q p b a := by
  unfold Fixed at *
  rw [mul_comm, h, mul_comm (a+1), mul_comm (p^a)]

lemma Fixed.cross (h : Fixed p q a b) : p^a ∣ W q b := by
  apply (coprime p a).dvd_of_dvd_mul_left
  rw [show W p a * W q b = _ from h]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma Fixed.balance (h : Fixed p q a b) :
    W p a * R q b + (b+1) * R p a * q^b = p^a*q^b := by
  unfold Fixed at h
  rw [decomp, decomp] at h
  rw [decomp]
  nlinarith only [h]

lemma Fixed.small_tail (h : Fixed p q a b) (hb : 1 ≤ b) :
    (b+1)*R p a < p^a := by
  suffices (b+1)*R p a*q^b < p^a*q^b from Nat.lt_of_mul_lt_mul_right this
  rw [← h.balance]
  exact Nat.lt_add_of_pos_left (Nat.mul_pos (moment_pos p a) (tail_pos q hb))

lemma Fixed.small (h : Fixed p q a b) (hb : 1 ≤ b) :
    W p a < (a+2)*p^a := by
  have ht := h.small_tail hb
  have hr := Nat.le_mul_of_pos_left (R p a) (Nat.succ_pos b)
  rw [decomp, show (a+2)*p^a = (a+1)*p^a + p^a by ring]
  exact Nat.add_lt_add_left (hr.trans_lt ht) _

lemma Fixed.large_prime (h : Fixed p q a b) (hp : 0 < p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (b+1)*a < p := by
  have hh : a*p^a ≤ R p a * p := by
    cases a with
    | zero => omega
    | succ k =>
      rw [split, pow_succ, add_mul _ (R p k), mul_assoc]
      exact Nat.le_add_right _ _
  exact Nat.lt_of_mul_lt_mul_right (calc
    (b+1)*a*p^a = (b+1)*(a*p^a) := mul_assoc _ _ _
    _ ≤ (b+1)*(R p a*p) := Nat.mul_le_mul_left _ hh
    _ = (b+1)*R p a*p := (mul_assoc _ _ _).symm
    _ < p^a*p := Nat.mul_lt_mul_of_pos_right (h.small_tail hb) hp
    _ = p*p^a := mul_comm _ _)

lemma Fixed.ordered (h : Fixed p q a b) (hp : 0 < p) (ho : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : b ≤ a := by
  by_contra! hn
  have hpa := h.large_prime hp ha hb
  have hpa' : a+2 ≤ p := by nlinarith
  exact (h.small hb).not_ge (calc
    (a+2)*p^a ≤ p*p^a := Nat.mul_le_mul_right _ hpa'
    _ = p^(a+1) := (pow_succ' _ _).symm
    _ ≤ q^(a+1) := Nat.pow_le_pow_left ho.le _
    _ ≤ q^b := Nat.pow_le_pow_right (hp.trans ho) hn
    _ ≤ W p a := Nat.le_of_dvd (moment_pos p a) h.flip.cross)

lemma closed (p a : ℕ) (hp : 0 < p) :
    (p-1)^2 * W p a + p^(a+1)*(a+2) = p^(a+2)*(a+1)+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.succ_sub_one]
  induction a with
  | zero => simp [W, R]; ring
  | succ a ih =>
    rw [show W (k+1) (a+1) = (a+2)*(k+1)^(a+1) + W (k+1) a from decomp _ _]
    simp only [pow_succ] at ih ⊢
    nlinarith only [ih]

def coeff (p a : ℕ) := (a+1)*p^2 - (a+2)*p

lemma closed' (p a : ℕ) (hp : 2 ≤ p) :
    (p-1)^2 * W p a = coeff p a * p^a + 1 := by
  have h := closed p a (by omega)
  have h1 : a+2 ≤ (a+1)*p := by nlinarith
  have h2 : coeff p a + (a+2)*p = (a+1)*p^2 :=
    Nat.sub_add_cancel (by rw [pow_two, ← mul_assoc]; exact Nat.mul_le_mul_right _ h1)
  simp only [pow_succ] at h
  nlinarith only [h, congrArg (fun z => z * p^a) h2]

lemma Fixed.remainder (h : Fixed p q a b) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    p^a * q^b ≤ coeff p a * p^a + coeff q b * q^b + 1 := by
  have hdiv : p^a*q^b ∣ ((p-1)^2 * W p a) * ((q-1)^2 * W q b) := by
    rw [mul_mul_mul_comm, show W p a * W q b = _ from h]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [closed' _ _ hp, closed' _ _ hq,
    show (coeff p a*p^a+1)*(coeff q b*q^b+1) =
    coeff p a*coeff q b*(p^a*q^b)+(coeff p a*p^a+coeff q b*q^b+1) by ring] at hdiv
  exact Nat.le_of_dvd (Nat.succ_pos _)
    ((Nat.dvd_add_right (Nat.dvd_mul_left (p^a*q^b) (coeff p a*coeff q b))).mp hdiv)

lemma Fixed.high (h : Fixed p q a b) (hp : 2 ≤ p) (ho : p < q)
    (ha : b ≤ a) (hb : 4 ≤ b) : False := by
  have hpa := h.large_prime (by omega) (by omega) (by omega)
  have hqa : a+2 ≤ q := by nlinarith
  have hqb : b+2 ≤ q := by omega
  have h1 : coeff p a ≤ (a+1)*q^2 :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ho.le 2))
  have h2 : coeff q b ≤ (b+1)*q^2 := Nat.sub_le _ _
  have h3 : q^b ≤ (a+2)*p^a :=
    (Nat.le_of_dvd (moment_pos p a) h.flip.cross).trans (h.small (by omega)).le
  have h4 : 1 < q^2*p^a :=
    (show 1 < q^2 by nlinarith).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  apply (h.remainder hp (by omega)).not_gt
  calc
    coeff p a*p^a+coeff q b*q^b+1
        < (a+1)*q^2*p^a+(b+1)*q^2*((a+2)*p^a)+q^2*p^a :=
      Nat.add_lt_add_of_le_of_lt
        (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul h2 h3)) h4
    _ = ((a+2)*(b+2))*q^2*p^a := by ring
    _ ≤ (q*q)*q^2*p^a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hqa hqb))
    _ = p^a*q^4 := by ring
    _ ≤ p^a*q^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)

lemma scaled {c : ℕ} (h : c*a < p) : c*R p a + 1 ≤ p^a := by
  induction a with
  | zero => simp [R]
  | succ k ih =>
    have hk := ih (by nlinarith)
    rw [split]
    calc
      c*((k+1)*p^k+R p k)+1 = c*(k+1)*p^k+(c*R p k+1) := by ring
      _ ≤ c*(k+1)*p^k+p^k := Nat.add_le_add_left hk _
      _ = (c*(k+1)+1)*p^k := by ring
      _ ≤ p*p^k := Nat.mul_le_mul_right _ h
      _ = p^(k+1) := (pow_succ' _ _).symm

lemma sharp {c : ℕ} (ha : 2 ≤ a) (h : c*a < p) :
    c*R p a + c*p^(a-2) < p^a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' ha
  have h1 := scaled (p := p) (c := c) (a := k) (by nlinarith)
  have h2 := Nat.mul_le_mul_right (p^k) (show c*(k+2)+1 ≤ p from h)
  have h3 := Nat.mul_le_mul_right (p^(k+1)) (show c*(k+2)+1 ≤ p from h)
  rw [split, split, Nat.add_sub_cancel]
  simp only [pow_succ] at h2 h3 ⊢
  nlinarith only [h1,h2,h3]

def gap (p a b : ℕ) := p^a - (b+1)*R p a

lemma Fixed.gap_add (h : Fixed p q a b) (hb : 1 ≤ b) :
    gap p a b + (b+1)*R p a = p^a := Nat.sub_add_cancel (h.small_tail hb).le

lemma Fixed.gap_eq (h : Fixed p q a b) (hb : 1 ≤ b) :
    gap p a b*q^b = W p a * R q b := by
  have h1 := congrArg (fun z => z * q^b) (h.gap_add hb)
  nlinarith only [h1,h.balance]

lemma Fixed.gap_large (h : Fixed p q a b) (hp : 0 < p) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (b+1)*p^(a-2) < gap p a b := by
  have h1 := sharp ha (h.large_prime hp (by omega) hb)
  have h2 := h.gap_add hb
  omega

lemma tail_two (q : ℕ) : R q 2 = 2*q+1 := by
  simp [R, Finset.sum_range_succ, mul_comm, add_comm]

lemma Fixed.low_one (h : Fixed p q a 1) (hp : 0 < p) (ha : 2 ≤ a) : False := by
  have hpa : 2*a < p := h.large_prime hp (by omega) le_rfl
  have hgap : 2*p^(a-2) < gap p a 1 := h.gap_large hp ha le_rfl
  have he := h.gap_eq le_rfl
  rw [pow_one, show R q 1 = 1 by simp [R], mul_one] at he
  obtain ⟨d, hd⟩ := h.cross
  change R q 2 = p^a*d at hd
  rw [tail_two] at hd
  have hdvd : gap p a 1 ∣ 2*a+3 := by
    refine ⟨d, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p^a by positivity)
    rw [decomp] at he
    nlinarith only [he, h.gap_add le_rfl, congrArg (fun z => gap p a 1*z) hd]
  have hle := Nat.le_of_dvd (by omega) hdvd
  have ha2 : a = 2 := by
    by_contra hne
    have hpow : p ≤ p^(a-2) := by
      simpa using Nat.pow_le_pow_right hp (show 1 ≤ a-2 by omega)
    omega
  subst a
  have hg := h.gap_add le_rfl
  rw [tail_two] at hg
  have h5 : p = 5 := by
    by_contra hne
    have h6 : 6 ≤ p := by omega
    nlinarith
  subst p
  exact (by decide : ¬ 3 ∣ 7) (by convert hdvd using 1; norm_num [gap, tail_two])

lemma twice_moment (hp : Odd p) (a : ℕ) :
    ∃ r : ℕ, 2*W p a = 4*r+(a+1)*(a+2) := by
  induction a with
  | zero => exact ⟨0, by simp [W, R]⟩
  | succ a ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨z,hz⟩ := hp.pow (n := a+1)
    refine ⟨r+(a+2)*z, ?_⟩
    rw [show W p (a+1) = (a+2)*p^(a+1)+W p a from decomp _ _, hz]
    nlinarith only [hr]

lemma Fixed.low_two (h : Fixed p q a 2) (hp : p.Prime) (hq : q.Prime)
    (ho : p < q) (ha : 2 ≤ a) : False := by
  have hpa : 3*a < p := h.large_prime hp.pos (by omega) (by decide)
  have hpo := hp.odd_of_ne_two (by omega)
  have hqo := hq.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := (hpo.pow (n := a)).mul (hqo.pow (n := 2))
  obtain ⟨v,hv⟩ : ∃ v : ℕ, W q 2 = 4*v+2 := by
    obtain ⟨k,hk⟩ := hqo
    refine ⟨3*k^2+4*k+1, ?_⟩
    rw [decomp, tail_two, hk]
    ring
  unfold Fixed at h
  rw [hu,hv] at h
  have he : Even a := by
    rw [Nat.even_iff]
    ring_nf at h
    omega
  obtain ⟨r,hr⟩ := twice_moment hpo a
  obtain ⟨k,rfl⟩ := he
  rw [mul_add, mul_comm _ 2, hr] at h
  ring_nf at h
  omega

lemma Fixed.low_three (h : Fixed p q a 3) (hp : p.Prime) (hq : q.Prime)
    (ho : p < q) (ha : 2 ≤ a) : False := by
  have hpa : 4*a < p := h.large_prime hp.pos (by omega) (by decide)
  have hpo := hp.odd_of_ne_two (by omega)
  have hqo := hq.odd_of_ne_two (by omega)
  have hw : Even (W q 3) := by
    rw [decomp, split, tail_two]
    obtain ⟨k,hk⟩ := hqo
    refine ⟨2*q^3 + q + 6*k^2 + 6*k + 2, ?_⟩
    rw [hk]
    ring
  have hc : Odd ((a+1)*(3+1)+1) := ⟨2*(a+1), by ring⟩
  have hodd := hc.mul ((hpo.pow (n := a)).mul (hqo.pow (n := 3)))
  apply Nat.not_even_iff_odd.mpr hodd
  rw [← show W p a * W q 3 = _ from h]
  exact hw.mul_left _

lemma exclude (hp : p.Prime) (hq : q.Prime) (ho : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hns : ¬ Squarefree (p^a*q^b)) (h : Fixed p q a b) : False := by
  have hba := h.ordered hp.pos ho ha hb
  have ha2 : 2 ≤ a := by
    by_contra! ha2
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    apply hns
    rw [ha1,hb1,pow_one,pow_one]
    exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr ho.ne)).mpr
      ⟨hp.prime.squarefree, hq.prime.squarefree⟩
  rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b by omega) with rfl | rfl | rfl | hb4
  · exact h.low_one hp.pos ha2
  · exact h.low_two hp hq ho ha2
  · exact h.low_three hp hq ho ha2
  · exact h.high hp.two_le ho hba hb4

lemma two_factors {n : ℕ} (hc : n.primeFactors.card = 2) :
    ∃ p q, p < q ∧ n.primeFactors = {p,q} := by
  obtain ⟨p,q,hne,hs⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p,q,h,hs⟩
  · exact ⟨q,p,h,hs.trans (Finset.pair_comm p q)⟩

end TwinMoment

open TwinMoment Finset OMA.R_OeisA245211_conjecture_R2_H4_R2

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H4_R2.H1 := by
  intro n hn hc hns h
  obtain ⟨p,q,ho,hs⟩ := two_factors hc
  have hpm : p ∈ n.primeFactors := by simp [hs]
  have hqm : q ∈ n.primeFactors := by simp [hs]
  have ha : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpm)
  have hb : 1 ≤ n.factorization q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqm)
  have hn' := Nat.prod_primeFactors_pow_factorization hn.ne'
  have ht := card_divisors_prod hn.ne'
  have hw := prod_formula hn.ne'
  rw [hs, prod_pair ho.ne] at hn' ht hw
  rw [sum_all_eq n hn, h, ht] at hw
  apply exclude (Nat.prime_of_mem_primeFactors hpm) (Nat.prime_of_mem_primeFactors hqm) ho ha hb
  · rwa [← hn']
  unfold Fixed W R
  rw [← hw, ← hn']
  ring
