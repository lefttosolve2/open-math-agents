import OMAReductions.R_OeisA17666_conjecture_R1_H1_R2
import Mathlib

-- Reduction OeisA17666.conjecture.R1.H1.R2.H2.R1
-- Credit: @neurofoo
-- Source: https://oeis.org/A017666
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181104
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA17666.conjecture.R1.H1.R1.H2.R1.H2.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a067730.R1.lean (via LTS Wiki)

/-!
# A prime power accounting for the special prime

Put d = 2m² − σ(m²), p = σ(m²)/d. Pick a full prime power Q = q^e
in m² whose divisor sum is divisible by p. Write m² = Q M, S = σ(M),
and σ(Q) = p h. Then d = h S, h is odd and (σ(Q)+h) S = 2 Q M.

Multiplying the last identity by q−1 gives Q ∣ ((q−1)h−1) S.
If q divides the coefficient then q divides h+1. For h+1 ≥ 3q
the coefficient is at most h²/3. The remaining multiple is 2q
because h is odd. Then the coefficient is q(2q−3), so Q divides
qS unless q=3. The latter would require h=5, impossible modulo 20.
If q does not divide the coefficient then Q divides the odd number S.

Thus either 3m² ≤ d², or σ(M) = Q and σ(Q) = p = 2M−1.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H1_R2_H2_R1

open ArithmeticFunction
open scoped BigOperators ArithmeticFunction.sigma

lemma prime_in_product {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) (T : Finset ℕ)
    (h : p ∣ ∏ q ∈ T, f q) : ∃ q ∈ T, p ∣ f q := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact (hp.ne_one (Nat.eq_one_of_dvd_one h)).elim
  | @insert q U hq ih =>
    rw [Finset.prod_insert hq] at h
    rcases hp.dvd_mul.mp h with he | he
    · exact ⟨q, Finset.mem_insert_self _ _, he⟩
    · obtain ⟨r, hr, hd⟩ := ih he
      exact ⟨r, Finset.mem_insert_of_mem hr, hd⟩

set_option maxHeartbeats 500000 in
lemma component {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (hd : p ∣ σ 1 N) :
    ∃ q e M : ℕ, q.Prime ∧ q ∣ N ∧ 0 < e ∧ q^e * M = N ∧
      (q^e).Coprime M ∧ p ∣ σ 1 (q^e) := by
  have hs := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hN
  simp only [mul_one] at hs
  rw [hs] at hd
  obtain ⟨q, hq, hdiv⟩ := prime_in_product hp _ _ hd
  have hprime := Nat.prime_of_mem_primeFactors hq
  let e := N.factorization q
  have hqN := Nat.dvd_of_mem_primeFactors hq
  have hsig : p ∣ σ 1 (q ^ e) := by
    rw [sigma_one_apply_prime_pow hprime]
    exact hdiv
  have he : 0 < e := by
    by_contra! h
    have he0 : e = 0 := by omega
    have hone : σ 1 1 = 1 := by simp [sigma_one_apply]
    rw [he0, pow_zero, hone] at hsig
    exact hp.ne_one (Nat.eq_one_of_dvd_one hsig)
  refine ⟨q, e, N / q^e, hprime, hqN, he, Nat.ordProj_mul_ordCompl_eq_self _ q,
    ?_, hsig⟩
  exact (Nat.coprime_ordCompl hprime hN).pow_left _

lemma coarse_sigma {M : ℕ} (hM : M ≠ 0) : M ≤ σ 1 M := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl M, hM⟩)

lemma geom_id {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q-1) * σ 1 (q^e) + 1 = q * q^e := by
  have hs : q - 1 + 1 = q := by have := hq.two_le; omega
  rw [sigma_one_apply_prime_pow hq, mul_comm (q-1)]
  simpa only [hs, pow_succ, mul_comm] using geom_sum_mul_add (q-1) (e+1)

lemma divides_coefficient {q e M h S : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hh : 0 < h) (heq : (σ 1 (q^e) + h) * S = 2 * (q^e * M)) :
    q^e ∣ ((q-1)*h - 1) * S := by
  have ha : 1 ≤ (q-1)*h := Nat.mul_pos (by omega) hh
  have hid : q * q^e + ((q-1)*h - 1) = (q-1) * (σ 1 (q^e) + h) := by
    rw [mul_add]
    have := geom_id hq e
    omega
  have hz : q * q^e * S + ((q-1)*h - 1) * S = q^e * (2 * M * (q-1)) := by
    rw [← add_mul, hid, mul_assoc, heq]
    ring
  have hd : q^e ∣ q * q^e * S := by
    exact ⟨q*S, by ring⟩
  apply (Nat.dvd_add_right hd).mp
  rw [hz]
  exact dvd_mul_right _ _

lemma odd_deficiency {p d m : ℕ} (hm : Odd m) (hp : p % 4 = 1)
    (heq : (p+1)*d = 2*m^2) : Odd d := by
  have h : p+1 = 2*(2*(p/4)+1) := by omega
  rw [h, mul_assoc] at heq
  have ho : Odd ((2*(p/4)+1)*d) := by
    rw [Nat.mul_left_cancel (show 0 < 2 by decide) heq, pow_two]
    exact hm.mul hm
  exact (Nat.odd_mul.mp ho).2

lemma no_three_five {e p : ℕ} (hp : p % 4 = 1)
    (h : σ 1 (3^e) = p*5) : False := by
  have hr : 3^e % 20 = 1 ∨ 3^e % 20 = 3 ∨ 3^e % 20 = 9 ∨ 3^e % 20 = 7 := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod (3^e) 3 20]
      rcases ih with h' | h' | h' | h' <;> rw [h'] <;> decide
  have he := geom_id Nat.prime_three e
  rw [h] at he
  change 2*(p*5) + 1 = 3 * 3^e at he
  omega

lemma short_coefficient {q e h S : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hs : 0 < S) (hh : h+1 = 2*q)
    (hd : q^e ∣ ((q-1)*h - 1)*S) : 3 * q^e ≤ h^2 * S := by
  have ha : (q-1)*h - 1 = q*(2*q-3) := by
    have h0 : (q-1)*h + h = q*h := by
      calc
        _ = (q-1+1)*h := by rw [add_mul, one_mul]
        _ = q*h := by rw [show q-1+1 = q by omega]
    have h1 := congrArg (fun x : ℕ => q*x) hh
    change q*(h+1) = q*(2*q) at h1
    rw [mul_add, mul_one] at h1
    have h2 : q*(2*q-3) + q*3 = q*(2*q) := by
      rw [← mul_add, Nat.sub_add_cancel (show 3 ≤ 2*q by omega)]
    omega
  have hn : ¬ q ∣ 2*q-3 := by
    intro h
    have hv : q ∣ 3 := by
      apply (Nat.dvd_add_right h).mp
      rw [Nat.sub_add_cancel (show 3 ≤ 2*q by omega)]
      exact dvd_mul_left _ _
    have := Nat.le_of_dvd (show 0 < 3 by decide) hv
    omega
  have hco : (q^e).Coprime (2*q-3) := (hq.coprime_iff_not_dvd.mpr hn).pow_left _
  rw [ha, mul_comm q (2*q-3), mul_assoc] at hd
  have hle := Nat.le_of_dvd (Nat.mul_pos hq.pos hs) (hco.dvd_of_dvd_mul_left hd)
  have hl : 3*q ≤ h^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    3 * q^e ≤ 3*(q*S) := Nat.mul_le_mul_left _ hle
    _ ≤ h^2*S := by rw [← mul_assoc]; exact Nat.mul_le_mul_right S hl

set_option maxHeartbeats 750000 in
lemma bound_or_exact {q e h S : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (ho : Odd h) (hs : 0 < S) (hos : Odd S) (hexcl : q = 3 → h = 5 → False)
    (hd : q^e ∣ ((q-1)*h - 1)*S) :
    3 * q^e ≤ h^2 * S ∨ (h = 1 ∧ S = q^e) := by
  have hh : 0 < h := by obtain ⟨k, hk⟩ := ho; omega
  let A := (q-1)*h - 1
  have ha : 2 ≤ (q-1)*h := by
    simpa using Nat.mul_le_mul (show 2 ≤ q-1 by omega) (show 1 ≤ h by omega)
  have ha' : A + 1 = (q-1)*h := by dsimp [A]; omega
  by_cases hit : q ∣ A
  · left
    have hdiv : q ∣ h+1 := by
      apply (Nat.dvd_add_right hit).mp
      have he : A + (h+1) = q*h := by
        calc
          _ = (A+1) + h := by omega
          _ = (q-1)*h + h := by rw [ha']
          _ = (q-1+1)*h := by rw [add_mul, one_mul]
          _ = q*h := by rw [show q-1+1=q by omega]
      rw [he]
      exact dvd_mul_right _ _
    have hqodd := hq.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hdiv
    have hk2 : 2 ≤ k := by
      by_contra! hl
      obtain ⟨i, hi⟩ := ho
      obtain ⟨j, hj⟩ := hqodd
      rcases (show k = 0 ∨ k = 1 by omega) with h0 | h1
      · rw [h0, mul_zero] at hk
        omega
      · rw [h1, mul_one] at hk
        omega
    by_cases hk3 : 3 ≤ k
    · have hl := Nat.mul_le_mul_left q hk3
      have hc : 3*A ≤ h^2 := by
        have ht : 3*(q-1) ≤ h := by omega
        have ht' := Nat.mul_le_mul_right h ht
        rw [mul_assoc, ha'.symm] at ht'
        rw [pow_two]
        omega
      have hpos : 0 < A := by dsimp [A]; omega
      have hle : q^e ≤ A*S := Nat.le_of_dvd (Nat.mul_pos hpos hs) hd
      exact (Nat.mul_le_mul_left 3 hle).trans (by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right S hc)
    · rw [show k = 2 by omega] at hk
      have hbig : 3 < q := by
        by_contra! hy
        exact hexcl (by omega) (by omega)
      exact short_coefficient hq hbig hs (by omega : h+1 = 2*q) hd
  · have hcop : (q^e).Coprime A := (hq.coprime_iff_not_dvd.mpr hit).pow_left e
    have hds : q^e ∣ S := hcop.dvd_of_dvd_mul_left hd
    have hle := Nat.le_of_dvd hs hds
    by_cases h1 : h = 1
    · by_cases he : S = q^e
      · exact Or.inr ⟨h1, he⟩
      · left
        obtain ⟨k, hk⟩ := hds
        have hk2 : 2 ≤ k := by
          by_contra! hn
          rcases (show k = 0 ∨ k = 1 by omega) with h0 | h0
          · rw [h0, mul_zero] at hk
            omega
          · rw [h0, mul_one] at hk
            exact he hk
        have hk3 : 3 ≤ k := by
          by_contra! hl
          rw [show k = 2 by omega] at hk
          obtain ⟨j, hj⟩ := hos
          omega
        rw [h1, one_pow, one_mul, hk, mul_comm 3]
        exact Nat.mul_le_mul_left _ hk3
    · left
      have hh2 : 3 ≤ h^2 := by
        have := Nat.pow_le_pow_left (show 2 ≤ h by omega) 2
        omega
      exact Nat.mul_le_mul hh2 hle

/-- Exceptional chain: the special prime is the full divisor sum of one
prime power, and that prime power is the entire divisor sum of the rest. -/
def H1 : Prop :=
  ∀ q e M : ℕ, q.Prime → 3 ≤ q → 0 < e → 0 < M → (q^e).Coprime M →
    σ 1 M = q^e → σ 1 (q^e) + 1 = 2*M →
    (σ 1 (q^e)) % 4 = 1 → ¬ (σ 1 (q^e)).Prime

/-- Otherwise the square of the deficiency is at least three times m². -/
def H2 : Prop :=
  ∀ m p d : ℕ, Odd m → p.Prime → p % 4 = 1 → ¬ p ∣ m →
    3*m^2 ≤ d^2 → (p+1)*d = 2*m^2 → σ 1 (m^2) ≠ p*d

set_option maxHeartbeats 750000 in
lemma dichotomy (h1 : H1) {m p d : ℕ} (hm : Odd m) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hd : 0 < d) (heq : (p+1)*d = 2*m^2)
    (hsig : σ 1 (m^2) = p*d) : 3*m^2 ≤ d^2 := by
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have hn : m^2 ≠ 0 := pow_ne_zero _ hm0
  have hpd : p ∣ σ 1 (m^2) := by rw [hsig]; exact dvd_mul_right _ _
  obtain ⟨q, e, M, hq, hqm, he, hsplit, hcop, hdiv⟩ := component hn hp hpd
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    by_contra! hl
    have h2 : 2 ∣ m := by
      have hw := hq.dvd_of_dvd_pow hqm
      rwa [show q = 2 by omega] at hw
    exact hm.not_two_dvd_nat h2
  have hM0 : M ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsplit
    exact hn hsplit.symm
  have hS := coarse_sigma hM0
  have hsp : 0 < σ 1 M := (Nat.pos_of_ne_zero hM0).trans_le hS
  obtain ⟨h, hh⟩ := hdiv
  have hd' : d = h * σ 1 M := by
    apply Nat.mul_left_cancel hp.pos
    rw [← hsig, ← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hh, mul_assoc]
  have hodd := odd_deficiency hm hp4 heq
  have ho : Odd h := by
    rw [hd'] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have hh0 : 0 < h := by obtain ⟨k, hk⟩ := ho; omega
  have hbal : (σ 1 (q^e)+h) * σ 1 M = 2 * (q^e * M) := by
    rw [hh, hsplit, ← heq, hd']
    ring
  have hc := divides_coefficient hq hq3 hh0 hbal
  have hos : Odd (σ 1 M) := by
    rw [hd'] at hodd
    exact (Nat.odd_mul.mp hodd).2
  have hx : q = 3 → h = 5 → False := by
    intro hq' hh'
    rw [hq', hh'] at hh
    exact no_three_five hp4 hh
  rcases bound_or_exact hq hq3 ho hsp hos hx hc with bound | ⟨h1', hex⟩
  · calc
      3*m^2 = 3*q^e * M := by rw [← hsplit, mul_assoc]
      _ ≤ (h^2 * σ 1 M) * σ 1 M := Nat.mul_le_mul bound hS
      _ = d^2 := by rw [hd']; ring
  · rw [h1', mul_one] at hh
    have hexc : σ 1 (q^e) + 1 = 2*M := by
      apply Nat.mul_right_cancel (pow_pos hq.pos e)
      rw [h1', hex] at hbal
      rw [hbal]
      ring
    have hnot := h1 q e M hq hq3 he (Nat.pos_of_ne_zero hM0) hcop hex hexc
    rw [hh] at hnot
    exact (hnot hp4 hp).elim

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 m hm
  let s := σ 1 (m^2)
  let d := 2*m^2 - s
  change 0 < d → s % d = 0 → ¬ ((s/d).Prime ∧ (s/d)%4 = 1 ∧ ¬ s/d ∣ m)
  rintro hd hmod ⟨hp, hp4, hpm⟩
  have hsig : σ 1 (m^2) = (s/d)*d := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  have heq : (s/d+1)*d = 2*m^2 := by
    rw [add_mul, one_mul, ← hsig]
    change s + d = 2*m^2
    dsimp [d] at hd ⊢
    omega
  exact h2 m (s/d) d hm hp hp4 hpm (dichotomy h1 hm hp hp4 hd heq hsig) heq hsig

end OMA.R_OeisA17666_conjecture_R1_H1_R2_H2_R1
