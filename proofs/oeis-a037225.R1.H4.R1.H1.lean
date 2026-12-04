import OMAReductions.R_oeis_a037225_R1_H4_R1

-- Step oeis-a037225.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a037225.R1.H4.R1
-- Credit: @absane

/-!
Let `m = 2n + 1` be squarefree with at most three prime factors and suppose `φ(m) = n`, i.e.
`2 φ(m) + 1 = m`. Since `m` is squarefree, `m = ∏ p` and `φ(m) = ∏ (p - 1)` over its primes,
which are odd.

* `ω = 0`: `m = 1`, `φ = 1 ≠ 0`. `ω = 1`: `2 (p - 1) + 1 = p` forces `p = 1`.
* `ω = 2`: `2 (p - 1)(q - 1) + 1 = p q` gives `(p - 2)(q - 2) = 1`, so `p = q = 3`.
* `ω = 3`, `3 ≤ p < q < r`: if `p ≥ 5` then `2 (p-1)(q-1)(r-1) > p q r - 1`; if `p = 3` then
  `(q - 4)(r - 4) = 11`, so `q = 5`, `r = 15`, not prime.
-/

namespace OMA.A037225H1

theorem two (p q : ℤ) (hp : 3 ≤ p) (hpq : p < q) (E : 2 * (p - 1) * (q - 1) + 1 = p * q) :
    False := by nlinarith

theorem three (p q r : ℕ) (hp : 3 ≤ p) (hpo : p % 2 = 1) (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r) (hr : r.Prime)
    (E : 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) + 1 = p * q * r) : False := by
  rcases Nat.eq_or_lt_of_le hp with rfl | hp5
  · push_cast at E
    have E' : ((q : ℤ) - 4) * ((r : ℤ) - 4) = 11 := by linarith
    have hq5 : 5 ≤ q := by omega
    have hr15 : r ≤ 15 := by
      have : (1 : ℤ) * ((r : ℤ) - 4) ≤ ((q : ℤ) - 4) * ((r : ℤ) - 4) := by
        apply mul_le_mul_of_nonneg_right <;> push_cast <;> omega
      omega
    have hq13 : q ≤ 13 := by omega
    interval_cases q <;> interval_cases r <;> (try norm_num at E') <;> norm_num at hr
  · have h5 : (5 : ℤ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
    have h7 : (p : ℤ) + 2 ≤ q := by exact_mod_cast hpq
    have h9 : (q : ℤ) + 2 ≤ r := by exact_mod_cast hqr
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ p - 5) (by linarith : (0 : ℤ) ≤ q - 7),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ p - 5) (by linarith : (0 : ℤ) ≤ q - 7))
        (by linarith : (0 : ℤ) ≤ r - 9),
      mul_nonneg (by linarith : (0 : ℤ) ≤ q - 7) (by linarith : (0 : ℤ) ≤ r - 9),
      mul_nonneg (by linarith : (0 : ℤ) ≤ p - 5) (by linarith : (0 : ℤ) ≤ r - 9)]

theorem odd_of_mem {m p : ℕ} (hm : m % 2 = 1) (hp : p ∈ m.primeFactors) : 3 ≤ p ∧ p % 2 = 1 := by
  obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
  have h2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, rfl⟩ := hpd
    omega
  have := hpp.two_le
  rcases hpp.eq_two_or_odd with h | h
  · exact absurd h h2
  · omega

end OMA.A037225H1

open OMA.A037225H1 in
theorem OMA.solution : OMA.R_oeis_a037225_R1_H4_R1.H1 := by
  intro n hsq _ hcard htot
  set m := 2 * n + 1 with hm
  have hm0 : m ≠ 0 := by omega
  have hmodd : m % 2 = 1 := by omega
  have hsf : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    exact hsq ⟨x, hx, by rwa [sq]⟩
  have hprod := Nat.prod_primeFactors_of_squarefree hsf
  have htp := Nat.totient_mul_prod_primeFactors m
  rw [hprod, mul_comm] at htp
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) htp
  have E : 2 * ∏ p ∈ m.primeFactors, (p - 1) + 1 = ∏ p ∈ m.primeFactors, p := by
    rw [← hphi, hprod, htot]
  interval_cases hc : m.primeFactors.card
  · rw [Finset.card_eq_zero.mp hc] at E
    simp at E
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    rw [hp] at E
    simp only [Finset.prod_singleton] at E
    have := (odd_of_mem hmodd (hp ▸ Finset.mem_singleton_self p)).1
    omega
  · obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp hc
    have h1 := odd_of_mem hmodd (hpq' ▸ by simp : p ∈ m.primeFactors)
    have h2 := odd_of_mem hmodd (hpq' ▸ by simp : q ∈ m.primeFactors)
    rw [hpq', Finset.prod_pair hpq, Finset.prod_pair hpq] at E
    have E' : 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) + 1 = p * q := by
      have := congrArg (fun x : ℕ => (x : ℤ)) E
      push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)] at this
      linarith
    rcases lt_or_gt_of_ne hpq with h | h
    · exact two p q (by exact_mod_cast h1.1) (by exact_mod_cast h) E'
    · exact two q p (by exact_mod_cast h2.1) (by exact_mod_cast h) (by linarith)
  · obtain ⟨p, q, r, hpq, hpr, hqr, hpqr⟩ := Finset.card_eq_three.mp hc
    have mp : p ∈ m.primeFactors := hpqr ▸ by simp
    have mq : q ∈ m.primeFactors := hpqr ▸ by simp
    have mr : r ∈ m.primeFactors := hpqr ▸ by simp
    have h1 := odd_of_mem hmodd mp
    have h2 := odd_of_mem hmodd mq
    have h3 := odd_of_mem hmodd mr
    have pp := (Nat.mem_primeFactors.mp mp).1
    have pq := (Nat.mem_primeFactors.mp mq).1
    have pr := (Nat.mem_primeFactors.mp mr).1
    rw [hpqr, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr,
      Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr] at E
    have E' : 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((r : ℤ) - 1) + 1 = p * q * r := by
      have := congrArg (fun x : ℕ => (x : ℤ)) E
      push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q),
        Nat.cast_sub (by omega : 1 ≤ r)] at this
      linarith
    rcases lt_or_gt_of_ne hpq with a | a <;> rcases lt_or_gt_of_ne hpr with b | b <;>
      rcases lt_or_gt_of_ne hqr with c | c
    · exact three p q r h1.1 h1.2 (by omega) (by omega) pr E'
    · exact three p r q h1.1 h1.2 (by omega) (by omega) pq (by linear_combination E')
    · omega
    · exact three r p q h3.1 h3.2 (by omega) (by omega) pq (by linear_combination E')
    · exact three q p r h2.1 h2.2 (by omega) (by omega) pr (by linear_combination E')
    · omega
    · exact three q r p h2.1 h2.2 (by omega) (by omega) pp (by linear_combination E')
    · exact three r q p h3.1 h3.2 (by omega) (by omega) pp (by linear_combination E')
