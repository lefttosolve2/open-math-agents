import OMAStatements.S_oeis_a349827

-- Problem: A349827: Iterate x -> A349824(x) starting at n; a(n) is the greatest term in the trajectory, or -1 if the trajectory increases for ever.
-- Upstream: formal-conjectures statements/oeis-a349827.lean:0 (declaration OMA.S_oeis_a349827.main)
-- Credit: @EntrovaX (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof outline.  `step n` is the number of prime factors of n counted with
-- multiplicity times their sum.  Primes, 0, 27, 30 are fixed points and 28 <-> 33
-- is a two-cycle, so it is enough to reach one of them.
-- Write the prime factor list of a composite n as L, with k = L.length, S = L.sum
-- and P = L.prod = n.  Two elementary list bounds give
--     2^k * S <= 2*P + 2^(k+1)*(k-1)      and      2^k <= P,
-- which for k >= 3 and P > 200 sharpen to k*S + 8 < P, i.e. `step n + 8 < n`;
-- so every composite n > 200 with at least three prime factors drops strictly in
-- one step.  A product of two odd primes drops in one step as well
-- ((p-2)*(q-2) >= 13 once p*q > 200), and the only remaining shape 2*p is
-- followed for at most three steps until its argument is composite, where the
-- drop happens.  That is a strong induction, with the finitely many n <= 200
-- discharged by a kernel computation (`decide +kernel`, no compiler tricks).

namespace OMA.A349827proof

open OMA.S_oeis_a349827

/-! ## Part 1: elementary list bounds -/

private theorem prod_ge_pow : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) → 2 ^ L.length ≤ L.prod
  | [], _ => by simp
  | x :: L, h => by
    have hx : 2 ≤ x := h x (by simp)
    have hL : ∀ y ∈ L, 2 ≤ y := fun y hy => h y (by simp [hy])
    have ih := prod_ge_pow L hL
    simp only [List.length_cons, List.prod_cons, pow_succ]
    calc 2 ^ L.length * 2 ≤ L.prod * x := Nat.mul_le_mul ih hx
      _ = x * L.prod := Nat.mul_comm _ _

private lemma sum_step (k S P x : ℕ) (hk : 1 ≤ k) (hx : 2 ≤ x) (hP : 2 ^ k ≤ P)
    (ih : 2 ^ k * S ≤ 2 * P + 2 ^ (k + 1) * (k - 1)) :
    2 ^ (k + 1) * (x + S) ≤ 2 * (x * P) + 2 ^ (k + 1 + 1) * (k + 1 - 1) := by
  generalize ht : 2 ^ k = t at hP ih
  have htpos : 0 < t := by rw [← ht]; positivity
  have h1 : 2 ^ (k + 1) = t * 2 := by rw [pow_succ, ht]
  have h2 : 2 ^ (k + 1 + 1) = t * 4 := by rw [pow_succ, pow_succ, ht]; ring
  have h3 : k + 1 - 1 = k := by omega
  have ih' : t * S ≤ 2 * P + t * 2 * (k - 1) := by rw [h1] at ih; exact ih
  rw [h1, h2, h3]
  have hmul : t * S * 2 ≤ (2 * P + t * 2 * (k - 1)) * 2 := Nat.mul_le_mul_right 2 ih'
  have hkt : t * (k - 1) + t = t * k := by
    have h : k - 1 + 1 = k := by omega
    conv_rhs => rw [← h]
    ring
  have hkey : t * 2 * (x - 2) ≤ 2 * P * (x - 2) := by
    have hm : t * (x - 2) ≤ P * (x - 2) := Nat.mul_le_mul_right _ hP
    nlinarith
  have hx2 : x - 2 + 2 = x := by omega
  have ex1 : t * 2 * x = t * 2 * (x - 2) + t * 4 := by
    conv_lhs => rw [← hx2]
    ring
  have ex2 : 2 * (x * P) = 2 * P * (x - 2) + 4 * P := by
    conv_lhs => rw [← hx2]
    ring
  nlinarith [hmul, hkey, ex1, ex2, hkt]

private theorem sum_bound : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) →
    2 ^ L.length * L.sum ≤ 2 * L.prod + 2 ^ (L.length + 1) * (L.length - 1)
  | [], _ => by simp
  | [x], h => by
    have hx : 2 ≤ x := h x (by simp)
    simp
  | x :: y :: L, h => by
    have hx : 2 ≤ x := h x (by simp)
    have hL : ∀ z ∈ (y :: L), 2 ≤ z := fun z hz => h z (by simp [hz])
    have ih := sum_bound (y :: L) hL
    have hP' := prod_ge_pow (y :: L) hL
    exact sum_step _ _ _ _ (by simp) hx hP' ih

/-! ## Part 2: numeric core -/

private theorem pow_quad : ∀ k : ℕ, 7 ≤ k → 2 * k * k + 8 < 2 ^ k := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = 7 + j := ⟨k - 7, by omega⟩
  clear hk
  induction j with
  | zero => norm_num
  | succ j ih =>
      have hp : 2 ^ (7 + (j + 1)) = 2 ^ (7 + j) * 2 := by
        have h : 7 + (j + 1) = 7 + j + 1 := by omega
        rw [h, pow_succ]
      rw [hp]
      nlinarith [ih]

private lemma core (k S P : ℕ) (hk : 7 ≤ k)
    (hS : 2 ^ k * S ≤ 2 * P + 2 ^ (k + 1) * (k - 1))
    (hP : 2 ^ k ≤ P) (hq : 2 * k * k + 8 < 2 ^ k) :
    k * S + 8 < P := by
  generalize ht : 2 ^ k = t at hS hP hq
  have htpos : 0 < t := by rw [← ht]; positivity
  have hp1 : 2 ^ (k + 1) = t * 2 := by rw [pow_succ, ht]
  have hS' : t * S ≤ 2 * P + t * 2 * (k - 1) := by rw [hp1] at hS; exact hS
  have hkk : k * (k - 1) + k = k * k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel (by nlinarith)
  have ha : 2 * k * (k - 1) + 8 + 2 * k < t := by nlinarith [hq, hkk]
  have h1 : 2 * k * (k - 1) + 8 < t - 2 * k := by omega
  by_contra hc
  push_neg at hc
  have hA : t * (2 * k * (k - 1) + 8) + 2 * k * P < P * t := by
    have h2 : t * (2 * k * (k - 1) + 8) < t * (t - 2 * k) :=
      (Nat.mul_lt_mul_left htpos).mpr h1
    have h3 : t * (t - 2 * k) ≤ P * (t - 2 * k) := Nat.mul_le_mul_right _ hP
    have h4 : P * (t - 2 * k) = P * t - 2 * k * P := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm P (2 * k)]
    omega
  have hB : P * t ≤ 2 * k * P + t * (2 * k * (k - 1) + 8) := by
    have e1 : P * t ≤ t * (k * S + 8) := by
      rw [mul_comm P t]; exact Nat.mul_le_mul_left t hc
    have e2 : t * (k * S + 8) = t * (k * S) + t * 8 := Nat.mul_add ..
    have e3 : t * (k * S) = k * (t * S) := Nat.mul_left_comm ..
    have e4 : k * (t * S) ≤ k * (2 * P + t * 2 * (k - 1)) := Nat.mul_le_mul_left k hS'
    have e6 : k * (2 * P + t * 2 * (k - 1)) = 2 * k * P + t * (2 * k * (k - 1)) := by ring
    have e4' : k * (t * S) ≤ 2 * k * P + t * (2 * k * (k - 1)) := by rw [e6] at e4; exact e4
    rw [e2, e3] at e1
    nlinarith [e1, e4']
  omega

private theorem main_bound (L : List ℕ) (h2 : ∀ x ∈ L, 2 ≤ x) (hlen : 3 ≤ L.length)
    (hbig : 200 < L.prod) : L.length * L.sum + 8 < L.prod := by
  have hS := sum_bound L h2
  have hP := prod_ge_pow L h2
  set k := L.length with hk
  set S := L.sum with hSk
  set P := L.prod with hPk
  have hSb : 2 ^ k * S ≤ 2 * P + 2 ^ (k + 1) * (k - 1) := by
    rw [hk, hSk, hPk] at hS ⊢; exact hS
  have hPb : 2 ^ k ≤ P := by rw [hk, hPk]; exact hP
  have hk3 : 3 ≤ k := by rw [hk]; exact hlen
  have hbig' : 200 < P := by rw [hPk]; exact hbig
  by_cases hk6 : k ≤ 6
  · interval_cases k <;> norm_num at hSb <;> omega
  · have hk7 : 7 ≤ k := by omega
    exact core k S P hk7 hSb hPb (pow_quad k hk7)

/-! ## Part 3: two odd factors -/

private theorem two_odd (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) (hn : 200 < p * q) :
    2 * (p + q) + 8 < p * q := by
  have hor : 15 ≤ p ∨ 15 ≤ q := by
    by_contra h
    push_neg at h
    have hle : p * q ≤ 14 * 14 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpz : (3 : ℤ) ≤ (p : ℤ) := by omega
  have hqz : (3 : ℤ) ≤ (q : ℤ) := by omega
  have h5 : ((p : ℤ) - 2) * ((q : ℤ) - 2) ≥ 13 := by
    rcases hor with h | h
    · have h1 : (13 : ℤ) ≤ (p : ℤ) - 2 := by omega
      have h2 : (1 : ℤ) ≤ (q : ℤ) - 2 := by omega
      nlinarith [mul_le_mul h1 h2 (by linarith) (by linarith)]
    · have h1 : (13 : ℤ) ≤ (q : ℤ) - 2 := by omega
      have h2 : (1 : ℤ) ≤ (p : ℤ) - 2 := by omega
      nlinarith [mul_le_mul h1 h2 (by linarith) (by linarith)]
  zify
  nlinarith [h5]

/-! ## Part 4: step computations -/

private theorem step_two_mul_prime {p : ℕ} (hp : p.Prime) : step (2 * p) = 2 * (p + 2) := by
  have hperm := Nat.perm_primeFactorsList_mul (a := 2) (b := p) (by norm_num) hp.ne_zero
  unfold step
  rw [hperm.length_eq, hperm.sum_eq, Nat.primeFactorsList_prime Nat.prime_two,
    Nat.primeFactorsList_prime hp]
  simp
  ring

private theorem length_two_mul_composite {m : ℕ} (hm1 : 1 < m) (hmp : ¬ m.Prime) :
    3 ≤ (2 * m).primeFactorsList.length := by
  have hperm := Nat.perm_primeFactorsList_mul (a := 2) (b := m) (by norm_num) (by omega)
  rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_two]
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  have hmem : ∀ p ∈ m.primeFactorsList, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  cases hf : m.primeFactorsList with
  | nil => rw [hf] at hprod; simp at hprod; omega
  | cons p rest =>
      cases rest with
      | nil =>
          rw [hf] at hprod
          simp at hprod
          exact absurd (hprod ▸ hmem p (by simp [hf])) hmp
      | cons q rest2 => simp; omega

/-! ## Part 5: descent -/

private theorem exceptional (p : ℕ) (hp : p.Prime) (hp100 : 100 < p) :
    ∃ j, step^[j] (2 * p) < 2 * p := by
  have h0 : step (2 * p) = 2 * (p + 2) := step_two_mul_prime hp
  have hmain : ∀ m : ℕ, 1 < m → ¬ m.Prime → m ≠ 0 → 200 < 2 * m → step (2 * m) + 8 < 2 * m := by
    intro m hm1 hmp hm0 hm200
    have hlen : 3 ≤ (2 * m).primeFactorsList.length := length_two_mul_composite hm1 hmp
    have hprod : (2 * m).primeFactorsList.prod = 2 * m := Nat.prod_primeFactorsList (by omega)
    have hge : ∀ x ∈ (2 * m).primeFactorsList, 2 ≤ x :=
      fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le
    have := main_bound _ hge hlen (by rwa [hprod])
    simpa [step, hprod] using this
  by_cases h2 : (p + 2).Prime
  · have h4 : ¬ (p + 4).Prime := by
      have h3p : ¬ 3 ∣ p := fun hd => by
        have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
        omega
      have h3p2 : ¬ 3 ∣ p + 2 := fun hd => by
        have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).mp hd
        omega
      have h3p4 : 3 ∣ p + 4 := by omega
      intro h4p
      have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4p).mp h3p4
      omega
    have h1 : step (2 * (p + 2)) = 2 * (p + 4) := step_two_mul_prime h2
    have hd := hmain (p + 4) (by omega) h4 (by omega) (by omega)
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [h0, h1]
    omega
  · have hd := hmain (p + 2) (by omega) h2 (by omega) (by omega)
    refine ⟨2, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [h0]
    omega

private theorem descent (n : ℕ) (hn : 200 < n) (hnp : ¬ n.Prime) :
    ∃ j, step^[j] n < n := by
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
  have hmem : ∀ p ∈ n.primeFactorsList, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hge : ∀ p ∈ n.primeFactorsList, 2 ≤ p := fun p hp => (hmem p hp).two_le
  cases hf : n.primeFactorsList with
  | nil => rw [hf] at hprod; simp at hprod; omega
  | cons p rest =>
      have hpp : p.Prime := hmem p (by simp [hf])
      cases rest with
      | nil =>
          rw [hf] at hprod; simp at hprod
          exact absurd (hprod ▸ hpp) hnp
      | cons q rest2 =>
          have hqp : q.Prime := hmem q (by simp [hf])
          cases rest2 with
          | nil =>
              rw [hf] at hprod
              simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
              by_cases hp2 : p = 2
              · subst hp2
                have hq100 : 100 < q := by omega
                obtain ⟨j, hj⟩ := exceptional q hqp hq100
                exact ⟨j, by rwa [hprod] at hj⟩
              by_cases hq2 : q = 2
              · subst hq2
                have hp100 : 100 < p := by omega
                obtain ⟨j, hj⟩ := exceptional p hpp hp100
                exact ⟨j, by rwa [show 2 * p = n by omega] at hj⟩
              · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
                have hq3 : 3 ≤ q := by have := hqp.two_le; omega
                have hd := two_odd p q hp3 hq3 (by rw [hprod]; omega)
                refine ⟨1, ?_⟩
                have hstep : step n = 2 * (p + q) := by
                  unfold step
                  rw [hf]
                  simp
                rw [Function.iterate_one, hstep]
                omega
          | cons r rest3 =>
              have hd := main_bound n.primeFactorsList hge (by simp [hf]) (by rwa [hprod])
              refine ⟨1, ?_⟩
              rw [Function.iterate_one]
              unfold step
              omega

/-! ## Part 6: the finite range -/

private def termB (n : ℕ) : Bool :=
  if n = 0 ∨ n.Prime ∨ n = 27 ∨ n = 30 ∨ n = 28 ∨ n = 33 then true else false

private theorem termB_iff (n : ℕ) : termB n = true ↔ terminal n := by
  unfold termB terminal
  by_cases h : n = 0 ∨ n.Prime ∨ n = 27 ∨ n = 30 ∨ n = 28 ∨ n = 33
  · simp [h]
  · simp [h]

private def hit : ℕ → ℕ → Bool
  | 0, n => termB n
  | k + 1, n => if termB n then true else hit k (step n)

private theorem hit_sound (k n : ℕ) (h : hit k n = true) :
    ∃ j, terminal (step^[j] n) := by
  induction k generalizing n with
  | zero => exact ⟨0, (termB_iff n).mp (by simpa [hit] using h)⟩
  | succ k ih =>
      simp only [hit] at h
      split_ifs at h with hb
      · exact ⟨0, (termB_iff n).mp hb⟩
      · obtain ⟨j, hj⟩ := ih (step n) h
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem small_hit : (List.range 201).all (hit 40) = true := by decide +kernel

private theorem small (n : ℕ) (hn : n ≤ 200) : ∃ k, terminal (step^[k] n) := by
  have h1 : n ∈ List.range 201 := List.mem_range.mpr (by omega)
  exact hit_sound 40 n (List.all_eq_true.mp small_hit n h1)

/-! ## Part 7: main -/

theorem allR (n : ℕ) : ∃ k, terminal (step^[k] n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n ≤ 200
    · exact small n hs
    · by_cases hp : n.Prime
      · exact ⟨0, Or.inr (Or.inl hp)⟩
      · obtain ⟨j, hj⟩ := descent n (by omega) hp
        obtain ⟨k, hk⟩ := ih _ hj
        exact ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩

end OMA.A349827proof

theorem OMA.solution : type_of% @OMA.S_oeis_a349827.main := by
  intro n
  exact OMA.A349827proof.allR n
