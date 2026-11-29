import OMAStatements.S_oeis_a349825
import Mathlib

-- Problem: A349825: trajectories of x -> Omega(x) * sopfr(x) reach a prime, 0, 27, 30 or the loop (28, 33).
-- Upstream: formal-conjectures statements/oeis-a349825.lean:0 (declaration OMA.S_oeis_a349825.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof, by strong induction on `n`. Write `f n = k * s` with `k` the number and `s` the sum of the
prime factors of `n` (with repetition). For primes `a₀, ..., a_j` with product `n` one has
`2 ^ j * s ≤ 2 ^ (j + 1) * j + n`, and this gives `f n + 8 < n` when `k ≥ 3` and `n ≥ 104`.
If `k = 2` and both primes are odd, `f n < n`. If `n = 2 q`, then `f n = n + 4 = 2 (q + 2)`; when
`q + 2` is composite the next value is below `n`, and when `q + 2` is prime the next value is
`n + 8 = 2 (q + 4)` with `3 ∣ q + 4`, and the value after that is below `n`. So for `n ≥ 104` the
trajectory reaches a smaller number or a prime. The numbers up to 103 are checked with a table.
-/

namespace KleinProof

open OMA.S_oeis_a349825

/-- The target of the trajectories. -/
def Good (n : ℕ) : Prop :=
  ∃ k : ℕ, (f^[k] n).Prime ∨ f^[k] n ∈ ({0, 27, 30, 28, 33} : Finset ℕ)

lemma good_of_f {n : ℕ} (h : Good (f n)) : Good n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

lemma good_prime {n : ℕ} (h : n.Prime) : Good n := ⟨0, Or.inl h⟩

/-- The values of `f` on `0, ..., 103`. -/
def tbl : List ℕ := 
  [0, 0, 2, 3, 8, 5, 10, 7, 18, 12, 14, 11, 21, 13, 18, 16, 32, 17, 24, 19, 27, 20, 26, 23, 36,
  20, 30, 27, 33, 29, 30, 31, 50, 28, 38, 24, 40, 37, 42, 32, 44, 41, 36, 43, 45, 33, 50, 47,
  55, 28, 36, 40, 51, 53, 44, 32, 52, 44, 62, 59, 48, 61, 66, 39, 72, 36, 48, 67, 63, 52, 42,
  71, 60, 73, 78, 39, 69, 36, 54, 79, 65, 48, 86, 83, 56, 44, 90, 64, 68, 89, 52, 40, 81, 68,
  98, 48, 78, 97, 48, 51, 56, 101, 66, 103]

def g (n : ℕ) : ℕ := tbl.getD n 0

set_option maxRecDepth 100000 in
lemma f_eq_g (n : ℕ) (hn : n ≤ 103) : f n = g n := by
  interval_cases n <;> simp [f, g, tbl, Nat.primeFactorsList_ofNat]

lemma iter_eq (n : ℕ) : ∀ j : ℕ, (∀ i < j, g^[i] n ≤ 103) → f^[j] n = g^[j] n := by
  intro j
  induction j with
  | zero =>
    intro _
    rfl
  | succ j ih =>
    intro h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun i hi => h i (by omega)), f_eq_g _ (h j (by omega))]

set_option maxRecDepth 100000 in
lemma base_g : ∀ n : Fin 104, ∃ k : Fin 13,
    ((g^[(k : ℕ)] (n : ℕ)).Prime ∨ g^[(k : ℕ)] (n : ℕ) ∈ ({0, 27, 30, 28, 33} : Finset ℕ)) ∧
      ∀ j : Fin 13, j < k → g^[(j : ℕ)] (n : ℕ) ≤ 103 := by
  decide +kernel

lemma base (n : ℕ) (hn : n ≤ 103) : Good n := by
  obtain ⟨k, hk, hj⟩ := base_g ⟨n, by omega⟩
  refine ⟨k, ?_⟩
  have h := iter_eq n k (fun i hi => hj ⟨i, by omega⟩ (by
    rw [Fin.lt_def]
    exact hi))
  rw [h]
  exact hk

/-- For `a` and the elements of `l` all at least 2. -/
lemma sum_bound (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) : ∀ a : ℕ, 2 ≤ a →
    2 ^ l.length * (a + l.sum) ≤ 2 ^ (l.length + 1) * l.length + a * l.prod ∧
      2 ^ (l.length + 1) ≤ a * l.prod := by
  induction l with
  | nil =>
    intro a ha
    simp
    omega
  | cons b t ih =>
    intro a ha
    have hb : 2 ≤ b := hl b (by simp)
    obtain ⟨h1, h2⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem b hx)) b hb
    simp only [List.length_cons, List.sum_cons, List.prod_cons]
    obtain ⟨a', rfl⟩ : ∃ a', a = 2 + a' := ⟨a - 2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, b * t.prod = 2 ^ (t.length + 1) + q := ⟨_, (Nat.add_sub_cancel' h2).symm⟩
    have e1 : 2 ^ (t.length + 1) = 2 * 2 ^ t.length := by ring
    have e2 : 2 ^ (t.length + 1 + 1) = 4 * 2 ^ t.length := by ring
    rw [hq] at h1 ⊢
    rw [e1] at h1 ⊢
    rw [e2]
    constructor
    · nlinarith [Nat.zero_le (a' * q), Nat.zero_le (a' * 2 ^ t.length)]
    · nlinarith [Nat.zero_le (a' * q), Nat.zero_le (a' * 2 ^ t.length)]

lemma pow_gt (j : ℕ) (hj : 7 ≤ j) : j * j + 2 * j + 5 < 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [e]
    nlinarith

lemma key (j n : ℕ) (hj : 2 ≤ j) (h1 : 2 ^ (j + 1) ≤ n) (h2 : 104 ≤ n) :
    (j + 1) * (2 ^ (j + 1) * j) + (j + 1) * n + 8 * 2 ^ j < 2 ^ j * n := by
  rcases Nat.lt_or_ge j 7 with h | h
  · interval_cases j <;> omega
  · have hp := pow_gt j h
    have e : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [e] at h1 ⊢
    obtain ⟨x, hx⟩ : ∃ x, 2 ^ j = j * j + 2 * j + 6 + x := ⟨_, (Nat.add_sub_cancel' hp).symm⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = 2 * 2 ^ j + d := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
    rw [hx]
    nlinarith [Nat.zero_le (x * d), Nat.zero_le (j * d), Nat.zero_le (j * x), Nat.zero_le (x * x),
      Nat.zero_le (j * j * d), Nat.zero_le (j * j * x), Nat.zero_le (j * j * j)]

/-- With at least three prime factors, `f n` is well below `n`. -/
lemma drop (n : ℕ) (hn : 104 ≤ n) (h3 : 3 ≤ (Nat.primeFactorsList n).length) : f n + 8 < n := by
  have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have hpr : ∀ x ∈ Nat.primeFactorsList n, 2 ≤ x := fun x hx =>
    (Nat.prime_of_mem_primeFactorsList hx).two_le
  unfold f
  rcases hl : Nat.primeFactorsList n with _ | ⟨a, t⟩
  · rw [hl] at h3
    simp at h3
  · rw [hl] at h3 hprod hpr
    simp only [List.length_cons, List.sum_cons, List.prod_cons] at h3 hprod ⊢
    obtain ⟨b1, b2⟩ := sum_bound t (fun x hx => hpr x (List.mem_cons_of_mem a hx)) a
      (hpr a (by simp))
    rw [hprod] at b1 b2
    have hk := key t.length n (by omega) b2 hn
    have hpos : 0 < 2 ^ t.length := by positivity
    have hm := Nat.mul_le_mul_left (t.length + 1) b1
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ t.length) ?_
    nlinarith

lemma two_le_len (c : ℕ) (hc : 2 ≤ c) (hnp : ¬ c.Prime) :
    2 ≤ (Nat.primeFactorsList c).length := by
  by_contra h
  have hlen : (Nat.primeFactorsList c).length = 0 ∨ (Nat.primeFactorsList c).length = 1 := by omega
  rcases hlen with h0 | h1
  · have := (Nat.primeFactorsList_eq_nil c).1 (List.length_eq_zero_iff.1 h0)
    omega
  · obtain ⟨p, hp⟩ := List.length_eq_one_iff.1 h1
    have hprod := Nat.prod_primeFactorsList (show c ≠ 0 by omega)
    rw [hp] at hprod
    simp at hprod
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := c) (by rw [hp]; simp)
    rw [hprod] at hpp
    exact hnp hpp

lemma len_two_mul (c : ℕ) (hc : c ≠ 0) :
    (Nat.primeFactorsList (2 * c)).length = 1 + (Nat.primeFactorsList c).length := by
  have h := (Nat.perm_primeFactorsList_mul (show (2 : ℕ) ≠ 0 by norm_num) hc).length_eq
  rw [h, List.length_append, Nat.primeFactorsList_two]
  rfl

lemma f_two_mul_prime (p : ℕ) (hp : p.Prime) : f (2 * p) = 2 * (2 + p) := by
  have h := Nat.perm_primeFactorsList_mul (show (2 : ℕ) ≠ 0 by norm_num) hp.ne_zero
  unfold f
  rw [h.length_eq, h.sum_eq, Nat.primeFactorsList_two, Nat.primeFactorsList_prime hp]
  simp

/-- The case `n = 2 q`. -/
lemma two_q (q : ℕ) (hq : q.Prime) (hn : 104 ≤ 2 * q) (ih : ∀ m < 2 * q, Good m) :
    Good (2 * q) := by
  apply good_of_f
  rw [f_two_mul_prime q hq, show 2 + q = q + 2 by ring]
  by_cases h2 : (q + 2).Prime
  · apply good_of_f
    rw [f_two_mul_prime (q + 2) h2, show 2 + (q + 2) = q + 4 by ring]
    have h3 : ¬ (q + 4).Prime := by
      intro h4
      have hq3 : ¬ 3 ∣ q := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h
        omega
      have hq5 : ¬ 3 ∣ q + 2 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).1 h
        omega
      have h6 : 3 ∣ q + 4 := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h4).1 h6
      omega
    have hlen : 3 ≤ (Nat.primeFactorsList (2 * (q + 4))).length := by
      rw [len_two_mul (q + 4) (by omega)]
      have := two_le_len (q + 4) (by omega) h3
      omega
    have hd := drop (2 * (q + 4)) (by omega) hlen
    exact good_of_f (ih _ (by omega))
  · have hlen : 3 ≤ (Nat.primeFactorsList (2 * (q + 2))).length := by
      rw [len_two_mul (q + 2) (by omega)]
      have := two_le_len (q + 2) (by omega) h2
      omega
    have hd := drop (2 * (q + 2)) (by omega) hlen
    exact good_of_f (ih _ (by omega))

theorem all_good : ∀ n : ℕ, Good n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 104 with hsmall | hbig
    · exact base n (by omega)
    · by_cases hp : n.Prime
      · exact good_prime hp
      · have hlen := two_le_len n (by omega) hp
        rcases Nat.lt_or_ge (Nat.primeFactorsList n).length 3 with h2 | h3
        · have h2' : (Nat.primeFactorsList n).length = 2 := by omega
          obtain ⟨a, b, hab⟩ := List.length_eq_two.1 h2'
          have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
          rw [hab] at hprod
          simp at hprod
          have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hab]; simp)
          have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [hab]; simp)
          by_cases ha2 : a = 2
          · subst ha2
            rw [← hprod] at hbig ih ⊢
            exact two_q b hb hbig ih
          · by_cases hb2 : b = 2
            · subst hb2
              rw [← hprod, Nat.mul_comm] at hbig ih ⊢
              exact two_q a ha hbig ih
            · have ha3 : 3 ≤ a := by
                have := ha.two_le
                omega
              have hb3 : 3 ≤ b := by
                have := hb.two_le
                omega
              have hf : f n = 2 * (a + b) := by
                unfold f
                rw [hab]
                simp
              have hlt : f n < n := by
                rw [hf, ← hprod]
                have hbig' : 104 ≤ a * b := by rw [hprod]; exact hbig
                rcases Nat.lt_or_ge a 11 with ha11 | ha11
                · have hb11 : 11 ≤ b := by
                    by_contra hc
                    have : a * b ≤ 10 * 10 := Nat.mul_le_mul (by omega) (by omega)
                    omega
                  nlinarith
                · nlinarith
              exact good_of_f (ih (f n) hlt)
        · have hd := drop n hbig h3
          exact good_of_f (ih (f n) (by omega))

end KleinProof

theorem OMA.solution : type_of% @OMA.S_oeis_a349825.main := KleinProof.all_good
