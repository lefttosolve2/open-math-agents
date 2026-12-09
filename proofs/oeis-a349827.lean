import OMAStatements.S_oeis_a349827

open OMA.S_oeis_a349827

private theorem prod_ge_pow (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) :
    2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem sum_bound (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) :
    2 ^ l.length * l.sum ≤ 2 * l.prod + 2 ^ (l.length + 1) * (l.length - 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hnil : xs = []
    · subst xs
      simp
    have htail (y : ℕ) (hy : y ∈ xs) : 2 ≤ y := h y (by simp [hy])
    have hx : 2 ≤ x := h x (by simp)
    have hlen : 1 ≤ xs.length := by
      cases xs <;> simp_all
    have hcast : xs.length - 1 + 1 = xs.length := by omega
    have hxcast : x - 2 + 2 = x := by omega
    have ht := ih htail
    have hprod := Nat.mul_le_mul_right (x - 2) (prod_ge_pow xs htail)
    simp only [List.length_cons, List.sum_cons, List.prod_cons, pow_succ, Nat.add_sub_cancel] at *
    set T := 2 ^ xs.length
    calc
      T * 2 * (x + xs.sum) =
          2 * (T * (x - 2)) + 4 * T + 2 * (T * xs.sum) := by
        have he := congrArg (fun z => 2 * T * z) hxcast
        nlinarith only [he]
      _ ≤ 2 * (xs.prod * (x - 2)) + 4 * T +
          2 * (2 * xs.prod + 2 * T * (xs.length - 1)) := by
        rw [mul_comm 2 T]
        omega
      _ = 2 * (x * xs.prod) + T * 2 * 2 * xs.length := by
        have he := congrArg (fun z => 2 * xs.prod * z) hxcast
        have hf := congrArg (fun z => 4 * T * z) hcast
        nlinarith only [he, hf]

private theorem sum_ge_length (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x) :
    2 * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 2 ≤ x := h x (by simp)
    have hs := ih fun y hy => h y (by simp [hy])
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem exponential_bound (k : ℕ) (hk : 7 ≤ k) :
    2 * k ^ 2 + 8 < 2 ^ k ∧ 2 * k ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 7 + j := ⟨k - 7, by omega⟩
  clear hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.add_succ, pow_succ]
    change 2 * ((7+j)+1)^2 + 8 < 2^(7+j)*2 ∧ 2*((7+j)+1) ≤ 2^(7+j)*2
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2]

private theorem generic_descent (l : List ℕ) (h : ∀ x ∈ l, 2 ≤ x)
    (hlen : 3 ≤ l.length) (hlarge : 200 < l.prod) :
    l.length * l.sum + 8 < l.prod := by
  have hs := sum_bound l h
  have hp := prod_ge_pow l h
  set k := l.length with hk
  set S := l.sum with hS
  set P := l.prod with hP
  by_contra! hb
  by_cases hsmall : k ≤ 6
  · interval_cases k <;> norm_num at hs hb <;> omega
  · have ⟨hb₁, hb₂⟩ := exponential_bound k (by omega)
    have hkpred : k - 1 + 1 = k := by omega
    have hs₁ : 2*k ≤ S := sum_ge_length l h
    have hmul := Nat.mul_le_mul_right (S - 2*k) hb₂
    have heq : S - 2*k + 2*k = S := by omega
    rw [pow_succ] at hs
    nlinarith only [hs, hb₁, hb₂, hb, hp, hmul,
      congrArg (fun z => z * (2^k * 2)) hkpred,
      congrArg (fun z => z * 2^k) heq,
      congrArg (fun z => z * (2*k)) heq]

private theorem step_twice_prime (p : ℕ) (hp : p.Prime) : step (2*p) = 2*(p+2) := by
  have hperm := Nat.primeFactorsList_unique (n := 2*p) (l := [2,p])
    (by simp) (by simpa using And.intro Nat.prime_two hp)
  unfold step
  rw [← hperm.length_eq, ← hperm.sum_eq]
  simp [Nat.add_comm]

private theorem twice_composite_length (q : ℕ) (hq : 1 < q) (hnp : ¬ q.Prime) :
    3 ≤ (2*q).primeFactorsList.length := by
  have hperm := Nat.perm_primeFactorsList_mul (a := 2) (b := q) (by decide) (by omega)
  rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_two]
  have hprod := Nat.prod_primeFactorsList (show q ≠ 0 by omega)
  have hm := @Nat.prime_of_mem_primeFactorsList q
  cases hqf : q.primeFactorsList with
  | nil => simp [hqf] at hprod; omega
  | cons p tail =>
    cases tail with
    | nil =>
      have hp : p.Prime := hm (by simp [hqf])
      simp [hqf] at hprod
      exact (hnp (hprod ▸ hp)).elim
    | cons a b => simp; omega

private theorem enough_factors (n : ℕ) (hn : 200 < n)
    (hf : 3 ≤ n.primeFactorsList.length) : step n + 8 < n := by
  have hp := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have h := generic_descent n.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le) hf (by rwa [hp])
  simpa [step, hp] using h

private theorem two_odd_factors (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hn : 200 < p*q) : 2*(p+q)+8 < p*q := by
  have hor : 15 ≤ p ∨ 15 ≤ q := by
    by_contra! h
    have hsmall := Nat.mul_le_mul (show p ≤ 14 by omega) (show q ≤ 14 by omega)
    omega
  have hx : ((p : ℤ) - 2) * ((q : ℤ) - 2) ≥ 13 := by
    rcases hor with hb | hb
    · have hp' : (13 : ℤ) ≤ (p : ℤ) - 2 := by omega
      have hq' : (1 : ℤ) ≤ (q : ℤ) - 2 := by omega
      exact le_trans (show (13 : ℤ) ≤ 13*1 by norm_num)
        (mul_le_mul hp' hq' (by norm_num) (by omega))
    · have hp' : (1 : ℤ) ≤ (p : ℤ) - 2 := by omega
      have hq' : (13 : ℤ) ≤ (q : ℤ) - 2 := by omega
      exact le_trans (show (13 : ℤ) ≤ 1*13 by norm_num)
        (mul_le_mul hp' hq' (by norm_num) (by omega))
  zify
  linarith [show ((p : ℤ) - 2) * ((q : ℤ) - 2) =
    (p : ℤ)*q - 2*((p : ℤ)+q) + 4 by ring]

private theorem exceptional_descent (p : ℕ) (hp : p.Prime) (hn : 200 < 2*p) :
    ∃ j, step^[j] (2*p) < 2*p := by
  have h0 := step_twice_prime p hp
  by_cases h2 : (p+2).Prime
  · have h4 : ¬ (p+4).Prime := by
      have hd0 : ¬ 3 ∣ p := by rw [Nat.dvd_prime hp]; omega
      have hd2 : ¬ 3 ∣ p+2 := by rw [Nat.dvd_prime h2]; omega
      intro hp4
      have hd4 : ¬ 3 ∣ p+4 := by rw [Nat.dvd_prime hp4]; omega
      omega
    have h1 := step_twice_prime (p+2) h2
    have hlen := twice_composite_length (p+4) (by omega) h4
    have hd := enough_factors (2*(p+4)) (by omega) hlen
    refine ⟨3, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1]
    have heq : 2 * (p + 2 + 2) = 2*(p+4) := by omega
    rw [heq]
    omega
  · have hlen := twice_composite_length (p+2) (by omega) h2
    have hd := enough_factors (2*(p+2)) (by omega) hlen
    refine ⟨2, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0]
    omega

private theorem descent (n : ℕ) (hn : 200 < n) (hnp : ¬ n.Prime) :
    ∃ j, step^[j] n < n := by
  have hp := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have hm := @Nat.prime_of_mem_primeFactorsList n
  cases hfac : n.primeFactorsList with
  | nil => simp [hfac] at hp; omega
  | cons p rest =>
    have hpp : p.Prime := hm (by simp [hfac])
    cases rest with
    | nil =>
      simp [hfac] at hp
      exact (hnp (hp ▸ hpp)).elim
    | cons q tail =>
      cases tail with
      | nil =>
        have hqp : q.Prime := hm (by simp [hfac])
        simp [hfac] at hp
        by_cases he : p = 2
        · subst p
          rw [← hp]
          exact exceptional_descent q hqp (hp ▸ hn)
        by_cases he' : q = 2
        · subst q
          rw [← hp, Nat.mul_comm]
          exact exceptional_descent p hpp (by omega)
        refine ⟨1, ?_⟩
        simp [step, hfac]
        have hd := two_odd_factors p q (by have := hpp.two_le; omega)
          (by have := hqp.two_le; omega) (hp ▸ hn)
        omega
      | cons a tail =>
        refine ⟨1, ?_⟩
        simp only [Function.iterate_one]
        have hd := enough_factors n hn (by simp [hfac])
        omega

private def hit : ℕ → ℕ → Bool
  | 0, n => decide (n = 0 ∨ n.Prime ∨ n = 27 ∨ n = 30 ∨ n = 28 ∨ n = 33)
  | k+1, n => if n = 0 ∨ n.Prime ∨ n = 27 ∨ n = 30 ∨ n = 28 ∨ n = 33 then true
    else hit k (step n)

private theorem hit_sound (k n : ℕ) (hh : hit k n = true) :
    ∃ j, terminal (step^[j] n) := by
  induction k generalizing n with
  | zero =>
    exact ⟨0, by simpa [hit, terminal] using hh⟩
  | succ k ih =>
    by_cases ht : terminal n
    · exact ⟨0, by simpa using ht⟩
    · unfold terminal at ht
      obtain ⟨j, hj⟩ := ih (step n) (by simpa [hit, ht] using hh)
      exact ⟨j+1, by simpa [Function.iterate_succ_apply] using hj⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem small_hit : (List.range 201).all (hit 30) = true := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a349827.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 200
    · exact hit_sound 30 n (List.all_eq_true.mp small_hit n (List.mem_range.mpr (by omega)))
    by_cases hp : n.Prime
    · exact ⟨0, Or.inr (Or.inl hp)⟩
    obtain ⟨j, hj⟩ := descent n (by omega) hp
    obtain ⟨k, hk⟩ := ih _ hj
    exact ⟨k+j, by simpa [Function.iterate_add_apply] using hk⟩
