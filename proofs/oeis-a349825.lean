import OMAStatements.S_oeis_a349825

/-!
For an integer with at least three prime factors, counted with multiplicity,
a product bound gives a decrease of at least nine once the integer is at
least 140. A semiprime with both factors odd decreases in one step. A number
of the form 2*q with q prime can increase to 2*(q+2), but three consecutive
odd values q, q+2, q+4 cannot all be prime when q is large. Thus after at
most three steps every large composite falls below its starting point.
The finitely many starting values below 140 are verified by the kernel.
-/

namespace PrimeFactorDescent

open OMA.S_oeis_a349825

private def terminal (n : ℕ) : Prop := n.Prime ∨ n ∈ ({0, 27, 30, 28, 33} : Finset ℕ)

private instance (n : ℕ) : Decidable (terminal n) := by unfold terminal; infer_instance

private theorem small_trajectories : ∀ n : Fin 140, ∃ k : Fin 13, terminal (f^[k.val] n.val) := by
  decide +kernel

private theorem expanded_sum (L : List ℕ) (hL : ∀ p ∈ L, 2 ≤ p) :
    L.sum = 2 * L.length + (L.map (· - 2)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hp := hL p (by simp)
    rw [ih (fun q hq => hL q (by simp [hq]))]
    omega

private theorem product_bound (L : List ℕ) (hL : ∀ p ∈ L, 2 ≤ p) :
    2 ^ L.length * (2 + (L.map (· - 2)).sum) ≤ 2 * L.prod := by
  induction L with
  | nil => decide
  | cons p L ih =>
    let E := (L.map (· - 2)).sum
    have hp := hL p (by simp)
    have h := Nat.mul_le_mul_left p (ih (fun q hq => hL q (by simp [hq])))
    change p * (2 ^ L.length * (2 + E)) ≤ p * (2 * L.prod) at h
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.prod_cons, pow_succ]
    change (2 ^ L.length * 2) * (2 + (p - 2 + E)) ≤ 2 * (p * L.prod)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left]
    calc
      _ ≤ (2 + d) * (2 ^ L.length * (2 + E)) := by
        have he : (2 ^ L.length * 2) * (2 + (d + E)) + 2 ^ L.length * d * E =
            (2 + d) * (2 ^ L.length * (2 + E)) := by ring
        rw [← he]
        exact Nat.le_add_right _ _
      _ ≤ _ := by simpa only [Nat.mul_left_comm] using h

private theorem coefficient_bound {r : ℕ} (hr : 3 ≤ r) : 8 * r ≤ 3 * 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    omega

private theorem quadratic_bound {r : ℕ} (hr : 3 ≤ r) : 8 * r ^ 2 ≤ 3 * 2 ^ r + 104 := by
  by_cases h : r < 8
  · interval_cases r <;> decide
  · have H : ∀ t : ℕ, 8 ≤ t → 8 * t ^ 2 ≤ 3 * 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => decide
      | succ t ht ih =>
        have hh : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by
          nlinarith [Nat.mul_le_mul_left t (show 3 ≤ t by omega)]
        calc
          8 * (t + 1) ^ 2 ≤ 8 * (2 * t ^ 2) := Nat.mul_le_mul_left 8 hh
          _ = (8 * t ^ 2) * 2 := by ring
          _ ≤ (3 * 2 ^ t) * 2 := Nat.mul_le_mul_right 2 ih
          _ = 3 * 2 ^ (t + 1) := by
            rw [show (2 : ℕ) ^ (t + 1) = 2 ^ t * 2 from rfl, Nat.mul_assoc]
    have := H r (by omega)
    omega

private theorem sum_product_bound (L : List ℕ) (hL : ∀ p ∈ L, 2 ≤ p)
    (hr : 3 ≤ L.length) : 4 * L.length * L.sum ≤ 3 * L.prod + 104 := by
  let r := L.length
  let E := (L.map (· - 2)).sum
  have hs := expanded_sum L hL
  have hc := Nat.mul_le_mul_right E (coefficient_bound hr)
  have hq := quadratic_bound hr
  have hp := Nat.mul_le_mul_left 3 (product_bound L hL)
  change L.sum = 2 * r + E at hs
  change 8 * r * E ≤ (3 * 2 ^ r) * E at hc
  change 8 * r ^ 2 ≤ 3 * 2 ^ r + 104 at hq
  change 3 * (2 ^ r * (2 + E)) ≤ 3 * (2 * L.prod) at hp
  change 4 * r * L.sum ≤ 3 * L.prod + 104
  rw [hs]
  nlinarith

private theorem long_factor_list_drop {n : ℕ} (hn : 140 ≤ n)
    (hL : 3 ≤ n.primeFactorsList.length) : f n + 9 ≤ n := by
  have hp := sum_product_bound n.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le) hL
  rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at hp
  rw [Nat.mul_assoc] at hp
  change 4 * f n ≤ 3 * n + 104 at hp
  omega

private theorem two_or_more_factors {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    2 ≤ n.primeFactorsList.length := by
  have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  cases he : n.primeFactorsList with
  | nil => simp [he] at hprod; omega
  | cons p L =>
    cases L with
    | nil =>
      have hp' : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [he]; simp)
      have heq : p = n := by simpa [he] using hprod
      exact False.elim (hp (heq ▸ hp'))
    | cons q L => simp

private theorem twice_prime_value {q : ℕ} (hq : q.Prime) : f (2 * q) = 2 * (q + 2) := by
  have h := Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ≠ 0) hq.ne_zero
  unfold f
  rw [h.length_eq, h.sum_eq, Nat.primeFactorsList_prime Nat.prime_two, Nat.primeFactorsList_prime hq]
  simp
  omega

private theorem twice_composite_factors {q : ℕ} (hq : 2 ≤ q) (h : ¬ q.Prime) :
    3 ≤ (2 * q).primeFactorsList.length := by
  have hp := Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ≠ 0) (show q ≠ 0 by omega)
  rw [hp.length_eq, Nat.primeFactorsList_prime Nat.prime_two, List.length_append, List.length_singleton]
  have hz := two_or_more_factors hq h
  omega

private theorem not_three_primes {q : ℕ} (hq : 5 ≤ q) (hp : q.Prime)
    (h₂ : (q + 2).Prime) : ¬ (q + 4).Prime := by
  intro h₄
  have hdiv : 3 ∣ q ∨ 3 ∣ q + 2 ∨ 3 ∣ q + 4 := by omega
  rcases hdiv with h | h | h
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h₂).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h₄).mp h
    omega

private theorem twice_prime_drop {q : ℕ} (hq : q.Prime) (hn : 140 ≤ 2 * q) :
    ∃ j, (f^[j]) (2 * q) < 2 * q := by
  by_cases h₂ : (q + 2).Prime
  · have h₄ := not_three_primes (by omega) hq h₂
    have hd := long_factor_list_drop (show 140 ≤ 2 * (q + 4) by omega)
      (twice_composite_factors (by omega) h₄)
    refine ⟨3, ?_⟩
    change f (f (f (2 * q))) < 2 * q
    rw [twice_prime_value hq, twice_prime_value h₂]
    have he : q + 2 + 2 = q + 4 := by omega
    rw [he]
    omega
  · have hd := long_factor_list_drop (show 140 ≤ 2 * (q + 2) by omega)
      (twice_composite_factors (by omega) h₂)
    refine ⟨2, ?_⟩
    change f (f (2 * q)) < 2 * q
    rw [twice_prime_value hq]
    omega

private theorem two_factors_drop {n : ℕ} (hn : 140 ≤ n) (hr : n.primeFactorsList.length = 2) :
    ∃ j, (f^[j]) n < n := by
  obtain ⟨p, q, he⟩ : ∃ p q, n.primeFactorsList = [p, q] := by
    cases he : n.primeFactorsList with
    | nil => simp [he] at hr
    | cons p L =>
      cases L with
      | nil => simp [he] at hr
      | cons q L =>
        have ht : L = [] := by simpa [he] using hr
        exact ⟨p, q, by simp [ht]⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [he]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by rw [he]; simp)
  have hn' : p * q = n := by
    simpa [he] using Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  by_cases hp₂ : p = 2
  · subst p
    rw [← hn']
    exact twice_prime_drop hq (hn' ▸ hn)
  by_cases hq₂ : q = 2
  · subst q
    rw [Nat.mul_comm] at hn'
    rw [← hn']
    exact twice_prime_drop hp (hn' ▸ hn)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hb : 6 * (p + q) ≤ 2 * (p * q) + 18 := by
    nlinarith [Nat.mul_le_mul hp3 hq3, mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 3 by omega)
      (show (0 : ℤ) ≤ (q : ℤ) - 3 by omega)]
  refine ⟨1, ?_⟩
  change f n < n
  unfold f
  simp only [he, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

private theorem large_drop {n : ℕ} (hn : 140 ≤ n) (hp : ¬n.Prime) :
    ∃ j, (f^[j]) n < n := by
  have hl := two_or_more_factors (show 2 ≤ n by omega) hp
  by_cases hr : n.primeFactorsList.length = 2
  · exact two_factors_drop hn hr
  · have h := long_factor_list_drop hn (show 3 ≤ n.primeFactorsList.length by omega)
    exact ⟨1, by change f n < n; omega⟩

theorem solution : type_of% @OMA.S_oeis_a349825.main := by
  intro n
  change ∃ k, terminal ((f^[k]) n)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨0, Or.inl hp⟩
    by_cases hs : n < 140
    · obtain ⟨k, hk⟩ := small_trajectories ⟨n, hs⟩
      exact ⟨k, hk⟩
    obtain ⟨j, hj⟩ := large_drop (by omega) hp
    obtain ⟨k, hk⟩ := ih _ hj
    exact ⟨k + j, by rwa [Function.iterate_add_apply]⟩

end PrimeFactorDescent

theorem OMA.solution : type_of% @OMA.S_oeis_a349825.main :=
  PrimeFactorDescent.solution
