import OMAStatements.S_mo_145263
import Mathlib

/-!
# Sums of consecutive odd primes have at least three prime factors (MathOverflow 145263)

For consecutive odd primes `3 ≤ p < q`, `p + q = 2 * m` where `m = (p + q) / 2` satisfies
`p < m < q`. Since `p` and `q` are consecutive primes, `m` is composite (`2 ≤ m` and `¬ m.Prime`),
so `m.primeFactorsList.length ≥ 2`, giving `(p + q).primeFactorsList.length ≥ 3`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq hp3 hpq hcons
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  let m : ℕ := (p + q) / 2
  have hm_eq : p + q = 2 * m := by omega
  have hm_gt : p < m := by omega
  have hm_lt : m < q := by omega
  have hm_not_prime : ¬ m.Prime := hcons m hm_gt hm_lt
  have hm_ge2 : 2 ≤ m := by omega
  have hm_len : 2 ≤ m.primeFactorsList.length := by
    by_contra! hlt
    have hcases : m.primeFactorsList.length = 0 ∨ m.primeFactorsList.length = 1 := by omega
    rcases hcases with h0 | h1
    · have hemp : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero h0
      have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
      rw [hemp, List.prod_nil] at hprod
      omega
    · rw [List.length_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
      rw [hr, List.prod_singleton] at hprod
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hr]; simp)
      rw [← hprod] at hm_not_prime
      exact hm_not_prime hr_prime
  have hperm : (2 * m).primeFactorsList.Perm (2 :: m.primeFactorsList) := by
    have h := Nat.perm_primeFactorsList_mul (by norm_num : (2 : ℕ) ≠ 0) (by omega : m ≠ 0)
    have h2 : (2 : ℕ).primeFactorsList = [2] := by
      have hlen : (2 : ℕ).primeFactorsList.length ≥ 1 := by
        by_contra! h0
        have hemp : (2 : ℕ).primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hprod := Nat.prod_primeFactorsList (by norm_num : (2 : ℕ) ≠ 0)
        simp [hemp] at hprod
      have hall : ∀ q ∈ (2 : ℕ).primeFactorsList, q = 2 := fun q hq => by
        have hqp := Nat.prime_of_mem_primeFactorsList hq
        have hqd := Nat.dvd_of_mem_primeFactorsList hq
        exact (Nat.dvd_prime Nat.prime_two).mp hqd |>.resolve_left hqp.ne_one
      have hprod := Nat.prod_primeFactorsList (by norm_num : (2 : ℕ) ≠ 0)
      rcases hlist : (2 : ℕ).primeFactorsList with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp [hlist] at hlen
      · have ha : a = 2 := hall a (by rw [hlist]; simp)
        rw [ha]
      · have ha : a = 2 := hall a (by rw [hlist]; simp)
        have hb : b = 2 := hall b (by rw [hlist]; simp)
        rw [hlist, ha, hb] at hprod
        simp only [List.prod_cons] at hprod
        have hl : 1 ≤ l.prod := List.one_le_prod_of_one_le fun x hx =>
          (Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp [hx])).one_lt.le
        nlinarith
    rw [h2, List.singleton_append] at h
    exact h
  rw [hm_eq, hperm.length_eq, List.length_cons]
  omega
