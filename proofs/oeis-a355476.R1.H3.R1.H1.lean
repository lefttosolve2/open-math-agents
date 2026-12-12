import OMAReductions.R_oeis_a355476_R1_H3_R1

namespace A355476PrimePredecessor

open OMA.S_oeis_a355476

private theorem next_index (j : ℕ) : a (j+2) = next (terms j) := by
  unfold a
  rw [show j+2-1 = j+1 by omega, terms]
  rfl

private theorem terms_step (j : ℕ) : terms (j+1) = a (j+2) :: terms j := by
  rw [next_index, terms]

private theorem mem_terms (j x : ℕ) :
    x ∈ terms j ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ j+1 ∧ a i = x := by
  induction j with
  | zero =>
    change (x ∈ [1]) ↔ _
    constructor
    · intro hx
      exact ⟨1, by decide, by decide, by simpa [a, terms, eq_comm] using hx⟩
    · rintro ⟨i,hi,hu,he⟩
      have : i = 1 := by omega
      subst i
      simpa [a, terms, eq_comm] using he
  | succ j ih =>
    rw [terms_step, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i,hi,hu,he⟩)
      · exact ⟨j+2, by omega, by omega, rfl⟩
      · exact ⟨i,hi,by omega,he⟩
    · rintro ⟨i,hi,hu,he⟩
      by_cases h : i = j+2
      · subst i
        exact Or.inl he.symm
      · exact Or.inr ⟨i,hi,by omega,he⟩

private theorem next_large {x : ℕ} (h : 2 ≤ x) (l : List ℕ) : 2 ≤ next (x :: l) := by
  have hx0 : x ≠ 0 := by omega
  have hx1 : 1 ≠ x := by omega
  change 2 ≤ (if (x :: l).count x = 1 then x.divisors.card else (x :: l).count x * x)
  split_ifs
  · have hin : ({1,x} : Finset ℕ) ⊆ x.divisors := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Nat.one_mem_divisors.mpr hx0
      · have hk' := Finset.mem_singleton.mp hk
        subst k
        exact Nat.mem_divisors_self x hx0
    simpa [hx1] using Finset.card_le_card hin
  · have hp : 0 < (x :: l).count x := by simp
    exact h.trans (Nat.le_mul_of_pos_left _ hp)

private theorem large (k : ℕ) : 2 ≤ a (k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 2 ≤ a ((k+2)+2)
    rw [next_index, show k+2=k+1+1 by omega, terms_step]
    exact next_large (by simpa only [Nat.add_assoc] using ih) _

private theorem prime_divisor_count {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hcard : m.divisors.card = p) : ∃ q : ℕ, q.Prime ∧ m = q^(p-1) := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hqmem := hq.mem_primeFactors hqm hm0
  let f (r : ℕ) := m.factorization r + 1
  have hprod : ∏ r ∈ m.primeFactors, f r = p := (Nat.card_divisors hm0).symm.trans hcard
  have big (r : ℕ) (hr : r ∈ m.primeFactors) : 1 < f r := by
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.succ_lt_succ (hrp.factorization_pos_of_dvd hm0 hrd)
  have fq : f q = p := by
    have hd := Finset.dvd_prod_of_mem f hqmem
    rw [hprod] at hd
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (ne_of_gt (big q hqmem))
  have herase := Finset.mul_prod_erase m.primeFactors f hqmem
  rw [hprod, fq] at herase
  have hrest : (∏ r ∈ m.primeFactors.erase q, f r) = 1 := by
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using herase)
  have hset : m.primeFactors = {q} := by
    ext r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      by_contra hn
      have hd := Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hn,hr⟩)
      rw [hrest] at hd
      exact (ne_of_gt (big r hr)) (Nat.dvd_one.mp hd)
    · rintro rfl
      exact hqmem
  have hfq : m.factorization q = p-1 := by
    change m.factorization q + 1 = p at fq
    omega
  refine ⟨q,hq,?_⟩
  rw [Nat.prod_primeFactors_pow_factorization hm0, hset, Finset.prod_singleton, hfq]

private theorem prime_power_divisor_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (q^(p-1)).divisors.card = p := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hq]
  have := hp.two_le
  omega

theorem solution : OMA.R_oeis_a355476_R1_H3_R1.H1 := by
  intro p n hp hn
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+4 := ⟨n-4,by omega⟩
  let x := a (k+3)
  let l := terms (k+1)
  have hx : 2 ≤ x := large k
  have step : a (k+4) = next (x :: l) := by
    change a ((k+2)+2) = _
    rw [next_index, show k+2=k+1+1 by omega, terms_step]
  have fresh : x ∉ l ↔ ∀ i : ℕ, 1 ≤ i → i < k+3 → a i ≠ x := by
    change x ∉ terms (k+1) ↔ _
    rw [mem_terms]
    push Not
    constructor <;> intro h i hi hu <;> exact h i hi (by omega)
  have count_eq : (x :: l).count x = 1 ↔ x ∉ l := by
    rw [List.count_cons_self]
    simp [List.count_eq_zero]
  have nprev : k+4-1 = k+3 := by omega
  rw [nprev]
  change a (k+4) = p ↔ ∃ q : ℕ, q.Prime ∧ x = q^(p-1) ∧ _
  rw [step]
  change (if (x :: l).count x = 1 then x.divisors.card else (x :: l).count x * x) = p ↔ _
  constructor
  · intro hn
    have hnew : (x :: l).count x = 1 := by
      by_contra hc
      have hmul : (x :: l).count x * x = p := by
        rwa [if_neg hc] at hn
      have hxdvd : x ∣ p := hmul ▸ dvd_mul_left x _
      have hxp := ((Nat.dvd_prime hp).mp hxdvd).resolve_left (by omega)
      have hm := Nat.eq_of_mul_eq_mul_right hp.pos (show (x :: l).count x * p = 1*p by simpa [hxp] using hmul)
      exact hc hm
    have hcard : x.divisors.card = p := by rwa [if_pos hnew] at hn
    obtain ⟨q,hq,hqpow⟩ := prime_divisor_count (show 1 < x by omega) hp hcard
    exact ⟨q,hq,hqpow,fresh.mp (count_eq.mp hnew)⟩
  · rintro ⟨q,hq,hxq,hnew⟩
    have he := count_eq.mpr (fresh.mpr hnew)
    have hc : x.divisors.card = p := hxq ▸ prime_power_divisor_count hp hq
    rwa [if_pos he]

end A355476PrimePredecessor

theorem OMA.solution : OMA.R_oeis_a355476_R1_H3_R1.H1 :=
  A355476PrimePredecessor.solution
