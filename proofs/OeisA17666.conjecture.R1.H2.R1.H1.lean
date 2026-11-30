import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1

namespace OMA.A17666

open ArithmeticFunction Finset

lemma sigma_bound (n : ℕ) :
    sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) ≤ n * ∏ p ∈ n.primeFactors, p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton, prod_singleton,
      sigma_one_apply_prime_pow hp]
    obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have := geom_sum_mul_add c (k + 1)
    simp [pow_succ] at *
    omega
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, hab.primeFactors_mul,
      prod_union hab.disjoint_primeFactors, prod_union hab.disjoint_primeFactors]
    nlinarith [Nat.mul_le_mul iha ihb]

lemma odd_prod (s : Finset ℕ) : (∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1) →
    (∏ j ∈ range s.card, (2 * j + 2)) * ∏ p ∈ s, p ≤
      (∏ j ∈ range s.card, (2 * j + 3)) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro hs
    have hans : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' := fun p hp => hs p (mem_insert_of_mem hp)
    have ha3 := hs a (mem_insert_self a s)
    have hcard : s.card ≤ (a - 3) / 2 := by
      simpa using card_le_card_of_injOn (fun x => (x - 3) / 2) (t := range ((a - 3) / 2))
        (fun x hx => by have := hs' x hx; have := ha x hx; simp; omega)
        (fun x hx y hy h => by have := hs' x hx; have := hs' y hy; simp at h; omega)
    have hstep : (2 * s.card + 2) * a ≤ (2 * s.card + 3) * (a - 1) := by
      obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : 2 * s.card + 2 ≤ d := by omega
      nlinarith
    rw [card_insert_of_notMem hans, prod_range_succ, prod_range_succ,
      prod_insert hans, prod_insert hans]
    nlinarith [Nat.mul_le_mul (ih hs') hstep]

lemma key (b k : ℕ) (hb : 1 < b) (hodd : Odd b) (hk : sigma 1 b = k * b) :
    k * ∏ j ∈ range b.primeFactors.card, (2 * j + 2) ≤ ∏ j ∈ range b.primeFactors.card, (2 * j + 3) := by
  have hbound := sigma_bound b
  rw [hk] at hbound
  have hkey : k * ∏ p ∈ b.primeFactors, (p - 1) ≤ ∏ p ∈ b.primeFactors, p :=
    Nat.le_of_mul_le_mul_left (by linarith) (by omega : 0 < b)
  have h := odd_prod b.primeFactors fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨m, hm⟩ := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
    have := hpp.two_le
    omega
  have hQ : 0 < ∏ p ∈ b.primeFactors, (p - 1) :=
    prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  exact Nat.le_of_mul_le_mul_left
    (by nlinarith [Nat.mul_le_mul_left (∏ j ∈ range b.primeFactors.card, (2 * j + 2)) hkey]) hQ

end OMA.A17666

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1.H1 := by
  intro b k hb hodd hk hc heq
  have := Nat.le_trans (Nat.mul_le_mul_right _ hk) (OMA.A17666.key b k hb hodd heq)
  generalize b.primeFactors.card = r at hc this
  interval_cases r <;> simp [Finset.prod_range_succ] at this
