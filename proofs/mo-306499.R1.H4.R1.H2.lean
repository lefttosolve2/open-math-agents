import OMAReductions.R_mo_306499_R1_H4_R1

-- Step mo-306499.R1.H4.R1.H2: hypothesis H2 of reduction mo-306499.R1.H4.R1
-- Credit: @StefanSpengler
-- H2 := ∀ f : ℕ → ℕ, (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) → f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) → ∀ n : ℕ, 1 < n → (∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ a g q : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g ∧ q.Prime ∧ q ∣ g ∧ ¬ q ∣ a) → ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-!
# Descent of the power in the exp-divisor game

If a prime `q` divides the power `g` but not the root `a`, then in the product over
`g.divisors ∪ g.properDivisors.image (a ^ ·)` only the divisors of `g` contribute to the exponent
of `q` (overlaps or not). That exponent is `τ(g) * v_q(g) / 2`, strictly between `0` and `g`, and
the next power divides it. So if this happens at every step from some point on, the powers
decrease forever, which is absurd unless the orbit repeats.
-/

namespace OMA.Aux_mo_306499_R1_H4_R1_H2

open Finset

theorem nonpow_two : ∀ b k : ℕ, b ^ k = 2 → k = 1 := fun _ _ h =>
  (Nat.prime_two.pow_eq_iff.mp h).2

/-- A number that is not a perfect power is at least `2`. -/
theorem two_le_of_nonpow {a : ℕ} (ha : ∀ b k : ℕ, b ^ k = a → k = 1) : 2 ≤ a := by
  by_contra h
  have h01 : a = 0 ∨ a = 1 := by omega
  rcases h01 with rfl | rfl
  · have := ha 0 2 (by norm_num)
    omega
  · have := ha 1 2 (by norm_num)
    omega

theorem mul_succ_lt_two_pow (k : ℕ) : k * (k + 1) < 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h3 : k < 2 ^ k := Nat.lt_two_pow_self
    have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h5 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    nlinarith

theorem card_divisors_pow_mul_lt {q k m : ℕ} (hq : q.Prime) (hm : 0 < m)
    (hcop : Nat.Coprime (q ^ k) m) :
    (q ^ k * m).divisors.card * k < 2 * (q ^ k * m) := by
  have hcard : (q ^ k * m).divisors.card = (k + 1) * m.divisors.card := by
    rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hq, card_map, card_range]
  have hle : m.divisors.card ≤ m := Nat.card_divisors_le_self m
  have h2 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
  have h3 := mul_succ_lt_two_pow k
  rw [hcard]
  calc (k + 1) * m.divisors.card * k ≤ (k + 1) * m * k := by gcongr
    _ = k * (k + 1) * m := by ring
    _ < 2 ^ (k + 1) * m := Nat.mul_lt_mul_of_pos_right h3 hm
    _ = 2 * (2 ^ k * m) := by ring
    _ ≤ 2 * (q ^ k * m) := by gcongr

/-- `τ(g) * v_q(g) < 2 * g`. -/
theorem card_divisors_mul_factorization_lt {g q : ℕ} (hq : q.Prime) (hg : g ≠ 0) :
    g.divisors.card * g.factorization q < 2 * g := by
  have hgm : q ^ g.factorization q * (g / q ^ g.factorization q) = g :=
    Nat.ordProj_mul_ordCompl_eq_self g q
  have hcop : Nat.Coprime (q ^ g.factorization q) (g / q ^ g.factorization q) :=
    (Nat.coprime_ordCompl hq hg).pow_left _
  have hm0 : 0 < g / q ^ g.factorization q := by
    rcases Nat.eq_zero_or_pos (g / q ^ g.factorization q) with h | h
    · rw [h, mul_zero] at hgm
      exact absurd hgm.symm hg
    · exact h
  have h := card_divisors_pow_mul_lt hq hm0 hcop
  rwa [hgm] at h

theorem prod_divisors_sq (g : ℕ) :
    (∏ d ∈ g.divisors, d) * (∏ d ∈ g.divisors, d) = g ^ g.divisors.card := by
  have h := Nat.prod_div_divisors g (fun d => d)
  calc (∏ d ∈ g.divisors, d) * (∏ d ∈ g.divisors, d)
      = (∏ d ∈ g.divisors, g / d) * (∏ d ∈ g.divisors, d) := by rw [h]
    _ = ∏ d ∈ g.divisors, (g / d * d) := Finset.prod_mul_distrib.symm
    _ = ∏ _d ∈ g.divisors, g :=
        Finset.prod_congr rfl (fun d hd => Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd))
    _ = g ^ g.divisors.card := Finset.prod_const g

/-- For a prime `q ∣ g`, the exponent of `q` in the product of the divisors of `g` lies strictly
between `0` and `g`. -/
theorem factorization_prod_divisors {g q : ℕ} (hq : q.Prime) (hg : g ≠ 0) (hqg : q ∣ g) :
    0 < (∏ d ∈ g.divisors, d).factorization q ∧ (∏ d ∈ g.divisors, d).factorization q < g := by
  have hP0 : (∏ d ∈ g.divisors, d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun d hd => (Nat.pos_of_mem_divisors hd).ne')
  have h := congrArg (fun x => x.factorization q) (prod_divisors_sq g)
  simp only [Nat.factorization_mul hP0 hP0, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at h
  have hv : 0 < g.factorization q := hq.factorization_pos_of_dvd hg hqg
  have hc : 0 < g.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg⟩
  have hlt := card_divisors_mul_factorization_lt hq hg
  have hpos : 0 < g.divisors.card * g.factorization q := Nat.mul_pos hc hv
  generalize g.divisors.card * g.factorization q = X at h hlt hpos
  constructor <;> omega

/-- If `q` does not divide `a`, only the divisors of `g` carry the prime `q` in the product over
the union. -/
theorem factorization_union {a g q : ℕ} (ha : a ≠ 0) (hqa : ¬ q ∣ a) :
    (∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x).factorization q
      = (∏ d ∈ g.divisors, d).factorization q := by
  have hnz : ∀ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x ≠ 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.pos_of_mem_divisors h).ne'
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h
      exact pow_ne_zero _ ha
  have hnz2 : ∀ x ∈ g.divisors, x ≠ 0 := fun x hx => (Nat.pos_of_mem_divisors hx).ne'
  rw [Nat.factorization_prod hnz, Nat.factorization_prod hnz2, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro x hx hx'
  rcases Finset.mem_union.mp hx with h | h
  · exact absurd h hx'
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hqa,
      smul_zero]

end OMA.Aux_mo_306499_R1_H4_R1_H2

open OMA.Aux_mo_306499_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H2 := by
  intro f hF n _ hK
  obtain ⟨K, hK⟩ := hK
  have hf1 : f 1 = 1 := by
    have h := hF 2 0 nonpow_two
    simpa using h
  by_contra hcon
  have hne : ∀ k p : ℕ, 0 < p → f^[k + p] n ≠ f^[k] n := fun k p hp h => hcon ⟨k, p, hp, h⟩
  have hne1 : ∀ k, f^[k] n ≠ 1 := by
    intro k h
    apply hne k 1 one_pos
    rw [Function.iterate_succ_apply', h, hf1]
  have hall : ∀ i, ∃ a g q : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[K + i] n = a ^ g ∧
      q.Prime ∧ q ∣ g ∧ ¬ q ∣ a := fun i => hK (K + i) (Nat.le_add_right K i)
  choose a g q ha heq hq hqg hqa using hall
  have hg0 : ∀ i, g i ≠ 0 := by
    intro i h0
    apply hne1 (K + i)
    rw [heq, h0, pow_zero]
  have hdesc : ∀ i, g (i + 1) < g i := by
    intro i
    have h1 : f^[K + (i + 1)] n
        = ∏ x ∈ (g i).divisors ∪ (g i).properDivisors.image (fun e => a i ^ e), x := by
      rw [← add_assoc, Function.iterate_succ_apply', heq i, hF (a i) (g i) (ha i)]
    have ha0 : a i ≠ 0 := by
      have := two_le_of_nonpow (ha i)
      omega
    have h2 := factorization_union (g := g i) ha0 (hqa i)
    obtain ⟨hpos, hlt⟩ := factorization_prod_divisors (hq i) (hg0 i) (hqg i)
    have h3 : (a (i + 1) ^ g (i + 1)).factorization (q i)
        = (∏ d ∈ (g i).divisors, d).factorization (q i) := by
      rw [← heq (i + 1), h1, h2]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h3
    have hdvd : g (i + 1) ∣ (∏ d ∈ (g i).divisors, d).factorization (q i) := ⟨_, h3.symm⟩
    exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) hlt
  have hbound : ∀ i, g i + i ≤ g 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hdesc i
      omega
  have := hbound (g 0 + 1)
  omega
