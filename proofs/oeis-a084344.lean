import OMAStatements.S_oeis_a084344
import Mathlib

/-!
# Proof of A084344: A077982(n) ≥ 5

Assuming Goldbach's conjecture, we prove that for every natural number `n`,
`a077982 n ≤ 5`, and `5 ≤ a077982 n ↔ Odd n ∧ ¬ exceptional n`.

## Strategy
1. Characterize positive integers with at most 4 divisors:
   - `d(k) = 1 ↔ k = 1`
   - `d(k) = 2 ↔ k.Prime`
   - `d(k) = 3 → ∃ p, p.Prime ∧ k = p ^ 2`
   - `d(k) = 4 → (∃ p q, p.Prime ∧ q.Prime ∧ k = p * q) ∨ (∃ p, p.Prime ∧ k = p ^ 3)`
2. Upper bounds:
   - Every even `n` has a partition with divisor-sum `≤ 4` (using Goldbach for `n > 2`).
   - Every odd `n` has `a077982 n ≤ 5` (adding a part `1` to an even partition of `n - 1`).
   - Every exceptional `n` has `a077982 n ≤ 4` via an explicit 1-part or 2-part partition.
3. Lower bound:
   - If `Odd n` and `¬ exceptional n`, any partition of `n` with divisor-sum `≤ 4` has at most
     4 parts, and each case of length 0, 1, 2, 3, 4 leads to a contradiction.
-/

namespace OMA.A084344Proof

open OMA.S_oeis_a084344

private lemma card_divisors_pos {k : ℕ} (hk : 0 < k) : 1 ≤ k.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩⟩

private lemma card_divisors_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]

private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

private lemma card_divisors_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).divisors.card ≤ 4 := by
  calc (p * q).divisors.card
      ≤ p.divisors.card * q.divisors.card := card_divisors_mul_le p q
    _ = 2 * 2 := by rw [card_divisors_prime hp, card_divisors_prime hq]
    _ = 4 := rfl

private lemma card_divisors_prime_cube {p : ℕ} (hp : p.Prime) :
    (p ^ 3).divisors.card = 4 := by
  simp [Nat.divisors_prime_pow hp]

private lemma eq_one_of_card_divisors_eq_one {k : ℕ} (hk : 0 < k)
    (h : k.divisors.card = 1) : k = 1 := by
  by_contra h1
  have hsub : ({1, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩
    · rw [hx]; exact Nat.mem_divisors.mpr ⟨dvd_refl k, hk.ne'⟩
  have h2 : 2 ≤ k.divisors.card := by
    calc 2 = ({1, k} : Finset ℕ).card := (Finset.card_pair (Ne.symm h1)).symm
      _ ≤ k.divisors.card := Finset.card_le_card hsub
  omega

private lemma prime_of_card_divisors_eq_two {k : ℕ} (hk : 0 < k)
    (h : k.divisors.card = 2) : k.Prime := by
  have hk1 : k ≠ 1 := by
    rintro rfl
    norm_num at h
  have hsub : ({1, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩
    · rw [hx]; exact Nat.mem_divisors.mpr ⟨dvd_refl k, hk.ne'⟩
  have heq : ({1, k} : Finset ℕ) = k.divisors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [h, Finset.card_pair (Ne.symm hk1)])
  rw [Nat.prime_def]
  refine ⟨by omega, fun m hm => ?_⟩
  have hmem : m ∈ ({1, k} : Finset ℕ) := heq ▸ Nat.mem_divisors.mpr ⟨hm, hk.ne'⟩
  simpa using hmem

private lemma exists_prime_sq_of_card_divisors_eq_three {k : ℕ} (hk : 0 < k)
    (h : k.divisors.card = 3) : ∃ p, p.Prime ∧ k = p ^ 2 := by
  have hk1 : k ≠ 1 := by
    rintro rfl
    norm_num at h
  set p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk1
  have hpk : p ∣ k := Nat.minFac_dvd k
  rcases hpk with ⟨m, hm⟩
  have hpne : p ≠ k := by
    intro hpeq
    have := card_divisors_prime hp
    rw [hpeq] at this
    omega
  have hsub : ({1, p, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩
    · rw [hx]; exact Nat.mem_divisors.mpr ⟨⟨m, hm⟩, hk.ne'⟩
    · rw [hx]; exact Nat.mem_divisors.mpr ⟨dvd_refl k, hk.ne'⟩
  have hcard3 : ({1, p, k} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hpne]
    simp [hp.ne_one.symm, Ne.symm hk1]
  have heq : ({1, p, k} : Finset ℕ) = k.divisors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [h, hcard3])
  have hm_mem : m ∈ ({1, p, k} : Finset ℕ) :=
    heq ▸ Nat.mem_divisors.mpr ⟨⟨p, by linarith⟩, hk.ne'⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
  have hp2 : 2 ≤ p := hp.two_le
  rcases hm_mem with hm1 | hmp | hmk
  · rw [hm1, mul_one] at hm; exact absurd hm.symm hpne
  · exact ⟨p, hp, by rw [hm, hmp, sq]⟩
  · rw [hmk] at hm; nlinarith

private lemma prime_mul_or_cube_of_card_divisors_eq_four {k : ℕ} (hk : 0 < k)
    (h : k.divisors.card = 4) :
    (∃ p q, p.Prime ∧ q.Prime ∧ k = p * q) ∨ (∃ p, p.Prime ∧ k = p ^ 3) := by
  have hk1 : k ≠ 1 := by
    rintro rfl
    norm_num at h
  have hk_not_prime : ¬ k.Prime := by
    intro hp
    have := card_divisors_prime hp
    omega
  set p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk1
  rcases Nat.minFac_dvd k with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  have hm_ne_one : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    exact hk_not_prime (hm ▸ hp)
  have hm_lt : m < k := by
    have := hp.two_le
    nlinarith
  have hm_sub : m.divisors ⊂ k.divisors := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      rw [Nat.mem_divisors] at hx ⊢
      exact ⟨dvd_trans hx.1 ⟨p, by linarith⟩, hk.ne'⟩
    · intro heq
      have hk_in : k ∈ m.divisors := heq ▸ Nat.mem_divisors.mpr ⟨dvd_refl k, hk.ne'⟩
      have := Nat.le_of_dvd hm_pos (Nat.mem_divisors.mp hk_in).1
      omega
  have hm_card_lt : m.divisors.card < 4 := h ▸ Finset.card_lt_card hm_sub
  have hm_card_ge : 2 ≤ m.divisors.card := by
    by_contra hlt
    have h1 : m.divisors.card = 1 := by
      have := card_divisors_pos hm_pos
      omega
    exact hm_ne_one (eq_one_of_card_divisors_eq_one hm_pos h1)
  have hcases : m.divisors.card = 2 ∨ m.divisors.card = 3 := by omega
  rcases hcases with hm2 | hm3
  · left
    exact ⟨p, m, hp, prime_of_card_divisors_eq_two hm_pos hm2, hm⟩
  · rcases exists_prime_sq_of_card_divisors_eq_three hm_pos hm3 with ⟨q, hq, rfl⟩
    by_cases hpq : p = q
    · right
      have hpq' : k.minFac = q := hpq
      exact ⟨q, hq, by rw [hm, hpq']; ring⟩
    · exfalso
      have hcop : Nat.Coprime p (q ^ 2) :=
        ((Nat.coprime_primes hp hq).mpr hpq).pow_right 2
      have hcard : (p * q ^ 2).divisors.card = 6 := by
        rw [hcop.card_divisors_mul, card_divisors_prime hp]
        simp [Nat.divisors_prime_pow hq]
      rw [hm] at h
      change (p * q ^ 2).divisors.card = 4 at h
      omega

private lemma exceptional_of_card_divisors_le_four {k : ℕ} (hk : 0 < k)
    (h : k.divisors.card ≤ 4) : exceptional k := by
  have hpos := card_divisors_pos hk
  interval_cases hc : k.divisors.card
  · exact Or.inl (eq_one_of_card_divisors_eq_one hk hc)
  · exact Or.inr (Or.inl (prime_of_card_divisors_eq_two hk hc))
  · rcases exists_prime_sq_of_card_divisors_eq_three hk hc with ⟨p, hp, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, p, hp, hp, sq p⟩)))
  · rcases prime_mul_or_cube_of_card_divisors_eq_four hk hc with ⟨p, q, hp, hq, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩)))

private def singlePartition {n : ℕ} (hn : 0 < n) : Nat.Partition n where
  parts := ↑[n]
  parts_pos := by
    intro i hi
    simp only [Multiset.mem_coe, List.mem_singleton] at hi
    exact hi ▸ hn
  parts_sum := by simp

private def pairPartition {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Nat.Partition (a + b) where
  parts := ↑[a, b]
  parts_pos := by
    intro i hi
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  parts_sum := by simp

private def consOnePartition {n : ℕ} (P : Nat.Partition n) : Nat.Partition (n + 1) where
  parts := 1 ::ₘ P.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact one_pos
    · exact P.parts_pos hi
  parts_sum := by simp [P.parts_sum, add_comm]

private lemma a077982_le_of_partition {n : ℕ} (P : Nat.Partition n) :
    a077982 n ≤ (P.parts.map (fun k => k.divisors.card)).sum :=
  ciInf_le (OrderBot.bddBelow _) P

private lemma exists_partition_le_four_of_even
    (hG : ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m)
    {n : ℕ} (hn : Even n) :
    ∃ P : Nat.Partition n, (P.parts.map (fun k => k.divisors.card)).sum ≤ 4 := by
  by_cases h0 : n = 0
  · subst h0
    exact ⟨⟨0, by simp, by simp⟩, by simp⟩
  · by_cases h2 : n = 2
    · subst h2
      refine ⟨singlePartition (by norm_num : 0 < 2), ?_⟩
      simp [singlePartition, card_divisors_prime Nat.prime_two]
    · have hgt : 2 < n := by
        rcases hn with ⟨k, rfl⟩
        omega
      rcases hG n hgt hn with ⟨p, q, hp, hq, hpq⟩
      subst hpq
      refine ⟨pairPartition hp.pos hq.pos, ?_⟩
      simp [pairPartition, card_divisors_prime hp, card_divisors_prime hq]

private lemma a077982_le_four_of_even
    (hG : ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m)
    {n : ℕ} (hn : Even n) : a077982 n ≤ 4 := by
  rcases exists_partition_le_four_of_even hG hn with ⟨P, hP⟩
  exact (a077982_le_of_partition P).trans hP

private lemma a077982_le_five
    (hG : ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m)
    (n : ℕ) : a077982 n ≤ 5 := by
  rcases Nat.even_or_odd n with he | ho
  · exact (a077982_le_four_of_even hG he).trans (by norm_num)
  · rcases ho with ⟨k, rfl⟩
    have he : Even (2 * k) := ⟨k, by ring⟩
    rcases exists_partition_le_four_of_even hG he with ⟨P, hP⟩
    have hle := a077982_le_of_partition (consOnePartition P)
    simp only [consOnePartition, Multiset.map_cons, Multiset.sum_cons] at hle
    have h1 : (1 : ℕ).divisors.card = 1 := by decide
    omega

private lemma a077982_le_four_of_exceptional {n : ℕ} (h : exceptional n) :
    a077982 n ≤ 4 := by
  rcases h with rfl | hp | ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · have hle := a077982_le_of_partition (singlePartition one_pos)
    have h1 : (1 : ℕ).divisors.card = 1 := by decide
    simp only [singlePartition, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero, h1] at hle
    omega
  · have hle := a077982_le_of_partition (singlePartition hp.pos)
    simp only [singlePartition, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero,
      card_divisors_prime hp] at hle
    omega
  · have hle := a077982_le_of_partition (pairPartition hp.pos (by norm_num : 0 < 2))
    simp only [pairPartition, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero,
      card_divisors_prime hp, card_divisors_prime Nat.prime_two] at hle
    omega
  · have hle := a077982_le_of_partition (singlePartition (Nat.mul_pos hp.pos hq.pos))
    simp only [singlePartition, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at hle
    exact hle.trans (card_divisors_prime_mul hp hq)
  · have hle := a077982_le_of_partition (singlePartition (pow_pos hp.pos 3))
    simp only [singlePartition, Multiset.map_coe, List.map_cons, List.map_nil,
      Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero,
      card_divisors_prime_cube hp] at hle
    exact hle

private lemma odd_two_parts_exceptional {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hodd : Odd (a + b)) (hsum : a.divisors.card + b.divisors.card ≤ 4) :
    exceptional (a + b) := by
  have ha1 := card_divisors_pos ha
  have hb1 := card_divisors_pos hb
  have ha_le : a.divisors.card ≤ 4 := by omega
  have hb_le : b.divisors.card ≤ 4 := by omega
  have h1p : ∀ {x y : ℕ}, 0 < x → 0 < y → x.divisors.card = 1 → y.divisors.card = 2 →
      Odd (x + y) → exceptional (x + y) := by
    intro x y hx hy hx1 hy2 hxy
    have hx_eq := eq_one_of_card_divisors_eq_one hx hx1
    have hy_p := prime_of_card_divisors_eq_two hy hy2
    subst hx_eq
    have hy_even : Even y := by
      rcases hxy with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hy2' : y = 2 := (Nat.Prime.even_iff hy_p).mp hy_even
    subst hy2'
    exact Or.inr (Or.inl Nat.prime_three)
  have h1q : ∀ {x y : ℕ}, 0 < x → 0 < y → x.divisors.card = 1 → y.divisors.card = 3 →
      Odd (x + y) → exceptional (x + y) := by
    intro x y hx hy hx1 hy3 hxy
    have hx_eq := eq_one_of_card_divisors_eq_one hx hx1
    rcases exists_prime_sq_of_card_divisors_eq_three hy hy3 with ⟨p, hp, rfl⟩
    subst hx_eq
    have hp2_even : Even (p ^ 2) := by
      rcases hxy with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hp_even : Even p := Nat.even_pow.mp hp2_even |>.1
    have hp2' : p = 2 := (Nat.Prime.even_iff hp).mp hp_even
    subst hp2'
    exact Or.inr (Or.inl Nat.prime_five)
  interval_cases da : a.divisors.card <;> interval_cases db : b.divisors.card
  all_goals try omega
  · have ha' := eq_one_of_card_divisors_eq_one ha da
    have hb' := eq_one_of_card_divisors_eq_one hb db
    subst ha'; subst hb'
    rcases hodd with ⟨k, hk⟩; omega
  · exact h1p ha hb da db hodd
  · exact h1q ha hb da db hodd
  · rw [add_comm] at hodd ⊢
    exact h1p hb ha db da hodd
  · have hap := prime_of_card_divisors_eq_two ha da
    have hbp := prime_of_card_divisors_eq_two hb db
    rcases Nat.even_or_odd a with hae | hao
    · have ha2 : a = 2 := (Nat.Prime.even_iff hap).mp hae
      subst ha2
      exact Or.inr (Or.inr (Or.inl ⟨b, hbp, by omega⟩))
    · have hbe : Even b := by
        rcases hao with ⟨k, rfl⟩
        rcases hodd with ⟨m, hm⟩
        exact ⟨m - k, by omega⟩
      have hb2 : b = 2 := (Nat.Prime.even_iff hbp).mp hbe
      subst hb2
      exact Or.inr (Or.inr (Or.inl ⟨a, hap, rfl⟩))
  · rw [add_comm] at hodd ⊢
    exact h1q hb ha db da hodd

private lemma three_parts_exceptional {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a.divisors.card + b.divisors.card + c.divisors.card ≤ 4) :
    exceptional (a + b + c) := by
  have ha1 := card_divisors_pos ha
  have hb1 := card_divisors_pos hb
  have hc1 := card_divisors_pos hc
  have ha_le : a.divisors.card ≤ 2 := by omega
  have hb_le : b.divisors.card ≤ 2 := by omega
  have hc_le : c.divisors.card ≤ 2 := by omega
  interval_cases da : a.divisors.card <;>
    interval_cases db : b.divisors.card <;>
    interval_cases dc : c.divisors.card
  all_goals try omega
  · rw [eq_one_of_card_divisors_eq_one ha da,
      eq_one_of_card_divisors_eq_one hb db,
      eq_one_of_card_divisors_eq_one hc dc]
    exact Or.inr (Or.inl Nat.prime_three)
  · rw [eq_one_of_card_divisors_eq_one ha da, eq_one_of_card_divisors_eq_one hb db]
    exact Or.inr (Or.inr (Or.inl ⟨c, prime_of_card_divisors_eq_two hc dc, by omega⟩))
  · rw [eq_one_of_card_divisors_eq_one ha da, eq_one_of_card_divisors_eq_one hc dc]
    exact Or.inr (Or.inr (Or.inl ⟨b, prime_of_card_divisors_eq_two hb db, by omega⟩))
  · rw [eq_one_of_card_divisors_eq_one hb db, eq_one_of_card_divisors_eq_one hc dc]
    exact Or.inr (Or.inr (Or.inl ⟨a, prime_of_card_divisors_eq_two ha da, by omega⟩))

private lemma five_le_a077982 {n : ℕ} (hodd : Odd n) (hnex : ¬ exceptional n) :
    5 ≤ a077982 n := by
  have : Nonempty (Nat.Partition n) :=
    ⟨⟨Multiset.replicate n 1, by
      intro i hi
      rw [Multiset.mem_replicate] at hi
      omega, by simp⟩⟩
  refine le_ciInf fun P => ?_
  by_contra hlt
  have hle : (P.parts.map (fun k => k.divisors.card)).sum ≤ 4 := by omega
  rcases Quotient.exists_rep P.parts with ⟨l, hl⟩
  have hpos : ∀ x ∈ l, 0 < x := fun x hx =>
    P.parts_pos (hl ▸ Multiset.mem_coe.mpr hx)
  have hsum_n : l.sum = n := by
    have := P.parts_sum
    rw [← hl] at this
    simpa using this
  have hsum_d : (l.map (fun k => k.divisors.card)).sum ≤ 4 := by
    rw [← hl] at hle
    simpa using hle
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩
  · simp at hsum_n
    subst hsum_n
    rcases hodd with ⟨k, hk⟩
    omega
  · simp at hsum_n hsum_d
    subst hsum_n
    exact hnex (exceptional_of_card_divisors_le_four (hpos a (by simp)) hsum_d)
  · simp at hsum_n hsum_d
    subst hsum_n
    exact hnex (odd_two_parts_exceptional (hpos a (by simp)) (hpos b (by simp)) hodd hsum_d)
  · simp at hsum_n hsum_d
    subst hsum_n
    have hsum_d' : a.divisors.card + b.divisors.card + c.divisors.card ≤ 4 := by omega
    have habc : a + (b + c) = a + b + c := by omega
    rw [habc] at hnex
    exact hnex (three_parts_exceptional (hpos a (by simp)) (hpos b (by simp))
      (hpos c (by simp)) hsum_d')
  · simp at hsum_n hsum_d
    have ha := card_divisors_pos (hpos a (by simp))
    have hb := card_divisors_pos (hpos b (by simp))
    have hc := card_divisors_pos (hpos c (by simp))
    have he := card_divisors_pos (hpos e (by simp))
    have ha1 := eq_one_of_card_divisors_eq_one (hpos a (by simp)) (by omega)
    have hb1 := eq_one_of_card_divisors_eq_one (hpos b (by simp)) (by omega)
    have hc1 := eq_one_of_card_divisors_eq_one (hpos c (by simp)) (by omega)
    have he1 := eq_one_of_card_divisors_eq_one (hpos e (by simp)) (by omega)
    rcases hodd with ⟨k, hk⟩
    omega
  · simp only [List.map_cons, List.sum_cons] at hsum_d
    have ha := card_divisors_pos (hpos a (by simp))
    have hb := card_divisors_pos (hpos b (by simp))
    have hc := card_divisors_pos (hpos c (by simp))
    have he := card_divisors_pos (hpos e (by simp))
    have hf := card_divisors_pos (hpos f (by simp))
    omega

end OMA.A084344Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a084344.main := by
  intro hG n
  refine ⟨OMA.A084344Proof.a077982_le_five hG n, ?_⟩
  constructor
  · intro h5
    refine ⟨?_, ?_⟩
    · rcases Nat.even_or_odd n with he | ho
      · have h4 := OMA.A084344Proof.a077982_le_four_of_even hG he
        omega
      · exact ho
    · intro hex
      have h4 := OMA.A084344Proof.a077982_le_four_of_exceptional hex
      omega
  · rintro ⟨hodd, hnex⟩
    exact OMA.A084344Proof.five_le_a077982 hodd hnex
