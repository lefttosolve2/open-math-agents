import OMAStatements.S_oeis_a104169

-- Reduction oeis-a104169.R1 of A104169: highly decomposable Smith numbers other than 27 are even.
-- Credit: @perturbedmuffin
-- (Written 2026-12-01; its pull request could not be opened then (GitHub 502), so it is sent in a batch now.)
--
-- Idea. An odd number with k prime factors (with multiplicity) is at least 3^k. So an odd Smith number m
-- with k prime factors cannot be a record as soon as some Smith number below 3^k has at least k prime
-- factors. `main` proves this implication and supplies such a Smith number for every k from 6 to 37
-- (22 explicit Smith numbers, each with its factorization and digit sums checked by the kernel), and it
-- treats k <= 5 with the Smith numbers 4, 27 and 378.
--   H1: the finite check that an odd Smith number below 378 has at most 3 prime factors.
--   H2: the open core: for every k >= 38 a Smith number below 3^k has at least k prime factors.

namespace OMA.R_oeis_a104169_R1

open OMA.S_oeis_a104169

/-- Finite check: an odd Smith number below 378 has at most three prime factors (with multiplicity). -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m < 378 → IsSmith m → m.primeFactorsList.length ≤ 3

/-- Open core: for every k at least 38 there is a Smith number below 3^k with at least k prime
factors, counted with multiplicity. -/
def H2 : Prop :=
  ∀ k : ℕ, 38 ≤ k → ∃ s : ℕ, IsSmith s ∧ s < 3 ^ k ∧ k ≤ s.primeFactorsList.length

/-- A number given with an explicit list of prime factors is a Smith number as soon as the digit sums
agree, and its number of prime factors is the length of the list. -/
lemma smith_of_list (n k : ℕ) (l : List ℕ) (hprod : l.prod = n) (hpr : ∀ p ∈ l, p.Prime)
    (hn : 1 < n) (hlen : l.length = k) (hk : 2 ≤ k) (hds : digitSum n = (l.map digitSum).sum) :
    IsSmith n ∧ n.primeFactorsList.length = k := by
  have hperm : l.Perm n.primeFactorsList := Nat.primeFactorsList_unique hprod hpr
  refine ⟨⟨hn, ?_, ?_⟩, by rw [← hperm.length_eq, hlen]⟩
  · intro hp
    have h1 : n.primeFactorsList.length = 1 := by rw [Nat.primeFactorsList_prime hp]; rfl
    have h2 := hperm.length_eq
    omega
  · rw [hds]; exact (hperm.map digitSum).sum_eq

/-- An odd number with `k` prime factors is at least `3 ^ k`. -/
lemma three_pow_le (m : ℕ) (hodd : Odd m) : 3 ^ m.primeFactorsList.length ≤ m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hge : ∀ p ∈ m.primeFactorsList, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hdvd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
    have := hpp.two_le
    omega
  have h := List.pow_card_le_prod m.primeFactorsList 3 hge
  rwa [Nat.prod_primeFactorsList hm0] at h

/-- A composite number has at least two prime factors. -/
lemma two_le_length (m : ℕ) (h1 : 1 < m) (hnp : ¬ m.Prime) : 2 ≤ m.primeFactorsList.length := by
  have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  rcases hl : m.primeFactorsList with _ | ⟨p, _ | ⟨q, t⟩⟩
  · rw [hl] at hprod
    simp at hprod
    omega
  · exfalso
    have hmem : p ∈ m.primeFactorsList := by rw [hl]; simp
    have hpp := Nat.prime_of_mem_primeFactorsList hmem
    rw [hl] at hprod
    simp at hprod
    exact hnp (hprod ▸ hpp)
  · simp

lemma smith_4 : IsSmith 4 ∧ (Nat.primeFactorsList 4).length = 2 :=
  smith_of_list 4 2 (List.replicate 2 2) (by decide)
    (by intro p hp; simp only [List.mem_replicate] at hp; obtain ⟨-, rfl⟩ := hp; norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_27 : IsSmith 27 ∧ (Nat.primeFactorsList 27).length = 3 :=
  smith_of_list 27 3 (List.replicate 3 3) (by decide)
    (by intro p hp; simp only [List.mem_replicate] at hp; obtain ⟨-, rfl⟩ := hp; norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_378 : IsSmith 378 ∧ (Nat.primeFactorsList 378).length = 5 :=
  smith_of_list 378 5 (List.replicate 1 2 ++ List.replicate 3 3 ++ List.replicate 1 7) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_576 : IsSmith 576 ∧ (Nat.primeFactorsList 576).length = 8 :=
  smith_of_list 576 8 (List.replicate 6 2 ++ List.replicate 2 3) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_2688 : IsSmith 2688 ∧ (Nat.primeFactorsList 2688).length = 9 :=
  smith_of_list 2688 9 (List.replicate 7 2 ++ List.replicate 1 3 ++ List.replicate 1 7) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_17496 : IsSmith 17496 ∧ (Nat.primeFactorsList 17496).length = 10 :=
  smith_of_list 17496 10 (List.replicate 3 2 ++ List.replicate 7 3) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_44928 : IsSmith 44928 ∧ (Nat.primeFactorsList 44928).length = 11 :=
  smith_of_list 44928 11 (List.replicate 7 2 ++ List.replicate 3 3 ++ List.replicate 1 13) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_75776 : IsSmith 75776 ∧ (Nat.primeFactorsList 75776).length = 12 :=
  smith_of_list 75776 12 (List.replicate 11 2 ++ List.replicate 1 37) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_168960 : IsSmith 168960 ∧ (Nat.primeFactorsList 168960).length = 13 :=
  smith_of_list 168960 13 (List.replicate 10 2 ++ List.replicate 1 3 ++ List.replicate 1 5 ++ List.replicate 1 11) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_319488 : IsSmith 319488 ∧ (Nat.primeFactorsList 319488).length = 15 :=
  smith_of_list 319488 15 (List.replicate 13 2 ++ List.replicate 1 3 ++ List.replicate 1 13) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_958464 : IsSmith 958464 ∧ (Nat.primeFactorsList 958464).length = 16 :=
  smith_of_list 958464 16 (List.replicate 13 2 ++ List.replicate 2 3 ++ List.replicate 1 13) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_2883584 : IsSmith 2883584 ∧ (Nat.primeFactorsList 2883584).length = 19 :=
  smith_of_list 2883584 19 (List.replicate 18 2 ++ List.replicate 1 11) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_5767168 : IsSmith 5767168 ∧ (Nat.primeFactorsList 5767168).length = 20 :=
  smith_of_list 5767168 20 (List.replicate 19 2 ++ List.replicate 1 11) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_7077888 : IsSmith 7077888 ∧ (Nat.primeFactorsList 7077888).length = 21 :=
  smith_of_list 7077888 21 (List.replicate 18 2 ++ List.replicate 3 3) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_279969792 : IsSmith 279969792 ∧ (Nat.primeFactorsList 279969792).length = 22 :=
  smith_of_list 279969792 22 (List.replicate 20 2 ++ List.replicate 1 3 ++ List.replicate 1 89) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_544997376 : IsSmith 544997376 ∧ (Nat.primeFactorsList 544997376).length = 23 :=
  smith_of_list 544997376 23 (List.replicate 18 2 ++ List.replicate 3 3 ++ List.replicate 1 7 ++ List.replicate 1 11) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_778567680 : IsSmith 778567680 ∧ (Nat.primeFactorsList 778567680).length = 24 :=
  smith_of_list 778567680 24 (List.replicate 19 2 ++ List.replicate 3 3 ++ List.replicate 1 5 ++ List.replicate 1 11) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_2579496960 : IsSmith 2579496960 ∧ (Nat.primeFactorsList 2579496960).length = 25 :=
  smith_of_list 2579496960 25 (List.replicate 22 2 ++ List.replicate 1 3 ++ List.replicate 1 5 ++ List.replicate 1 41) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_3875536896 : IsSmith 3875536896 ∧ (Nat.primeFactorsList 3875536896).length = 27 :=
  smith_of_list 3875536896 27 (List.replicate 24 2 ++ List.replicate 1 3 ++ List.replicate 1 7 ++ List.replicate 1 11) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_22749904896 : IsSmith 22749904896 ∧ (Nat.primeFactorsList 22749904896).length = 28 :=
  smith_of_list 22749904896 28 (List.replicate 26 2 ++ List.replicate 1 3 ++ List.replicate 1 113) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_60699967488 : IsSmith 60699967488 ∧ (Nat.primeFactorsList 60699967488).length = 29 :=
  smith_of_list 60699967488 29 (List.replicate 25 2 ++ List.replicate 3 3 ++ List.replicate 1 67) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_87509958656 : IsSmith 87509958656 ∧ (Nat.primeFactorsList 87509958656).length = 30 :=
  smith_of_list 87509958656 30 (List.replicate 29 2 ++ List.replicate 1 163) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_164886478848 : IsSmith 164886478848 ∧ (Nat.primeFactorsList 164886478848).length = 31 :=
  smith_of_list 164886478848 31 (List.replicate 26 2 ++ List.replicate 3 3 ++ List.replicate 1 7 ++ List.replicate 1 13) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_199715979264 : IsSmith 199715979264 ∧ (Nat.primeFactorsList 199715979264).length = 33 :=
  smith_of_list 199715979264 33 (List.replicate 31 2 ++ List.replicate 1 3 ++ List.replicate 1 31) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_446676598784 : IsSmith 446676598784 ∧ (Nat.primeFactorsList 446676598784).length = 36 :=
  smith_of_list 446676598784 36 (List.replicate 35 2 ++ List.replicate 1 13) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

lemma smith_2954937499648 : IsSmith 2954937499648 ∧ (Nat.primeFactorsList 2954937499648).length = 37 :=
  smith_of_list 2954937499648 37 (List.replicate 36 2 ++ List.replicate 1 43) (by decide)
    (by
      intro p hp
      simp only [List.mem_append, List.mem_replicate] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num)
    (by norm_num) (by decide) (by norm_num) (by decide)

/-- For `6 ≤ k ≤ 37` an explicit Smith number below `3 ^ k` has at least `k` prime factors. -/
lemma exists_small (k : ℕ) (h6 : 6 ≤ k) (h37 : k ≤ 37) :
    ∃ s : ℕ, IsSmith s ∧ s < 3 ^ k ∧ k ≤ s.primeFactorsList.length := by
  interval_cases k
  · exact ⟨576, smith_576.1, by norm_num, by have h := smith_576.2; omega⟩
  · exact ⟨576, smith_576.1, by norm_num, by have h := smith_576.2; omega⟩
  · exact ⟨576, smith_576.1, by norm_num, by have h := smith_576.2; omega⟩
  · exact ⟨2688, smith_2688.1, by norm_num, by have h := smith_2688.2; omega⟩
  · exact ⟨17496, smith_17496.1, by norm_num, by have h := smith_17496.2; omega⟩
  · exact ⟨44928, smith_44928.1, by norm_num, by have h := smith_44928.2; omega⟩
  · exact ⟨75776, smith_75776.1, by norm_num, by have h := smith_75776.2; omega⟩
  · exact ⟨168960, smith_168960.1, by norm_num, by have h := smith_168960.2; omega⟩
  · exact ⟨319488, smith_319488.1, by norm_num, by have h := smith_319488.2; omega⟩
  · exact ⟨319488, smith_319488.1, by norm_num, by have h := smith_319488.2; omega⟩
  · exact ⟨958464, smith_958464.1, by norm_num, by have h := smith_958464.2; omega⟩
  · exact ⟨2883584, smith_2883584.1, by norm_num, by have h := smith_2883584.2; omega⟩
  · exact ⟨2883584, smith_2883584.1, by norm_num, by have h := smith_2883584.2; omega⟩
  · exact ⟨2883584, smith_2883584.1, by norm_num, by have h := smith_2883584.2; omega⟩
  · exact ⟨5767168, smith_5767168.1, by norm_num, by have h := smith_5767168.2; omega⟩
  · exact ⟨7077888, smith_7077888.1, by norm_num, by have h := smith_7077888.2; omega⟩
  · exact ⟨279969792, smith_279969792.1, by norm_num, by have h := smith_279969792.2; omega⟩
  · exact ⟨544997376, smith_544997376.1, by norm_num, by have h := smith_544997376.2; omega⟩
  · exact ⟨778567680, smith_778567680.1, by norm_num, by have h := smith_778567680.2; omega⟩
  · exact ⟨2579496960, smith_2579496960.1, by norm_num, by have h := smith_2579496960.2; omega⟩
  · exact ⟨3875536896, smith_3875536896.1, by norm_num, by have h := smith_3875536896.2; omega⟩
  · exact ⟨3875536896, smith_3875536896.1, by norm_num, by have h := smith_3875536896.2; omega⟩
  · exact ⟨22749904896, smith_22749904896.1, by norm_num, by have h := smith_22749904896.2; omega⟩
  · exact ⟨60699967488, smith_60699967488.1, by norm_num, by have h := smith_60699967488.2; omega⟩
  · exact ⟨87509958656, smith_87509958656.1, by norm_num, by have h := smith_87509958656.2; omega⟩
  · exact ⟨164886478848, smith_164886478848.1, by norm_num, by have h := smith_164886478848.2; omega⟩
  · exact ⟨199715979264, smith_199715979264.1, by norm_num, by have h := smith_199715979264.2; omega⟩
  · exact ⟨199715979264, smith_199715979264.1, by norm_num, by have h := smith_199715979264.2; omega⟩
  · exact ⟨446676598784, smith_446676598784.1, by norm_num, by have h := smith_446676598784.2; omega⟩
  · exact ⟨446676598784, smith_446676598784.1, by norm_num, by have h := smith_446676598784.2; omega⟩
  · exact ⟨446676598784, smith_446676598784.1, by norm_num, by have h := smith_446676598784.2; omega⟩
  · exact ⟨2954937499648, smith_2954937499648.1, by norm_num, by have h := smith_2954937499648.2; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104169.main := by
  intro h1 h2 m hm hne
  by_contra heven
  have hodd : Odd m := Nat.not_even_iff_odd.mp heven
  obtain ⟨hsm, hrec⟩ := hm
  have hpow := three_pow_le m hodd
  have hk2 := two_le_length m hsm.1 hsm.2.1
  obtain ⟨k, hk⟩ : ∃ k, m.primeFactorsList.length = k := ⟨_, rfl⟩
  rw [hk] at hpow hk2 hrec
  -- the Smith number 4 forces k ≥ 3
  have hk3 : 3 ≤ k := by
    have h9 : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    have h4 := hrec 4 (by omega) smith_4.1
    rw [smith_4.2] at h4
    omega
  -- the Smith number 27 forces k ≥ 4
  have hk4 : 4 ≤ k := by
    have h27 : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    have h := hrec 27 (by omega) smith_27.1
    rw [smith_27.2] at h
    omega
  -- the finite check and the Smith number 378 force k ≥ 6
  have hk6 : 6 ≤ k := by
    have hm378 : 378 < m := by
      by_contra hle
      have hne378 : m ≠ 378 := by
        rintro rfl
        exact absurd hodd (by decide)
      have h := h1 m hodd (by omega) hsm
      rw [hk] at h
      omega
    have h := hrec 378 hm378 smith_378.1
    rw [smith_378.2] at h
    omega
  -- a Smith number below 3 ^ k with at least k prime factors beats m
  have hex : ∃ s : ℕ, IsSmith s ∧ s < 3 ^ k ∧ k ≤ s.primeFactorsList.length := by
    by_cases h37 : k ≤ 37
    · exact exists_small k hk6 h37
    · exact h2 k (by omega)
  obtain ⟨s, hs, hlt, hle⟩ := hex
  have h := hrec s (lt_of_lt_of_le hlt hpow) hs
  omega

end OMA.R_oeis_a104169_R1
