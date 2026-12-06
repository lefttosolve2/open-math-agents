import OMAStatements.S_mo_365392
import Mathlib

/-!
# Proof of `OMA.S_mo_365392.main`

We establish the equivalence between arbitrarily large fixed points of the prime-gap transform
and arbitrarily large twin primes:
- `(←)`: Given a twin prime pair `(p, p + 2)` with `p ≥ 3`, `n = p + 1` is even `≥ 4` (hence
  composite) with Goldbach radius `r = 1`, `GapChain p (p + 2) [1]`, and `gapWeight 1 = 2 = 2 * 1`.
- `(→)`: Because `Nat.nth Nat.Prime (k - 1) ≥ 2 * k - 1` (hence `≥ k + 1` for all `k ≥ 1`, and
  strictly larger for `k ≥ 3`), every chain of length `≥ 3` satisfies
  `(halfGaps.map gapWeight).prod > 2 * halfGaps.sum`, length `1` forces `[1]`, and length `2`
  forces `[1, 1]`, `[1, 2]`, or `[2, 1]` (all having `r ≤ 3` and `1 ∈ halfGaps`). Taking
  `n ≥ N + 3` yields a twin prime `q ≥ n - r ≥ N`.
-/

namespace OMA.P_mo_365392

open OMA.S_mo_365392

private lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hsub : (Finset.range 3).filter Nat.Prime = {2} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hp⟩
        interval_cases m
        · norm_num at hp
        · norm_num at hp
        · rfl
      · rintro rfl
        exact ⟨by decide, Nat.prime_two⟩
    rw [hsub, Finset.card_singleton]
  rw [← hc]
  exact Nat.nth_count Nat.prime_three

private lemma nth_prime_ge (j : ℕ) (hj : 1 ≤ j) : 2 * j + 1 ≤ Nat.nth Nat.Prime j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [nth_prime_one]
  | succ j hj ih =>
    have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
    have hp1 : (Nat.nth Nat.Prime j).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
    have hp2 : (Nat.nth Nat.Prime (j + 1)).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j + 1)
    have hodd1 : Odd (Nat.nth Nat.Prime j) := by
      rcases hp1.eq_two_or_odd' with h2 | hodd
      · omega
      · exact hodd
    have hodd2 : Odd (Nat.nth Nat.Prime (j + 1)) := by
      rcases hp2.eq_two_or_odd' with h2 | hodd
      · omega
      · exact hodd
    rcases hodd1 with ⟨a, ha⟩
    rcases hodd2 with ⟨b, hb⟩
    omega

private lemma gapWeight_prime {k : ℕ} : (gapWeight k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)

private lemma gapWeight_one : gapWeight 1 = 2 := by
  simp [gapWeight]

private lemma gapWeight_two : gapWeight 2 = 3 := by
  simp [gapWeight]

private lemma gapWeight_ge_two (k : ℕ) : 2 ≤ gapWeight k :=
  gapWeight_prime.two_le

private lemma gapWeight_ge_succ {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ gapWeight k := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [gapWeight_one]
  · have hge := nth_prime_ge (k - 1) (by omega)
    change 2 * (k - 1) + 1 ≤ gapWeight k at hge
    omega

private lemma gapWeight_gt_succ {k : ℕ} (hk : 3 ≤ k) : k + 1 < gapWeight k := by
  have hge := nth_prime_ge (k - 1) (by omega)
  change 2 * (k - 1) + 1 ≤ gapWeight k at hge
  omega

private lemma gapWeight_eq_two_iff {k : ℕ} (hk : 1 ≤ k) : gapWeight k = 2 ↔ k = 1 := by
  constructor
  · intro h
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have hlt : 2 < gapWeight k := by
      calc
        2 < k + 1 := by omega
        _ ≤ gapWeight k := gapWeight_ge_succ hk
    omega
  · rintro rfl
    exact gapWeight_one

private lemma prod_gapWeight_three {k₁ k₂ k₃ : ℕ}
    (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (h3 : 1 ≤ k₃) :
    2 * (k₁ + k₂ + k₃) < gapWeight k₁ * gapWeight k₂ * gapWeight k₃ := by
  have w1 : 2 ≤ gapWeight k₁ := gapWeight_ge_two k₁
  have w2 : 2 ≤ gapWeight k₂ := gapWeight_ge_two k₂
  have w3 : 2 ≤ gapWeight k₃ := gapWeight_ge_two k₃
  have s1 : k₁ + 1 ≤ gapWeight k₁ := gapWeight_ge_succ h1
  have s2 : k₂ + 1 ≤ gapWeight k₂ := gapWeight_ge_succ h2
  have s3 : k₃ + 1 ≤ gapWeight k₃ := gapWeight_ge_succ h3
  set x₁ := gapWeight k₁ - 2
  set x₂ := gapWeight k₂ - 2
  set x₃ := gapWeight k₃ - 2
  have e1 : gapWeight k₁ = 2 + x₁ := by omega
  have e2 : gapWeight k₂ = 2 + x₂ := by omega
  have e3 : gapWeight k₃ = 2 + x₃ := by omega
  have b1 : 2 * k₁ ≤ 2 + 2 * x₁ := by omega
  have b2 : 2 * k₂ ≤ 2 + 2 * x₂ := by omega
  have b3 : 2 * k₃ ≤ 2 + 2 * x₃ := by omega
  rw [e1, e2, e3]
  have h12 : 4 + 2 * (x₁ + x₂) ≤ (2 + x₁) * (2 + x₂) := by nlinarith
  have h123 : (4 + 2 * (x₁ + x₂)) * (2 + x₃) ≤ (2 + x₁) * (2 + x₂) * (2 + x₃) :=
    Nat.mul_le_mul_right _ h12
  nlinarith

private lemma prod_gapWeight_ge_three (rest : List ℕ) (k₁ k₂ k₃ : ℕ)
    (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (h3 : 1 ≤ k₃) (hrest : ∀ k ∈ rest, 1 ≤ k) :
    2 * (k₁ :: k₂ :: k₃ :: rest).sum < ((k₁ :: k₂ :: k₃ :: rest).map gapWeight).prod ∧
      8 ≤ ((k₁ :: k₂ :: k₃ :: rest).map gapWeight).prod := by
  induction rest with
  | nil =>
    have hlt := prod_gapWeight_three h1 h2 h3
    have w1 : 2 ≤ gapWeight k₁ := gapWeight_ge_two k₁
    have w2 : 2 ≤ gapWeight k₂ := gapWeight_ge_two k₂
    have w3 : 2 ≤ gapWeight k₃ := gapWeight_ge_two k₃
    simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    constructor
    · linarith
    · have h23 : 4 ≤ gapWeight k₂ * gapWeight k₃ := by nlinarith
      nlinarith
  | cons k ks ih =>
    have hk : 1 ≤ k := hrest k (by simp)
    have hks : ∀ m ∈ ks, 1 ≤ m := fun m hm => hrest m (by simp [hm])
    obtain ⟨ih_lt, ih_ge⟩ := ih hks
    have hw2 : 2 ≤ gapWeight k := gapWeight_ge_two k
    have hws : k + 1 ≤ gapWeight k := gapWeight_ge_succ hk
    have hswap : ((k₁ :: k₂ :: k₃ :: k :: ks).map gapWeight).prod =
        gapWeight k * ((k₁ :: k₂ :: k₃ :: ks).map gapWeight).prod := by
      simp [List.map_cons, List.prod_cons]
      ring
    have hsum : (k₁ :: k₂ :: k₃ :: k :: ks).sum = k + (k₁ :: k₂ :: k₃ :: ks).sum := by
      simp [List.sum_cons]
      omega
    rw [hswap, hsum]
    set P := ((k₁ :: k₂ :: k₃ :: ks).map gapWeight).prod
    set S := (k₁ :: k₂ :: k₃ :: ks).sum
    constructor
    · nlinarith
    · nlinarith

private lemma gapChain_sum {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) :
    s = p + 2 * ks.sum := by
  induction h with
  | single p _ _ => simp
  | step _ _ _ he _ _ ih =>
    simp only [List.sum_cons]
    omega

private lemma gapChain_all_pos {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) :
    ∀ k ∈ ks, 1 ≤ k := by
  induction h with
  | single _ _ _ => simp
  | step _ _ hk _ _ _ ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hk
    · exact ih m hm'

private lemma gapChain_ge {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : p ≤ s := by
  have hs := gapChain_sum h
  omega

private lemma gapChain_twin_of_mem_one {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks)
    (h1 : 1 ∈ ks) : ∃ q ≥ p, q.Prime ∧ (q + 2).Prime := by
  induction h with
  | single _ _ _ => simp at h1
  | @step p q s k ks hp ho hk he _ tail ih =>
    rcases List.mem_cons.mp h1 with rfl | h1'
    · have hq : q.Prime := by
        cases tail with
        | single q hq _ => exact hq
        | step hq _ _ _ _ _ => exact hq
      refine ⟨p, le_rfl, hp, ?_⟩
      simpa [he] using hq
    · obtain ⟨q', hq'ge, hq'p, hq'p2⟩ := ih h1'
      refine ⟨q', ?_, hq'p, hq'p2⟩
      omega

end OMA.P_mo_365392

/-- Complete proof of `OMA.S_mo_365392.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  open OMA.S_mo_365392 OMA.P_mo_365392 in
  constructor
  · intro hfix N
    obtain ⟨n, hn, _, _, r, halfGaps, hleast, hchain, heq⟩ := hfix (N + 3)
    have hr_pos : 0 < r := hleast.1.1
    have hr_p1 : (n - r).Prime := hleast.1.2.1
    have hr_le : r ≤ n := by
      by_contra hgt
      have hsub : n - r = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hsub] at hr_p1
      norm_num at hr_p1
    have hsum : halfGaps.sum = r := by
      have hs := gapChain_sum hchain
      omega
    have hpos := gapChain_all_pos hchain
    match halfGaps with
    | [] =>
      simp at hsum
      omega
    | [k] =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero] at heq hsum
      have hk1 : 1 ≤ k := hpos k (by simp)
      have h2dvd : 2 ∣ gapWeight k := ⟨r, heq⟩
      have hgw2 : gapWeight k = 2 := by
        rcases Nat.Prime.eq_one_or_self_of_dvd gapWeight_prime 2 h2dvd with h21 | h2e
        · norm_num at h21
        · exact h2e.symm
      rw [gapWeight_eq_two_iff hk1] at hgw2
      subst hgw2
      obtain ⟨q, hqge, hqp, hqp2⟩ := gapChain_twin_of_mem_one hchain (by simp)
      exact ⟨q, by omega, hqp, hqp2⟩
    | [k₁, k₂] =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero] at heq hsum
      have hk1 : 1 ≤ k₁ := hpos k₁ (by simp)
      have hk2 : 1 ≤ k₂ := hpos k₂ (by simp)
      have h2dvd : 2 ∣ gapWeight k₁ * gapWeight k₂ := ⟨k₁ + k₂, by linarith⟩
      rcases Nat.prime_two.dvd_mul.mp h2dvd with hd1 | hd2
      · have hgw1 : gapWeight k₁ = 2 := by
          rcases Nat.Prime.eq_one_or_self_of_dvd gapWeight_prime 2 hd1 with h21 | h2e
          · norm_num at h21
          · exact h2e.symm
        have hk1_eq : k₁ = 1 := (gapWeight_eq_two_iff hk1).mp hgw1
        subst hk1_eq
        rw [gapWeight_one] at heq
        have hgw2 : gapWeight k₂ = 1 + k₂ := by linarith
        have hk2_le : k₂ ≤ 2 := by
          by_contra hgt
          have hk2_3 : 3 ≤ k₂ := by omega
          have hlt := gapWeight_gt_succ hk2_3
          omega
        have hr_le3 : r ≤ 3 := by omega
        obtain ⟨q, hqge, hqp, hqp2⟩ := gapChain_twin_of_mem_one hchain (by simp)
        exact ⟨q, by omega, hqp, hqp2⟩
      · have hgw2 : gapWeight k₂ = 2 := by
          rcases Nat.Prime.eq_one_or_self_of_dvd gapWeight_prime 2 hd2 with h21 | h2e
          · norm_num at h21
          · exact h2e.symm
        have hk2_eq : k₂ = 1 := (gapWeight_eq_two_iff hk2).mp hgw2
        subst hk2_eq
        rw [gapWeight_one] at heq
        have hgw1 : gapWeight k₁ = k₁ + 1 := by linarith
        have hk1_le : k₁ ≤ 2 := by
          by_contra hgt
          have hk1_3 : 3 ≤ k₁ := by omega
          have hlt := gapWeight_gt_succ hk1_3
          omega
        have hr_le3 : r ≤ 3 := by omega
        obtain ⟨q, hqge, hqp, hqp2⟩ := gapChain_twin_of_mem_one hchain (by simp)
        exact ⟨q, by omega, hqp, hqp2⟩
    | k₁ :: k₂ :: k₃ :: rest =>
      have hk1 : 1 ≤ k₁ := hpos k₁ (by simp)
      have hk2 : 1 ≤ k₂ := hpos k₂ (by simp)
      have hk3 : 1 ≤ k₃ := hpos k₃ (by simp)
      have hrest : ∀ k ∈ rest, 1 ≤ k := fun k hk => hpos k (by simp [hk])
      have hlt := (prod_gapWeight_ge_three rest k₁ k₂ k₃ hk1 hk2 hk3 hrest).1
      omega
  · intro htwin N
    obtain ⟨p, hpge, hpp, hpp2⟩ := htwin (max N 3)
    have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hpge
    have hp_odd : Odd p := by
      rcases hpp.eq_two_or_odd' with h2 | ho
      · omega
      · exact ho
    have hnot_prime : ¬(p + 1).Prime := by
      intro hp1
      have heven : Even (p + 1) := hp_odd.add_one
      rcases heven with ⟨t, ht⟩
      have h2dvd : 2 ∣ p + 1 := ⟨t, by omega⟩
      rcases hp1.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
      · norm_num at h1
      · omega
    refine ⟨p + 1, by omega, by omega, hnot_prime, 1, [1], ?_, ?_, ?_⟩
    · refine ⟨⟨by decide, hpp, hpp2⟩, ?_⟩
      rintro s ⟨hs, _, _⟩
      exact hs
    · refine GapChain.step hpp hp3 (by decide) (by omega) ?_ (GapChain.single (p + 2) hpp2 (by omega))
      intro j hj1 hj2
      have hj : j = p + 1 := by omega
      rw [hj]
      exact hnot_prime
    · simp [gapWeight_one]
