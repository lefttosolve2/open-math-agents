import OMAReductions.R_oeis_a397619_R1

namespace OMA_oeis_a397619_R1_H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrimeSmall (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range q).all (fun d => decide (d < 2) || (q % d != 0))

private lemma isPrimeSmall_of_prime {q : ℕ} (hq : q.Prime) : isPrimeSmall q = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hq.two_le, fun d hd => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl h2
  · right
    intro hmod
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma smallPrimes_check :
    (List.range 101).all (fun q => !isPrimeSmall q || smallPrimes.contains q) = true := by
  decide +kernel

private lemma smallPrimes_complete {q : ℕ} (hq : q < 101) (hp : q.Prime) :
    q ∈ smallPrimes := by
  have h := List.all_eq_true.mp smallPrimes_check q (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, Bool.not_eq_true', isPrimeSmall_of_prime hp, List.contains_eq_mem,
    decide_eq_true_eq] at h
  exact h.resolve_left Bool.noConfusion

private def isPrime10200 (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes.all (fun d => decide (m < d * d) || (m % d != 0))

private lemma isPrime10200_sound {m : ℕ} (hm : m ≤ 10200) (h : isPrime10200 m = true) :
    m.Prime := by
  simp only [isPrime10200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : m.minFac < 101 := by nlinarith
  have hmem : m.minFac ∈ smallPrimes := smallPrimes_complete hlt hp
  have hdiv : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)
  rcases hall m.minFac hmem with hlt2 | hne
  · nlinarith
  · exact hne hdiv

private def bitmask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| bitmask xs

private lemma mem_of_testBit_bitmask : ∀ (l : List ℕ) (i : ℕ),
    (bitmask l).testBit i = true → i ∈ l
  | [], i, h => by simp [bitmask] at h
  | x :: xs, i, h => by
    simp only [bitmask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h1
      subst h1
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_of_testBit_bitmask xs i h2)

private lemma perm_range_of_bitmask {n : ℕ} {l : List ℕ}
    (hlen : l.length = n) (hmask : bitmask l = (1 <<< n) - 1) :
    l.Perm (List.range n) := by
  have hsub : ∀ i ∈ List.range n, i ∈ l := by
    intro i hi
    have hlt : i < n := List.mem_range.mp hi
    apply mem_of_testBit_bitmask
    rw [hmask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have hfs_sub : (List.range n).toFinset ⊆ l.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard_range : (List.range n).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hcard_le : l.toFinset.card ≤ n := by
    calc l.toFinset.card ≤ l.length := List.toFinset_card_le l
    _ = n := hlen
  have hcard_eq : l.toFinset.card = n :=
    le_antisymm hcard_le (hcard_range ▸ Finset.card_le_card hfs_sub)
  have hfs_eq : (List.range n).toFinset = l.toFinset :=
    Finset.eq_of_subset_of_card_le hfs_sub (by omega)
  have hnodup : l.Nodup := by
    rw [← List.dedup_eq_self]
    exact List.Sublist.eq_of_length (List.dedup_sublist l) (by
      rw [← List.card_toFinset, hcard_eq, hlen])
  rw [List.perm_ext_iff_of_nodup hnodup List.nodup_range]
  intro x
  rw [← List.mem_toFinset, ← List.mem_toFinset, hfs_eq]

private def isChainPrime : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t =>
    let m := (a + 1) * (b + 1) + 1
    decide (m ≤ 10200) && isPrime10200 m && isChainPrime (b :: t)

private lemma isChainPrime_sound : ∀ l : List ℕ,
    isChainPrime l = true → l.IsChain (fun a b => Nat.Prime (a.succ * b.succ + 1))
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    simp only [isChainPrime, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hm, hp⟩, ht⟩
    exact List.isChain_cons_cons.mpr ⟨isPrime10200_sound hm hp, isChainPrime_sound (b :: t) ht⟩

private def checkOdd (k : ℕ) (l : List ℕ) : Bool :=
  (l.length == 2 * k) && (bitmask l == (1 <<< (2 * k)) - 1) && isChainPrime (l ++ [2 * k])

private def checkAll : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | k, l :: rest => checkOdd k l && checkAll (k + 1) rest

private lemma checkAll_get {k : ℕ} : ∀ (ls : List (List ℕ)),
    checkAll k ls = true → ∀ (i : ℕ) (hi : i < ls.length), checkOdd (k + i) ls[i] = true
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | l :: rest, h, 0, _ => by
    simp only [checkAll, Bool.and_eq_true] at h
    simpa using h.1
  | l :: rest, h, i + 1, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have ih := checkAll_get rest h.2 i hi'
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih

private def oddWitnesses : List (List ℕ) :=
[
  [],
  [0, 1],
  [2, 3, 0, 1],
  [0, 1, 4, 5, 2, 3],
  [6, 5, 2, 3, 0, 1, 4, 7],
  [4, 5, 0, 1, 2, 9, 6, 3, 8, 7],
  [8, 7, 4, 1, 10, 5, 0, 11, 2, 3, 6, 9],
  [2, 9, 12, 3, 6, 5, 0, 11, 4, 1, 10, 7, 8, 13],
  [12, 5, 0, 9, 6, 15, 14, 3, 2, 11, 8, 13, 4, 1, 10, 7],
  [4, 1, 0, 5, 10, 17, 16, 7, 8, 13, 2, 11, 14, 15, 6, 3, 12, 9],
  [8, 1, 10, 7, 16, 17, 14, 13, 4, 19, 2, 5, 0, 11, 18, 9, 12, 3, 6, 15],
  [14, 21, 20, 15, 0, 5, 2, 11, 18, 9, 12, 3, 6, 17, 10, 1, 8, 13, 16, 7, 4, 19],
  [2, 13, 4, 19, 8, 1, 14, 11, 22, 5, 16, 7, 10, 17, 0, 21, 20, 9, 18, 23, 12, 3, 6, 15],
  [4, 1, 8, 19, 22, 11, 2, 25, 20, 5, 10, 7, 16, 13, 14, 17, 0, 21, 18, 9, 12, 23, 24, 3, 6, 15],
  [0, 3, 14, 27, 26, 17, 6, 15, 24, 9, 12, 5, 2, 23, 16, 13, 8, 11, 18, 21, 20, 19, 4, 25, 22, 1, 10, 7],
  [4, 19, 2, 25, 22, 11, 8, 1, 20, 5, 10, 29, 26, 13, 16, 7, 28, 17, 0, 9, 14, 15, 6, 27, 24, 3, 12, 23, 18, 21],
  [14, 9, 0, 3, 24, 27, 6, 15, 26, 17, 20, 5, 2, 21, 30, 11, 12, 23, 18, 29, 10, 31, 28, 1, 8, 13, 16, 7, 4, 19, 22, 25],
  [26, 3, 14, 9, 24, 27, 6, 15, 0, 17, 8, 29, 20, 5, 2, 33, 12, 23, 18, 21, 30, 11, 32, 13, 4, 19, 22, 1, 10, 31, 28, 7, 16, 25],
  [2, 1, 32, 25, 4, 19, 34, 13, 8, 11, 22, 29, 20, 5, 10, 31, 28, 7, 16, 17, 0, 35, 14, 21, 30, 9, 26, 3, 12, 23, 18, 33, 6, 27, 24, 15],
  [22, 25, 32, 5, 20, 1, 2, 19, 34, 11, 4, 13, 14, 35, 0, 17, 8, 29, 18, 21, 30, 9, 26, 3, 6, 27, 24, 15, 36, 33, 12, 23, 16, 7, 10, 31, 28, 37],
  [22, 29, 20, 1, 4, 5, 34, 25, 32, 19, 2, 11, 8, 13, 26, 17, 0, 35, 14, 21, 30, 9, 18, 33, 6, 3, 38, 27, 24, 15, 36, 39, 12, 23, 16, 7, 10, 31, 28, 37],
  [4, 5, 20, 1, 22, 29, 34, 25, 32, 19, 2, 11, 8, 41, 40, 17, 0, 35, 14, 13, 16, 7, 10, 31, 28, 37, 38, 33, 26, 3, 12, 9, 30, 21, 18, 23, 24, 27, 6, 15, 36, 39],
  [6, 33, 26, 3, 8, 17, 0, 29, 38, 27, 14, 21, 32, 9, 20, 1, 2, 5, 12, 41, 24, 15, 36, 39, 42, 23, 18, 11, 30, 35, 4, 13, 34, 7, 10, 31, 28, 43, 22, 19, 40, 37, 16, 25],
  [26, 3, 14, 9, 0, 17, 6, 27, 24, 45, 2, 41, 12, 5, 44, 33, 8, 21, 20, 15, 36, 39, 32, 29, 42, 35, 30, 11, 18, 23, 38, 31, 10, 1, 4, 13, 34, 7, 16, 25, 22, 19, 40, 37, 28, 43],
  [22, 19, 4, 1, 32, 29, 34, 25, 20, 5, 2, 13, 46, 43, 8, 7, 16, 23, 38, 31, 10, 41, 14, 17, 40, 37, 28, 11, 0, 35, 44, 47, 26, 9, 24, 45, 30, 21, 42, 3, 12, 33, 18, 39, 36, 15, 6, 27],
  [4, 1, 22, 29, 20, 5, 34, 25, 2, 41, 0, 17, 8, 11, 44, 49, 14, 13, 32, 21, 38, 47, 26, 33, 6, 3, 12, 9, 48, 27, 24, 15, 36, 39, 18, 23, 42, 45, 30, 35, 10, 31, 28, 43, 46, 19, 40, 37, 16, 7],
  [14, 17, 0, 9, 20, 41, 24, 5, 6, 15, 26, 3, 12, 39, 36, 47, 44, 33, 2, 11, 8, 29, 4, 1, 34, 13, 32, 21, 18, 23, 42, 45, 50, 27, 48, 51, 30, 35, 22, 49, 38, 31, 10, 7, 16, 25, 46, 19, 40, 37, 28, 43],
  [22, 5, 32, 1, 50, 29, 4, 19, 20, 25, 2, 49, 46, 13, 34, 7, 38, 23, 16, 53, 8, 41, 10, 17, 40, 37, 28, 31, 52, 43, 14, 11, 0, 35, 44, 47, 26, 9, 24, 45, 12, 51, 30, 21, 42, 3, 6, 27, 48, 33, 18, 39, 36, 15],
  [22, 49, 20, 25, 50, 1, 4, 5, 2, 11, 34, 19, 32, 29, 8, 13, 46, 35, 44, 55, 10, 7, 28, 31, 52, 43, 14, 17, 16, 53, 26, 47, 38, 37, 40, 41, 54, 23, 24, 9, 6, 33, 12, 3, 36, 15, 0, 21, 18, 39, 42, 45, 30, 51, 48, 27],
  [20, 5, 6, 17, 0, 9, 12, 45, 14, 39, 44, 21, 2, 3, 24, 29, 50, 41, 8, 33, 32, 11, 54, 15, 26, 27, 48, 53, 36, 47, 30, 51, 42, 35, 4, 1, 38, 23, 18, 57, 56, 49, 22, 25, 16, 13, 34, 19, 46, 43, 28, 7, 10, 31, 52, 55, 40, 37],
  [4, 25, 34, 1, 22, 5, 20, 19, 32, 29, 50, 11, 2, 41, 8, 7, 10, 17, 40, 55, 44, 49, 46, 13, 38, 37, 28, 31, 58, 47, 26, 53, 14, 43, 52, 59, 0, 21, 30, 35, 16, 23, 24, 45, 12, 51, 42, 9, 6, 3, 56, 27, 48, 33, 54, 15, 36, 39, 18, 57],
  [26, 9, 0, 17, 20, 5, 6, 29, 50, 45, 24, 41, 54, 59, 2, 3, 12, 33, 8, 21, 14, 15, 36, 39, 44, 51, 48, 53, 32, 11, 30, 47, 38, 27, 60, 57, 18, 23, 42, 35, 4, 1, 22, 49, 56, 25, 34, 19, 46, 13, 16, 55, 10, 7, 28, 43, 52, 31, 58, 37, 40, 61],
  [14, 17, 8, 21, 0, 41, 20, 45, 2, 9, 42, 3, 24, 63, 6, 29, 50, 5, 12, 51, 30, 59, 54, 11, 32, 39, 44, 33, 48, 27, 26, 53, 36, 47, 38, 23, 18, 57, 60, 15, 62, 35, 56, 49, 4, 13, 16, 25, 22, 1, 10, 55, 46, 37, 58, 61, 40, 19, 34, 7, 28, 31, 52, 43],
  [2, 25, 34, 5, 4, 1, 22, 11, 50, 19, 32, 29, 20, 35, 0, 41, 64, 49, 44, 17, 14, 65, 10, 55, 62, 13, 8, 7, 16, 59, 52, 31, 28, 43, 46, 37, 40, 61, 58, 53, 54, 23, 38, 47, 26, 9, 12, 45, 24, 51, 30, 21, 42, 3, 6, 33, 48, 27, 56, 39, 36, 15, 60, 57, 18, 63],
  [4, 49, 50, 11, 44, 55, 22, 25, 2, 35, 14, 1, 20, 5, 34, 17, 0, 41, 10, 29, 64, 7, 16, 59, 8, 19, 32, 13, 46, 43, 52, 31, 28, 37, 58, 53, 26, 47, 38, 23, 54, 65, 62, 61, 40, 67, 56, 9, 24, 45, 12, 51, 30, 21, 42, 3, 6, 33, 48, 27, 66, 63, 18, 39, 36, 15, 60, 57],
  [4, 55, 44, 49, 50, 11, 22, 25, 46, 35, 2, 5, 62, 1, 14, 65, 34, 13, 32, 19, 20, 47, 64, 41, 8, 29, 0, 17, 16, 53, 26, 59, 54, 69, 6, 9, 68, 33, 38, 3, 12, 23, 66, 45, 24, 51, 30, 21, 42, 39, 36, 15, 60, 27, 48, 63, 18, 57, 56, 7, 10, 31, 52, 43, 28, 67, 58, 61, 40, 37],
  [0, 69, 12, 9, 14, 3, 2, 65, 6, 5, 32, 11, 68, 1, 62, 33, 26, 47, 8, 53, 4, 13, 44, 17, 34, 29, 20, 41, 54, 45, 50, 21, 38, 59, 30, 35, 42, 51, 24, 71, 48, 27, 66, 23, 16, 25, 22, 19, 64, 49, 46, 55, 10, 7, 28, 43, 52, 31, 70, 37, 58, 61, 40, 67, 56, 39, 36, 15, 60, 57, 18, 63],
  [12, 5, 0, 45, 2, 69, 20, 9, 14, 41, 50, 17, 54, 65, 6, 3, 26, 59, 8, 21, 32, 33, 44, 51, 72, 11, 30, 35, 42, 29, 24, 63, 66, 27, 38, 47, 4, 1, 68, 53, 48, 71, 22, 49, 64, 19, 34, 13, 62, 15, 36, 39, 60, 57, 18, 23, 16, 73, 56, 25, 46, 55, 10, 7, 28, 43, 52, 31, 70, 37, 58, 61, 40, 67],
  [32, 29, 8, 43, 74, 13, 64, 1, 34, 7, 4, 53, 2, 19, 22, 25, 50, 11, 14, 41, 20, 47, 68, 71, 0, 5, 10, 17, 16, 35, 46, 55, 44, 49, 28, 59, 26, 65, 62, 9, 6, 69, 54, 33, 38, 3, 12, 23, 24, 45, 66, 27, 48, 51, 42, 39, 36, 15, 60, 75, 30, 21, 72, 63, 18, 57, 56, 73, 52, 31, 70, 37, 40, 61, 58, 67],
  [32, 1, 8, 13, 4, 29, 34, 19, 2, 5, 50, 11, 22, 25, 20, 49, 44, 67, 64, 53, 14, 41, 0, 17, 40, 71, 28, 7, 16, 35, 10, 65, 62, 31, 70, 37, 58, 61, 74, 43, 76, 59, 38, 47, 26, 9, 68, 73, 52, 55, 46, 23, 54, 69, 12, 33, 6, 77, 56, 3, 24, 45, 66, 27, 48, 51, 42, 39, 36, 15, 60, 75, 30, 21, 72, 63, 18, 57],
  [2, 9, 12, 45, 0, 69, 14, 65, 32, 5, 20, 51, 42, 21, 44, 39, 6, 17, 26, 3, 24, 29, 8, 63, 48, 33, 54, 41, 72, 53, 74, 23, 66, 77, 18, 11, 50, 27, 60, 15, 36, 59, 38, 47, 78, 57, 68, 71, 34, 1, 4, 13, 62, 75, 30, 35, 10, 7, 16, 55, 22, 19, 64, 49, 28, 43, 76, 25, 70, 37, 46, 79, 56, 73, 52, 31, 58, 67, 40, 61],
  [54, 17, 80, 45, 20, 5, 0, 9, 6, 69, 14, 65, 2, 51, 44, 35, 42, 21, 50, 59, 26, 3, 12, 39, 32, 29, 24, 27, 60, 15, 62, 33, 48, 81, 74, 75, 30, 41, 8, 11, 72, 63, 66, 77, 36, 47, 38, 1, 4, 53, 68, 23, 18, 57, 78, 71, 34, 13, 16, 25, 56, 49, 22, 55, 10, 79, 46, 19, 64, 7, 76, 67, 58, 61, 40, 37, 70, 31, 28, 43, 52, 73],
  [20, 1, 2, 25, 22, 35, 4, 49, 44, 11, 50, 5, 32, 19, 34, 29, 64, 13, 74, 7, 10, 55, 16, 65, 14, 41, 8, 53, 46, 79, 26, 59, 80, 37, 38, 47, 76, 43, 28, 67, 58, 83, 56, 77, 0, 17, 40, 61, 62, 9, 68, 71, 70, 31, 52, 73, 82, 23, 54, 69, 6, 3, 78, 33, 12, 39, 36, 15, 24, 27, 48, 57, 18, 21, 42, 81, 60, 75, 30, 51, 72, 45, 66, 63],
  [34, 1, 20, 17, 10, 5, 50, 41, 4, 25, 22, 85, 40, 61, 44, 55, 74, 67, 64, 19, 80, 65, 14, 49, 2, 79, 46, 37, 16, 13, 62, 31, 58, 11, 8, 7, 38, 29, 26, 47, 76, 83, 28, 59, 70, 35, 0, 77, 56, 53, 32, 9, 68, 43, 52, 73, 82, 23, 54, 69, 6, 3, 12, 39, 36, 33, 78, 71, 24, 15, 84, 27, 48, 51, 42, 21, 72, 81, 18, 57, 60, 75, 30, 45, 66, 63],
  [2, 65, 80, 9, 14, 45, 0, 21, 20, 5, 12, 69, 6, 3, 86, 27, 26, 17, 54, 15, 24, 41, 84, 59, 66, 87, 38, 51, 30, 35, 44, 47, 8, 11, 68, 33, 32, 29, 42, 63, 48, 81, 60, 57, 18, 23, 72, 53, 74, 39, 62, 75, 50, 71, 78, 83, 36, 77, 10, 1, 4, 13, 16, 25, 34, 19, 58, 79, 56, 49, 76, 7, 28, 37, 70, 31, 64, 85, 22, 55, 46, 43, 52, 73, 82, 61, 40, 67],
  [22, 5, 50, 61, 4, 25, 44, 89, 10, 1, 34, 85, 40, 17, 80, 19, 2, 65, 16, 55, 74, 37, 46, 79, 14, 49, 20, 67, 64, 41, 62, 11, 58, 13, 32, 29, 26, 53, 8, 7, 76, 59, 38, 47, 88, 43, 28, 83, 56, 35, 0, 77, 6, 9, 68, 71, 70, 31, 52, 73, 82, 23, 86, 3, 12, 69, 54, 33, 78, 27, 24, 45, 84, 15, 36, 39, 42, 21, 72, 51, 48, 63, 66, 87, 30, 81, 18, 57, 60, 75],
  [34, 13, 64, 1, 4, 29, 74, 7, 8, 53, 2, 19, 50, 67, 40, 41, 20, 17, 10, 89, 16, 5, 44, 25, 46, 55, 22, 61, 88, 49, 76, 37, 58, 11, 28, 43, 14, 85, 80, 47, 38, 31, 82, 23, 68, 79, 26, 83, 56, 73, 62, 65, 32, 91, 52, 59, 6, 77, 0, 35, 70, 71, 24, 9, 12, 3, 86, 69, 54, 33, 78, 27, 66, 45, 72, 21, 84, 15, 36, 39, 42, 63, 48, 51, 90, 87, 30, 81, 18, 57, 60, 75],
  [2, 5, 12, 65, 0, 9, 32, 69, 54, 51, 42, 45, 14, 21, 44, 39, 6, 17, 86, 93, 24, 89, 72, 3, 26, 33, 38, 27, 66, 29, 8, 63, 48, 53, 74, 23, 18, 83, 36, 77, 16, 59, 84, 11, 50, 41, 20, 81, 68, 47, 80, 15, 62, 1, 4, 35, 30, 87, 90, 71, 78, 57, 60, 75, 92, 13, 34, 19, 58, 79, 56, 25, 22, 49, 64, 7, 76, 67, 88, 61, 10, 85, 40, 55, 46, 43, 28, 37, 70, 31, 82, 73, 52, 91],
  [4, 13, 8, 53, 2, 1, 32, 91, 64, 19, 34, 29, 74, 67, 20, 25, 50, 7, 94, 5, 76, 43, 14, 49, 28, 17, 10, 89, 16, 65, 44, 61, 88, 11, 58, 83, 26, 47, 68, 79, 80, 59, 22, 55, 52, 31, 38, 37, 46, 35, 70, 71, 40, 85, 62, 41, 92, 73, 82, 23, 54, 95, 0, 77, 56, 9, 6, 69, 86, 3, 12, 33, 78, 27, 84, 45, 24, 93, 72, 21, 90, 51, 42, 39, 36, 15, 60, 75, 30, 81, 48, 57, 18, 63, 66, 87],
  [12, 45, 14, 65, 2, 9, 0, 69, 20, 51, 42, 35, 80, 5, 54, 95, 32, 81, 44, 21, 84, 17, 6, 3, 26, 33, 48, 27, 90, 29, 60, 11, 8, 57, 24, 15, 62, 39, 18, 93, 66, 77, 74, 63, 72, 41, 50, 59, 30, 75, 92, 53, 36, 89, 96, 87, 68, 71, 78, 47, 86, 83, 16, 23, 38, 1, 34, 13, 4, 25, 22, 19, 64, 49, 94, 97, 76, 7, 56, 85, 10, 79, 58, 67, 28, 31, 70, 37, 40, 61, 88, 43, 46, 55, 82, 73, 52, 91],
  [12, 99, 50, 69, 0, 5, 54, 45, 80, 65, 6, 9, 14, 17, 26, 27, 66, 3, 96, 59, 2, 21, 20, 15, 84, 41, 24, 29, 90, 87, 36, 89, 38, 47, 8, 33, 44, 51, 30, 11, 32, 39, 60, 95, 42, 35, 62, 93, 72, 81, 68, 1, 98, 53, 92, 75, 74, 63, 48, 77, 18, 23, 86, 83, 4, 49, 56, 57, 78, 71, 34, 13, 16, 79, 10, 7, 64, 19, 94, 97, 58, 67, 76, 25, 22, 85, 40, 61, 88, 43, 28, 31, 70, 37, 46, 55, 82, 73, 52, 91]
]

private lemma oddWitnesses_len : oddWitnesses.length = 51 := by
  decide +kernel

private lemma oddWitnesses_ok : checkAll 0 oddWitnesses = true := by
  decide +kernel

end OMA_oeis_a397619_R1_H1

open OMA_oeis_a397619_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a397619_R1.H1 := by
  intro n hn
  let k := n / 2
  have hk : k < oddWitnesses.length := by
    rw [oddWitnesses_len]
    omega
  have hchk := checkAll_get oddWitnesses oddWitnesses_ok k hk
  simp only [Nat.zero_add, checkOdd, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, hmask⟩, hchain⟩
  let l := oddWitnesses[k]
  have hperm_even : l.Perm (List.range (2 * k)) := perm_range_of_bitmask hlen hmask
  have hchain_odd : (l ++ [2 * k]).IsChain (fun a b => Nat.Prime (a.succ * b.succ + 1)) :=
    isChainPrime_sound _ hchain
  by_cases he : n % 2 = 0
  · have hn' : n = 2 * k := by omega
    rw [hn']
    exact ⟨l, hperm_even, (List.isChain_append.mp hchain_odd).1⟩
  · have hn' : n = 2 * k + 1 := by omega
    rw [hn', List.range_succ]
    exact ⟨l ++ [2 * k], hperm_even.append_right [2 * k], hchain_odd⟩
