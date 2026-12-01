import OMAReductions.R_oeis_a218829_R1
import Mathlib

open OMA.S_oeis_a218829

namespace OMA.P_oeis_a218829_R1_H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => decide (n < p * p) || decide (n % p ≠ 0))

set_option maxRecDepth 10000 in
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  decide

set_option maxRecDepth 20000 in
private lemma mem_smallPrimes_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 137) :
    p ∈ smallPrimes := by
  have h : ∀ q ∈ List.range 138, q.Prime → q ∈ smallPrimes := by decide
  exact h p (List.mem_range.mpr (by omega)) hp

private lemma isPrimeFast_iff {n : ℕ} (hn : n ≤ 18768) :
    isPrimeFast n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, ne_eq] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hmf_le : n.minFac ≤ 137 := by nlinarith
    have hmem : n.minFac ∈ smallPrimes := mem_smallPrimes_of_prime hmf_prime hmf_le
    rcases hall n.minFac hmem with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, ne_eq]
    refine ⟨hp.two_le, fun p hpm => ?_⟩
    by_cases hlt : n < p * p
    · exact Or.inl hlt
    · right
      have hpp : p.Prime := smallPrimes_prime p hpm
      have hp2 : 2 ≤ p := hpp.two_le
      have hne : p ≠ n := by nlinarith
      intro h0
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | h2
      · omega
      · exact hne h2

private lemma nth_prime_eq_of_filter (N : ℕ) (hN : N ≤ 18768) (i : ℕ)
    (hi : i < ((List.range (N + 1)).filter isPrimeFast).length) :
    Nat.nth Nat.Prime i = ((List.range (N + 1)).filter isPrimeFast)[i] := by
  set L := (List.range (N + 1)).filter isPrimeFast
  set p := L[i]
  have hp_mem : p ∈ L := List.getElem_mem hi
  have hp_le : p ≤ N := by
    have := (List.mem_filter.mp hp_mem).1
    exact Nat.lt_succ_iff.mp (List.mem_range.mp this)
  have hp_prime : p.Prime := (isPrimeFast_iff (by omega)).mp (List.mem_filter.mp hp_mem).2
  have hpw : L.Pairwise (· < ·) := List.Pairwise.filter isPrimeFast List.pairwise_lt_range
  have htake_eq : L.filter (fun x => decide (x < p)) = L.take i := by
    have hsplit : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
    conv_lhs => rw [hsplit]
    rw [List.filter_append]
    have hleft : (L.take i).filter (fun x => decide (x < p)) = L.take i := by
      refine List.filter_eq_self.mpr fun x hx => ?_
      rw [decide_eq_true_eq]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      have hji : j < i := by
        rw [List.length_take] at hj
        omega
      exact List.pairwise_iff_getElem.mp hpw j i (by omega) hi hji
    have hright : (L.drop i).filter (fun x => decide (x < p)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun x hx => ?_
      rw [decide_eq_true_eq]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      by_cases hj0 : j = 0
      · subst hj0; simp [p]
      · have hlt := List.pairwise_iff_getElem.mp hpw i (i + j) hi (by rw [List.length_drop] at hj; omega) (by omega)
        omega
    rw [hleft, hright, List.append_nil]
  have hcount : Nat.count Nat.Prime p = i := by
    classical
    rw [Nat.count_eq_card_filter_range]
    have hset : ((Finset.range p).filter Nat.Prime).card =
        (L.filter (fun x => decide (x < p))).length := by
      have hnodup : (L.filter (fun x => decide (x < p))).Nodup :=
        (List.nodup_range.filter isPrimeFast).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        L, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hxp, hxp_prime⟩
        exact ⟨⟨by omega, (isPrimeFast_iff (by omega)).mpr hxp_prime⟩, hxp⟩
      · rintro ⟨⟨hxN, hxf⟩, hxp⟩
        exact ⟨hxp, (isPrimeFast_iff (by omega)).mp hxf⟩
    rw [hset, htake_eq, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [← hcount, Nat.nth_count hp_prime]

private def primesList : List ℕ := (List.range 17192).filter isPrimeFast

private def goodKList : List Bool :=
  (primesList.take 299).map (fun p => isPrimeFast (p + 2))

private def goodMList : List Bool :=
  (primesList.take 299).map (fun p => isPrimeFast (primesList.getD (p - 1) 0 + 2))

private def fastCount (n : ℕ) : ℕ :=
  ((List.range n).drop 1).countP (fun k =>
    goodKList.getD (k - 1) false && goodMList.getD (n - k - 1) false)

private def verifyAll : Bool :=
  let ps := primesList
  let p299 := ps.take 299
  decide (1979 ≤ ps.length) &&
  p299.all (fun p => decide (1 ≤ p ∧ p ≤ 1979) && decide (ps.getD (p - 1) 0 ≤ 17191)) &&
  (List.range 301).all (fun n =>
    if 2 < n then
      let c := fastCount n
      decide (0 < c) && decide (c = 1 ↔ n ∈ ([3, 22, 25, 38, 101, 273] : List ℕ))
    else true)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private lemma verifyAll_eq_true : verifyAll = true := by decide

private lemma primesList_len : 1979 ≤ primesList.length := by
  have h := verifyAll_eq_true
  simp only [verifyAll, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

private lemma primesList_take_bound :
    ∀ p ∈ primesList.take 299, 1 ≤ p ∧ p ≤ 1979 := by
  have h := verifyAll_eq_true
  simp only [verifyAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun p hp => (h.1.2 p hp).1

private lemma primesList_getD_bound :
    ∀ p ∈ primesList.take 299, primesList.getD (p - 1) 0 ≤ 17191 := by
  have h := verifyAll_eq_true
  simp only [verifyAll, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun p hp => (h.1.2 p hp).2

private lemma fastCount_ok :
    ∀ n ∈ List.range 301, 2 < n →
      0 < fastCount n ∧ (fastCount n = 1 ↔ n ∈ ([3, 22, 25, 38, 101, 273] : List ℕ)) := by
  have h := verifyAll_eq_true
  simp only [verifyAll, Bool.and_eq_true, List.all_eq_true] at h
  intro n hn hn2
  have hn' := h.2 n hn
  rw [if_pos hn2] at hn'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn'
  exact hn'

private lemma getElem_take_eq_getD (L : List ℕ) (m i : ℕ) (h : i < (L.take m).length) :
    (L.take m)[i] = L.getD i 0 := by
  have hi : i < L.length := by rw [List.length_take] at h; omega
  rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma prime_eq_primesList {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 1979) :
    prime k = primesList.getD (k - 1) 0 := by
  unfold prime
  have hlen : k - 1 < primesList.length := by have := primesList_len; omega
  rw [nth_prime_eq_of_filter 17191 (by omega) (k - 1) hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  rfl

private lemma goodK_iff {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 299) :
    goodKList.getD (k - 1) false = true ↔ (prime k + 2).Prime := by
  have hlen : k - 1 < (primesList.take 299).length := by
    rw [List.length_take]; have := primesList_len; omega
  have hmem := List.getElem_mem hlen
  have hple := (primesList_take_bound _ hmem).2
  have hpk :=
    (prime_eq_primesList hk1 (by omega)).trans (getElem_take_eq_getD primesList 299 (k - 1) hlen).symm
  have hget : goodKList.getD (k - 1) false = isPrimeFast (prime k + 2) := by
    unfold goodKList
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
    simp only [Option.map_some, Option.getD_some, hpk]
  rw [hget]
  exact isPrimeFast_iff (by omega)

private lemma goodM_iff {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 299) :
    goodMList.getD (m - 1) false = true ↔ (prime (prime m) + 2).Prime := by
  have hlen : m - 1 < (primesList.take 299).length := by
    rw [List.length_take]; have := primesList_len; omega
  have hmem := List.getElem_mem hlen
  have hp_bd := primesList_take_bound _ hmem
  have hp_val_bd := primesList_getD_bound _ hmem
  have hpm :=
    (prime_eq_primesList hm1 (by omega)).trans (getElem_take_eq_getD primesList 299 (m - 1) hlen).symm
  have hppm : prime (prime m) = primesList.getD (prime m - 1) 0 :=
    prime_eq_primesList (hpm ▸ hp_bd.1) (hpm ▸ hp_bd.2)
  have hget : goodMList.getD (m - 1) false = isPrimeFast (prime (prime m) + 2) := by
    unfold goodMList
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
    simp only [Option.map_some, Option.getD_some, ← hpm, ← hppm]
  rw [hget]
  exact isPrimeFast_iff (by rw [hppm, hpm]; omega)

private lemma a_eq_fastCount {n : ℕ} (hn : n ≤ 300) : a n = fastCount n := by
  classical
  unfold a fastCount
  rw [List.countP_eq_length_filter]
  have hnodup : (((List.range n).drop 1).filter (fun k =>
      goodKList.getD (k - 1) false && goodMList.getD (n - k - 1) false)).Nodup :=
    List.Nodup.filter _ (List.Nodup.sublist (List.drop_sublist 1 _) List.nodup_range)
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioo, List.mem_toFinset, List.mem_filter,
    Bool.and_eq_true]
  have hmem_drop : k ∈ (List.range n).drop 1 ↔ 0 < k ∧ k < n := by
    rw [List.drop_one]
    cases n with
    | zero => simp
    | succ n =>
      rw [List.range_succ_eq_map, List.tail_cons, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        omega
      · rintro ⟨hk0, hkn⟩
        exact ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩
  rw [hmem_drop]
  constructor
  · rintro ⟨⟨hk0, hkn⟩, h1, h2⟩
    exact ⟨⟨hk0, hkn⟩,
      (goodK_iff (by omega) (by omega)).mpr h1,
      (goodM_iff (by omega) (by omega)).mpr h2⟩
  · rintro ⟨⟨hk0, hkn⟩, h1, h2⟩
    exact ⟨⟨hk0, hkn⟩,
      (goodK_iff (by omega) (by omega)).mp h1,
      (goodM_iff (by omega) (by omega)).mp h2⟩

end OMA.P_oeis_a218829_R1_H1

theorem OMA.solution : OMA.R_oeis_a218829_R1.H1 := by
  intro n hn2 hn300
  rw [OMA.P_oeis_a218829_R1_H1.a_eq_fastCount hn300]
  have h := OMA.P_oeis_a218829_R1_H1.fastCount_ok n (List.mem_range.mpr (by omega)) hn2
  refine ⟨h.1, h.2.trans ?_⟩
  simp
