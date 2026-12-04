import OMAReductions.R_oeis_a309655_R1

-- Step oeis-a309655.R1.H1: hypothesis H1 of reduction oeis-a309655.R1
-- Credit: @edward

open OMA.S_oeis_a309655

private def smallPrimes109 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private def isPrime109 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes109.all (fun p => n == p || n % p != 0)

private lemma smallPrimes109_prime : ∀ p ∈ smallPrimes109, Nat.Prime p := by
  intro p hp
  repeat' (rcases List.mem_cons.mp hp with rfl | hp; · norm_num)
  cases hp

private lemma prime_lt_113_mem {p : ℕ} (hp : Nat.Prime p) (h113 : p < 113) :
    p ∈ smallPrimes109 := by
  by_contra hmem
  have h2 : 2 ≤ p := hp.two_le
  have hnot : ∀ q ∈ ([2, 3, 5, 7] : List ℕ), p % q ≠ 0 := by
    intro q hq hmod
    have hqp : Nat.Prime q := by
      repeat' (rcases List.mem_cons.mp hq with rfl | hq; · norm_num)
      cases hq
    have hq_mem : q ∈ smallPrimes109 := by
      repeat' (rcases List.mem_cons.mp hq with rfl | hq; · decide)
      cases hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · exact hqp.ne_one rfl
    · exact hmem hq_mem
  have hmem_dec : (List.range 113).all (fun k =>
      !(decide (k % 2 ≠ 0) && decide (k % 3 ≠ 0) && decide (k % 5 ≠ 0) && decide (k % 7 ≠ 0)) ||
      decide (k < 2) || smallPrimes109.contains k) = true := by decide
  have hk := List.all_eq_true.mp hmem_dec p (List.mem_range.mpr h113)
  have h2357 : (decide (p % 2 ≠ 0) && decide (p % 3 ≠ 0) && decide (p % 5 ≠ 0) && decide (p % 7 ≠ 0)) = true := by
    simp [hnot 2 (by simp), hnot 3 (by simp), hnot 5 (by simp), hnot 7 (by simp)]
  simp only [h2357, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_eq_mem] at hk
  rcases hk with hk | hk
  · omega
  · exact hmem hk

private lemma isPrime109_iff {n : ℕ} (hn : n < 12769) :
    isPrime109 n = true ↔ Nat.Prime n := by
  constructor
  · intro h
    simp only [isPrime109, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hmf_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt113 : n.minFac < 113 := by nlinarith
    have hmf_mem := prime_lt_113_mem hmf_prime hmf_lt113
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_ne : n ≠ n.minFac := by
      intro heq; rw [heq] at hnp; exact hnp hmf_prime
    rcases hall n.minFac hmf_mem with heq | hmod
    · exact hmf_ne heq
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    simp only [isPrime109, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun p hmem => ?_⟩
    by_cases heq : n = p
    · exact Or.inl heq
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hpp : Nat.Prime p := smallPrimes109_prime p hmem
      rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
      · exact hpp.ne_one rfl
      · exact heq rfl

private lemma count_primes_eq (k : ℕ) (hk : k ≤ 11472) :
    Nat.count Nat.Prime k = ((List.range k).filter isPrime109).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih (by omega)]
    have hiff := isPrime109_iff (by omega : k < 12769)
    by_cases hp : isPrime109 k = true
    · simp [hp, hiff.mp hp]
    · have hnp : ¬ Nat.Prime k := fun h => hp (hiff.mpr h)
      simp [hp, hnp]

private lemma primesList_nth (k : ℕ) (hk : k ≤ 11472) :
    ∀ i, (hi : i < ((List.range k).filter isPrime109).length) →
      ((List.range k).filter isPrime109)[i] = Nat.nth Nat.Prime i := by
  induction k with
  | zero => intro i hi; simp at hi
  | succ k ih =>
    intro i hi
    simp only [List.range_succ, List.filter_append] at hi ⊢
    by_cases hp : isPrime109 k = true
    · have hfk : [k].filter isPrime109 = [k] := by simp [hp]
      simp only [hfk, List.length_append, List.length_singleton] at hi ⊢
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        exact ih (by omega) i hlt
      · rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        have hpk : Nat.Prime k := (isPrime109_iff (by omega : k < 12769)).mp hp
        rw [← count_primes_eq k (by omega)]
        exact (Nat.nth_count hpk).symm
    · have hfk : [k].filter isPrime109 = [] := by simp [hp]
      simp only [hfk, List.append_nil] at hi ⊢
      exact ih (by omega) i hi

private def prefSums (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | x :: xs => acc :: prefSums (acc + x) xs

private lemma prefSums_getD (l : List ℕ) (acc k : ℕ) (hk : k ≤ l.length) :
    (prefSums acc l).getD k 0 = acc + ∑ i ∈ Finset.range k, l.getD i 0 := by
  induction l generalizing acc k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst this
    simp [prefSums]
  | cons x xs ih =>
    cases k with
    | zero => simp [prefSums]
    | succ k =>
      simp only [prefSums, List.getD_cons_succ]
      have hk' : k ≤ xs.length := by simpa using hk
      rw [ih (acc + x) k hk', Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      omega

private inductive BTree : Type
  | leaf : ℕ → BTree
  | node : BTree → BTree → BTree

private def ofList : ℕ → List ℕ → BTree × List ℕ
  | 0, [] => (.leaf 0, [])
  | 0, x :: xs => (.leaf x, xs)
  | d + 1, xs =>
    let (l, xs1) := ofList d xs
    let (r, xs2) := ofList d xs1
    (.node l r, xs2)

private def getTree : ℕ → BTree → ℕ → ℕ
  | 0, .leaf x, _ => x
  | 0, .node _ _, _ => 0
  | d + 1, .node l r, i =>
    let half := 2 ^ d
    if i < half then getTree d l i else getTree d r (i - half)
  | _ + 1, .leaf _, _ => 0

private lemma ofList_spec (d : ℕ) (xs : List ℕ) :
    (ofList d xs).2 = xs.drop (2 ^ d) ∧
      ∀ i : ℕ, i < 2 ^ d → getTree d (ofList d xs).1 i = xs.getD i 0 := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      rfl
    | cons x xs =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      rfl
  | succ d ih =>
    have ih1 := ih xs
    have ih2 := ih (ofList d xs).2
    simp only [ofList]
    refine ⟨?_, ?_⟩
    · rw [ih2.1, ih1.1, List.drop_drop, Nat.pow_succ, Nat.mul_two, Nat.add_comm]
    · intro i hi
      simp only [getTree]
      by_cases h : i < 2 ^ d
      · rw [if_pos h]
        exact ih1.2 i h
      · rw [if_neg h]
        have hlt : i - 2 ^ d < 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_two] at hi
          omega
        rw [ih2.2 (i - 2 ^ d) hlt, ih1.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_drop]
        have heq : 2 ^ d + (i - 2 ^ d) = i := by omega
        rw [heq]

private def primesList : List ℕ := (List.range 11472).filter isPrime109

private def checkPair (t : BTree) (n m : ℕ) : Bool :=
  n + m + 1 ≤ 1383 && getTree 11 t (n + m) < 2 * getTree 11 t n &&
    2 * getTree 11 t n < getTree 11 t (n + m + 1)

private def checkLoop (t : BTree) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, n, m =>
    if n == 0 || n == 2 || n == 532 then
      checkLoop t count (n + 1) m
    else
      if checkPair t n m then
        checkLoop t count (n + 1) m
      else if checkPair t n (m + 1) then
        checkLoop t count (n + 1) (m + 1)
      else
        false

private def checkAll : Bool :=
  let prefs := prefSums 0 primesList
  let tree := (ofList 11 prefs).1
  1383 ≤ primesList.length &&
    getTree 11 tree (0 + 0) == 2 * getTree 11 tree 0 &&
    getTree 11 tree (2 + 1) == 2 * getTree 11 tree 2 &&
    getTree 11 tree (532 + 201) == 2 * getTree 11 tree 532 &&
    checkLoop tree 1001 0 0

private lemma checkAll_ok : checkAll = true := by
  decide +kernel

private lemma checkLoop_sound (t : BTree) (count n0 m0 : ℕ)
    (hloop : checkLoop t count n0 m0 = true) :
    ∀ n, n0 ≤ n → n < n0 + count → n ≠ 0 → n ≠ 2 → n ≠ 532 →
      ∃ m, n + m + 1 ≤ 1383 ∧ getTree 11 t (n + m) < 2 * getTree 11 t n ∧
        2 * getTree 11 t n < getTree 11 t (n + m + 1) := by
  induction count generalizing n0 m0 with
  | zero => intro n h1 h2; omega
  | succ count ih =>
    intro n h1 h2 hn0 hn2 hn532
    simp only [checkLoop] at hloop
    split_ifs at hloop with hspec hc1 hc2
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · simp only [Bool.or_eq_true, beq_iff_eq] at hspec
        rcases hspec with (rfl | rfl) | rfl <;> contradiction
      · exact ih (n0 + 1) m0 hloop n (by omega) (by omega) hn0 hn2 hn532
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hc1
        exact ⟨m0, hc1.1.1, hc1.1.2, hc1.2⟩
      · exact ih (n0 + 1) m0 hloop n (by omega) (by omega) hn0 hn2 hn532
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hc2
        exact ⟨m0 + 1, hc2.1.1, hc2.1.2, hc2.2⟩
      · exact ih (n0 + 1) (m0 + 1) hloop n (by omega) (by omega) hn0 hn2 hn532

private lemma F_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) : F n j ≤ F n k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem OMA.solution : OMA.R_oeis_a309655_R1.H1 := by
  have hcheck := checkAll_ok
  simp only [checkAll, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hlen, hz0⟩, hz2⟩, hz532⟩, hloop⟩
  set tree := (ofList 11 (prefSums 0 primesList)).1
  have htree : ∀ k, k ≤ 1383 → getTree 11 tree k = ∑ i ∈ Finset.range k, Nat.nth Nat.Prime i := by
    intro k hk
    have hk2048 : k < 2 ^ 11 := by omega
    rw [(ofList_spec 11 _).2 k hk2048]
    rw [prefSums_getD primesList 0 k (hk.trans hlen), zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_len : i < primesList.length := (Finset.mem_range.mp hi).trans_le (hk.trans hlen)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
    exact primesList_nth 11472 le_rfl i hi_len
  have hsum : ∀ n m, n + m ≤ 1383 → F n m + S n = getTree 11 tree (n + m) := by
    intro n m hnm
    rw [htree (n + m) hnm, F, S, Finset.sum_range_add, add_comm]
  have hz_mem : ∀ n m, n + m ≤ 1383 → getTree 11 tree (n + m) = 2 * getTree 11 tree n → a n = 0 := by
    intro n m hnm heq
    have hs : S n = getTree 11 tree n := (htree n (by omega)).symm
    have hF : F n m + 0 = S n := by
      have := hsum n m hnm
      omega
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨m, hF⟩)
  intro n hn
  constructor
  · intro ha
    by_contra hnin
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnin
    obtain ⟨m, hnm, hlt1, hlt2⟩ :=
      checkLoop_sound tree 1001 0 0 hloop n (Nat.zero_le n) (by omega) hnin.1 hnin.2.1 hnin.2.2
    have hne : {d : ℕ | ∃ j : ℕ, F n j + d = S n}.Nonempty := ⟨S n, 0, by simp [F]⟩
    obtain ⟨j, hj⟩ := (Nat.sInf_mem hne)
    change F n j + a n = S n at hj
    rw [ha, add_zero] at hj
    have hS : S n = getTree 11 tree n := (htree n (by omega)).symm
    have hFm : F n m < S n := by
      have := hsum n m (by omega)
      omega
    have hFm1 : S n < F n (m + 1) := by
      have := hsum n (m + 1) (by omega)
      rw [← add_assoc] at this
      omega
    rcases le_or_gt j m with hjm | hmj
    · exact absurd (hj ▸ F_mono n hjm) (not_le.mpr hFm)
    · exact absurd (hj ▸ F_mono n hmj) (not_le.mpr hFm1)
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hz_mem 0 0 (by decide) hz0
    · exact hz_mem 2 1 (by decide) hz2
    · exact hz_mem 532 201 (by decide) hz532
