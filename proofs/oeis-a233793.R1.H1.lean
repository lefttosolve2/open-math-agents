import OMAReductions.R_oeis_a233793_R1

-- Step oeis-a233793.R1.H1: hypothesis H1 of reduction oeis-a233793.R1
-- Credit: @walterreade

namespace A233793H1

private def oddPrimes79 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private lemma oddPrimes79_sorted : oddPrimes79.Pairwise (· ≤ ·) := by decide

set_option maxRecDepth 2000 in
private lemma oddPrimes79_complete :
    ∀ p : Fin 79, p.val.Prime → p.val ≠ 2 → p.val ∈ oddPrimes79 := by decide

private def noDivList (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    match Nat.ble (Nat.add n 1) (Nat.mul d d) with
    | true => true
    | false =>
      match Nat.beq (Nat.mod n d) 0 with
      | true => false
      | false => noDivList n ds

private lemma noDivList_sound :
    ∀ (L : List ℕ) (n : ℕ), L.Pairwise (· ≤ ·) → noDivList n L = true →
      ∀ d ∈ L, d * d ≤ n → ¬ (d ∣ n)
  | [], _, _, _, _, hd, _ => nomatch hd
  | a :: ds, n, hpw, h, d, hd, hsq => by
    dsimp only [noDivList] at h
    cases hle : Nat.ble (Nat.add n 1) (Nat.mul a a) <;> rw [hle] at h
    · cases hmod : Nat.beq (Nat.mod n a) 0 <;> rw [hmod] at h
      · rcases List.mem_cons.mp hd with rfl | hmem
        · intro hdvd
          have hm0 : Nat.mod n d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [hm0] at hmod
          exact Bool.noConfusion hmod
        · exact noDivList_sound ds n (List.pairwise_cons.mp hpw).2 h d hmem hsq
      · exact Bool.noConfusion h
    · have hgt : n + 1 ≤ a * a := by
        have := Nat.le_of_ble_eq_true hle
        simpa only [Nat.add_eq, Nat.mul_eq] using this
      have hae : a ≤ d := by
        rcases List.mem_cons.mp hd with rfl | hmem
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw).1 d hmem
      have : a * a ≤ d * d := Nat.mul_le_mul hae hae
      omega

private def isPrimeOdd79 (n : ℕ) : Bool :=
  match Nat.ble 3 n with
  | false => false
  | true =>
    match Nat.ble (Nat.add n 1) 6241 with
    | false => false
    | true =>
      match Nat.beq (Nat.mod n 2) 1 with
      | false => false
      | true => noDivList n oddPrimes79

private lemma isPrimeOdd79_sound {n : ℕ} (h : isPrimeOdd79 n = true) : n.Prime ∧ n ≠ 2 := by
  dsimp only [isPrimeOdd79] at h
  cases h1 : Nat.ble 3 n <;> rw [h1] at h
  · exact Bool.noConfusion h
  · cases h2 : Nat.ble (Nat.add n 1) 6241 <;> rw [h2] at h
    · exact Bool.noConfusion h
    · cases h3 : Nat.beq (Nat.mod n 2) 1 <;> rw [h3] at h
      · exact Bool.noConfusion h
      · have hn3 : 3 ≤ n := Nat.le_of_ble_eq_true h1
        have hnlt : n < 79 * 79 := by
          have := Nat.le_of_ble_eq_true h2; simp only [Nat.add_eq] at this; omega
        have hodd : n % 2 = 1 := Nat.eq_of_beq_eq_true h3
        refine ⟨?_, by omega⟩
        by_contra hnp
        have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hsq : n.minFac * n.minFac ≤ n := by
          have := Nat.minFac_sq_le_self (by omega) hnp; simpa [sq] using this
        have hplt : n.minFac < 79 := by nlinarith
        have hne2 : n.minFac ≠ 2 := by intro h2eq; rw [h2eq] at hdvd; omega
        have hmem : n.minFac ∈ oddPrimes79 := oddPrimes79_complete ⟨n.minFac, hplt⟩ hp hne2
        exact noDivList_sound oddPrimes79 n oddPrimes79_sorted h n.minFac hmem hsq hdvd

private def ksTable : List (ℕ × ℕ) :=
  [(1, 1), (2, 3), (8, 15), (4, 7), (9, 13), (18, 39), (64, 127), (16, 31), (32, 63), (289, 307), (72, 195), (50, 93), (49, 57), (36, 91), (121, 133), (128, 255), (200, 465), (100, 217), (81, 121), (400, 961), (144, 403), (98, 171), (1024, 2047), (484, 931), (162, 363), (288, 819), (441, 741)]

private def sigmaSumAux (k : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
    match Nat.beq (Nat.mod k (Nat.add d 1)) 0 with
    | true => sigmaSumAux k d (Nat.add acc (Nat.add d 1))
    | false => sigmaSumAux k d acc

private lemma sigmaSumAux_eq (k : ℕ) :
    ∀ m acc, sigmaSumAux k m acc = acc + ∑ d ∈ (Finset.Icc 1 m).filter (· ∣ k), d
  | 0, acc => by simp [sigmaSumAux]
  | m + 1, acc => by
    dsimp only [sigmaSumAux]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    cases hmod : Nat.beq (Nat.mod k (Nat.add m 1)) 0
    · have hndvd : ¬ (m + 1 ∣ k) := by
        intro hd
        have hm0 : Nat.mod k (Nat.add m 1) = 0 := by
          change k % (m + 1) = 0
          exact Nat.mod_eq_zero_of_dvd hd
        rw [hm0] at hmod; exact Bool.noConfusion hmod
      rw [sigmaSumAux_eq k m acc, hIcc, Finset.filter_insert, if_neg hndvd]
    · have hdvd : m + 1 ∣ k := by
        have h0 : k % (m + 1) = 0 := by
          have := Nat.eq_of_beq_eq_true hmod
          exact this
        exact Nat.dvd_of_mod_eq_zero h0
      rw [sigmaSumAux_eq k m (Nat.add acc (Nat.add m 1)), hIcc, Finset.filter_insert,
          if_pos hdvd, Finset.sum_insert (by simp [hnotmem])]
      simp only [Nat.add_eq]; omega

private lemma sigma_eq_of_aux {k s : ℕ} (hk : 0 < k) (h : sigmaSumAux k k 0 = s) :
    ArithmeticFunction.sigma 1 k = s := by
  rw [ArithmeticFunction.sigma_apply]
  have hdiv : k.divisors = (Finset.Icc 1 k).filter (· ∣ k) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk, Nat.le_of_dvd hk hd⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [hdiv]
  have heq := sigmaSumAux_eq k k 0
  simp only [pow_one, zero_add] at heq ⊢
  omega

private def checkKs : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, s) :: rest =>
    match Nat.ble 1 k with
    | false => false
    | true =>
      match Nat.beq (sigmaSumAux k k 0) s with
      | false => false
      | true => checkKs rest

private lemma checkKs_sound :
    ∀ L : List (ℕ × ℕ), checkKs L = true →
      ∀ x ∈ L, 0 < x.1 ∧ ArithmeticFunction.sigma 1 x.1 = x.2
  | [], _, _, hx => nomatch hx
  | (k, s) :: rest, h, x, hx => by
    dsimp only [checkKs] at h
    cases hk : Nat.ble 1 k <;> rw [hk] at h
    · exact Bool.noConfusion h
    · cases hs : Nat.beq (sigmaSumAux k k 0) s <;> rw [hs] at h
      · exact Bool.noConfusion h
      · rcases List.mem_cons.mp hx with rfl | hmem
        · have hk1 : 0 < k := Nat.le_of_ble_eq_true hk
          exact ⟨hk1, sigma_eq_of_aux hk1 (Nat.eq_of_beq_eq_true hs)⟩
        · exact checkKs_sound rest h x hmem

set_option maxRecDepth 5000 in
private lemma ksTable_ok :
    ∀ x ∈ ksTable, 0 < x.1 ∧ ArithmeticFunction.sigma 1 x.1 = x.2 :=
  checkKs_sound ksTable rfl

private def lookupKs (i : ℕ) : List (ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => none
  | x :: xs =>
    match i with
    | 0 => some x
    | j + 1 => lookupKs j xs

private lemma lookupKs_mem :
    ∀ (L : List (ℕ × ℕ)) (i : ℕ) (x : ℕ × ℕ), lookupKs i L = some x → x ∈ L
  | [], _, _, h => by simp [lookupKs] at h
  | a :: xs, 0, x, h => by
    dsimp only [lookupKs] at h
    cases h
    exact List.mem_cons_self
  | a :: xs, j + 1, x, h => by
    dsimp only [lookupKs] at h
    exact List.mem_cons_of_mem a (lookupKs_mem xs j x h)

private def checkRow (n : ℕ) : List ℕ → Bool
  | [] => true
  | idx :: rest =>
    match lookupKs idx ksTable with
    | none => false
    | some (_, s) =>
      match Nat.ble (Nat.add s 1) (Nat.mul 2 n) with
      | false => false
      | true =>
        match isPrimeOdd79 (Nat.sub (Nat.mul 2 n) s) with
        | false => false
        | true => checkRow (Nat.add n 1) rest

private lemma checkRow_sound :
    ∀ (L : List ℕ) (n : ℕ), checkRow n L = true →
      ∀ j, n ≤ j → j < n + L.length →
        ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * j
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | idx :: rest, n, h, j, hj1, hj2 => by
    dsimp only [checkRow] at h
    cases hlk : lookupKs idx ksTable with
    | none => rw [hlk] at h; exact Bool.noConfusion h
    | some ks =>
      rw [hlk] at h
      rcases ks with ⟨k, s⟩
      dsimp only at h
      cases hlt : Nat.ble (Nat.add s 1) (Nat.mul 2 n) <;> rw [hlt] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        cases hp : isPrimeOdd79 (Nat.sub (Nat.mul 2 n) s) <;> rw [hp] at h
        · dsimp only at h; exact Bool.noConfusion h
        · dsimp only at h
          by_cases hjn : j = n
          · subst hjn
            have hmem := lookupKs_mem ksTable idx (k, s) hlk
            have ⟨hkpos, hsig⟩ := ksTable_ok (k, s) hmem
            have ⟨hprime, hne2⟩ := isPrimeOdd79_sound hp
            have hslt : s + 1 ≤ 2 * j := by
              have := Nat.le_of_ble_eq_true hlt
              simpa only [Nat.add_eq, Nat.mul_eq] using this
            refine ⟨Nat.sub (Nat.mul 2 j) s, k, hprime, hne2, hkpos, ?_⟩
            rw [hsig]
            simp only [Nat.sub_eq, Nat.mul_eq]
            omega
          · simp only [List.length_cons] at hj2
            exact checkRow_sound rest (n + 1) (by simpa only [Nat.add_eq] using h) j (by omega) (by omega)

private def checkBlocks (n : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | (cnt, L) :: rest =>
    match Nat.beq L.length cnt with
    | false => false
    | true =>
      match checkRow n L with
      | false => false
      | true => checkBlocks (Nat.add n cnt) rest

private lemma checkBlocks_sound :
    ∀ (B : List (ℕ × List ℕ)) (n tot : ℕ),
      (B.map (fun b => b.1)).sum = tot →
      checkBlocks n B = true →
      ∀ j, n ≤ j → j < n + tot →
        ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * j
  | [], n, tot, htot, _, j, h1, h2 => by
    simp only [List.map_nil, List.sum_nil] at htot; omega
  | (cnt, L) :: rest, n, tot, htot, h, j, h1, h2 => by
    dsimp only [checkBlocks] at h
    cases hlen : Nat.beq L.length cnt <;> rw [hlen] at h
    · exact Bool.noConfusion h
    · cases hrow : checkRow n L <;> rw [hrow] at h
      · exact Bool.noConfusion h
      · have hL : L.length = cnt := Nat.eq_of_beq_eq_true hlen
        simp only [List.map_cons, List.sum_cons] at htot
        by_cases hj : j < n + cnt
        · exact checkRow_sound L n hrow j h1 (by omega)
        · exact checkBlocks_sound rest (n + cnt) (tot - cnt) (by omega)
            (by simpa only [Nat.add_eq] using h) j (by omega) (by omega)

private def witnessBlocks : List (ℕ × List ℕ) := [
  (50, [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 2, 0, 0, 1, 3, 0, 1, 0, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 0]),
  (50, [0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 2, 4, 0, 1, 0, 1, 5, 0, 0, 1, 3, 3, 5, 0, 0, 1, 3, 0, 1, 4, 0, 1, 0, 1, 2, 0, 1, 2, 0, 0, 1, 3, 3, 5, 0, 0, 1, 0, 0, 1]),
  (50, [3, 3, 2, 4, 0, 1, 6, 3, 5, 7, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 3, 5, 0, 1, 2, 0, 1, 5, 0, 1, 5, 0, 0, 1, 3, 0, 1, 0, 0, 1, 3, 3, 2, 0, 1, 2, 3, 7]),
  (50, [8, 4, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 2, 4, 0, 1, 9, 0, 1, 7, 3, 2, 0, 0, 1, 0, 1, 10, 0, 1, 2, 3, 0, 1, 4, 0, 1, 7, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 0]),
  (50, [1, 5, 3, 0, 1, 4, 3, 5, 0, 0, 1, 3, 3, 8, 0, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 2, 0, 1, 8, 3, 0, 1, 0, 1, 5, 3, 0, 1]),
  (50, [0, 1, 10, 0, 1, 2, 3, 2, 8, 0, 0, 1, 3, 3, 11, 4, 2, 2, 7, 0, 1, 6, 0, 1, 7, 3, 2, 0, 1, 2, 0, 1, 10, 0, 0, 1, 3, 0, 1, 4, 3, 2, 0, 1, 2, 0, 1, 12, 0, 0]),
  (50, [1, 3, 0, 1, 4, 0, 1, 0, 0, 1, 3, 3, 2, 4, 0, 1, 6, 3, 5, 0, 0, 1, 0, 1, 5, 0, 1, 2, 0, 0, 1, 3, 3, 5, 4, 0, 1, 0, 1, 5, 0, 1, 2, 3, 0, 1, 4, 3, 5, 0]),
  (50, [1, 2, 3, 0, 1, 4, 3, 12, 0, 1, 2, 3, 0, 1, 4, 0, 1, 13, 0, 1, 0, 1, 2, 3, 0, 1, 4, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 5, 3, 4, 2, 4, 0, 1, 7, 3, 5, 0, 1, 2]),
  (50, [3, 8, 5, 0, 0, 1, 3, 3, 8, 0, 0, 1, 0, 0, 1, 3, 3, 2, 0, 1, 2, 3, 5, 5, 4, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 2, 4, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 2, 4, 2]),
  (50, [11, 14, 0, 1, 0, 1, 5, 3, 0, 1, 4, 3, 10, 0, 1, 2, 3, 0, 1, 0, 1, 5, 0, 1, 2, 0, 1, 5, 3, 2, 12, 4, 0, 1, 0, 1, 5, 0, 1, 2, 0, 1, 15, 3, 0, 1, 4, 0, 1, 7]),
  (50, [3, 2, 7, 0, 1, 0, 1, 10, 0, 0, 1, 3, 3, 5, 0, 0, 1, 3, 0, 1, 4, 3, 2, 0, 0, 1, 3, 3, 5, 0, 0, 1, 3, 0, 1, 4, 3, 2, 7, 4, 2, 14, 0, 1, 0, 0, 1, 0, 1, 2]),
  (50, [0, 1, 2, 0, 1, 8, 3, 0, 1, 4, 0, 1, 7, 0, 1, 7, 3, 2, 7, 4, 2, 6, 7, 8, 0, 0, 1, 3, 3, 5, 0, 1, 2, 3, 0, 1, 4, 3, 8, 0, 1, 2, 0, 1, 5, 0, 1, 16, 3, 0]),
  (50, [1, 4, 3, 5, 7, 0, 1, 0, 1, 11, 0, 1, 2, 0, 0, 1, 3, 0, 1, 4, 3, 2, 7, 0, 1, 7, 3, 12, 0, 1, 2, 3, 7, 5, 4, 2, 5, 0, 0, 1, 0, 1, 5, 0, 0, 1, 3, 0, 1, 0]),
  (50, [0, 1, 0, 1, 2, 3, 2, 2, 0, 0, 1, 3, 0, 1, 4, 3, 2, 7, 4, 2, 6, 5, 12, 7, 7, 8, 6, 7, 5, 0, 1, 5, 0, 1, 11, 0, 1, 12, 3, 0, 1, 4, 3, 8, 7, 4, 2, 7, 0, 1]),
  (50, [7, 3, 10, 0, 1, 2, 3, 13, 5, 4, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 0, 0, 1, 3, 0, 1, 4, 3, 2, 7, 0, 1, 17, 3, 12, 0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1]),
  (50, [2, 3, 2, 5, 0, 1, 8, 3, 7, 5, 0, 1, 5, 3, 0, 1, 4, 3, 12, 7, 0, 1, 18, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 0, 1, 11, 3, 0, 1, 0, 1, 5, 3, 4, 2, 4, 0, 1, 0]),
  (50, [1, 5, 0, 0, 1, 0, 1, 5, 0, 0, 1, 3, 0, 1, 4, 3, 2, 0, 1, 2, 3, 5, 5, 4, 2, 12, 17, 0, 1, 13, 0, 1, 0, 0, 1, 3, 3, 2, 4, 2, 2, 6, 7, 8, 13, 0, 1, 0, 0, 1]),
  (50, [3, 3, 2, 0, 1, 2, 3, 13, 8, 0, 0, 1, 3, 3, 5, 0, 1, 2, 3, 0, 1, 4, 0, 1, 7, 0, 1, 13, 0, 1, 7, 3, 2, 17, 4, 2, 17, 0, 1, 19, 0, 1, 0, 0, 1, 3, 3, 2, 4, 0]),
  (50, [1, 9, 3, 8, 0, 1, 2, 3, 7, 5, 0, 1, 5, 3, 0, 1, 4, 3, 5, 7, 4, 2, 0, 1, 8, 3, 14, 12, 4, 0, 1, 14, 0, 1, 0, 0, 1, 0, 0, 1, 3, 3, 2, 0, 1, 2, 3, 7, 5, 0]),
  (50, [1, 5, 0, 1, 5, 0, 1, 5, 3, 2, 8, 4, 2, 8, 0, 0, 1, 3, 3, 8, 4, 2, 2, 0, 0, 1, 3, 3, 11, 4, 2, 2, 13, 5, 5, 0, 1, 10, 0, 1, 10, 3, 0, 1, 4, 0, 1, 0, 0, 1]),
  (50, [0, 1, 2, 3, 0, 1, 4, 0, 1, 13, 3, 2, 0, 0, 1, 3, 3, 5, 0, 1, 2, 3, 7, 5, 4, 0, 1, 7, 3, 8, 0, 1, 2, 0, 1, 8, 3, 2, 8, 0, 0, 1, 0, 0, 1, 3, 3, 2, 0, 1]),
  (50, [2, 3, 5, 12, 0, 0, 1, 3, 3, 5, 4, 2, 2, 0, 0, 1, 3, 0, 1, 0, 0, 1, 3, 3, 2, 0, 1, 2, 3, 0, 1, 4, 3, 5, 7, 4, 2, 13, 0, 1, 7, 3, 12, 13, 4, 2, 6, 12, 5, 13]),
  (50, [0, 1, 0, 1, 10, 0, 1, 2, 3, 0, 1, 4, 3, 11, 13, 4, 2, 0, 0, 1, 0, 1, 10, 3, 0, 1, 4, 3, 5, 18, 4, 2, 0, 0, 1, 0, 1, 5, 3, 0, 1, 4, 0, 1, 20, 0, 1, 0, 1, 2]),
  (50, [3, 4, 2, 0, 0, 1, 3, 3, 5, 4, 2, 2, 7, 8, 5, 0, 1, 12, 0, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 2, 3, 2, 12, 4, 0, 1, 14, 0, 1, 0, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1]),
  (50, [2, 3, 2, 5, 0, 1, 5, 0, 1, 5, 0, 1, 5, 3, 2, 8, 4, 0, 1, 0, 1, 8, 0, 1, 2, 3, 2, 21, 0, 1, 11, 3, 0, 1, 4, 0, 1, 0, 1, 2, 3, 4, 2, 4, 2, 12, 22, 7, 8, 13]),
  (50, [0, 1, 7, 3, 5, 13, 4, 2, 6, 0, 1, 6, 3, 8, 0, 1, 2, 3, 0, 1, 0, 1, 21, 0, 0, 1, 3, 0, 1, 4, 3, 2, 13, 4, 2, 7, 10, 5, 0, 1, 8, 3, 7, 5, 0, 0, 1, 3, 3, 8]),
  (50, [4, 2, 2, 0, 1, 8, 3, 0, 1, 0, 1, 15, 3, 4, 2, 0, 1, 21, 3, 8, 11, 4, 0, 1, 7, 3, 5, 0, 0, 1, 0, 1, 10, 3, 0, 1, 4, 0, 1, 13, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1]),
  (50, [2, 3, 0, 1, 0, 0, 1, 3, 0, 1, 4, 3, 2, 0, 0, 1, 3, 3, 8, 0, 1, 2, 3, 0, 1, 0, 1, 5, 3, 4, 2, 4, 0, 1, 7, 3, 8, 0, 1, 2, 3, 12, 5, 0, 0, 1, 3, 0, 1, 0]),
  (50, [0, 1, 3, 3, 2, 4, 2, 2, 0, 1, 12, 3, 7, 5, 4, 0, 1, 0, 1, 5, 0, 1, 2, 3, 0, 1, 4, 0, 1, 0, 1, 2, 3, 4, 2, 4, 2, 10, 0, 1, 11, 3, 0, 1, 4, 3, 5, 0, 1, 2]),
  (50, [0, 1, 12, 0, 1, 8, 3, 0, 1, 4, 3, 5, 0, 1, 2, 3, 5, 21, 0, 1, 12, 3, 7, 8, 4, 0, 1, 0, 1, 10, 0, 1, 2, 0, 0, 1, 3, 3, 8, 4, 2, 2, 7, 8, 5, 7, 5, 10, 0, 0]),
  (50, [1, 3, 3, 5, 0, 1, 2, 3, 0, 1, 0, 1, 12, 3, 4, 2, 4, 0, 1, 0, 1, 11, 3, 0, 1, 4, 3, 5, 13, 0, 1, 6, 0, 1, 7, 3, 2, 18, 0, 1, 0, 1, 5, 0, 1, 2, 3, 2, 5, 4]),
  (50, [2, 5, 9, 0, 1, 7, 3, 5, 0, 0, 1, 3, 3, 8, 4, 2, 2, 0, 1, 8, 3, 8, 5, 4, 2, 11, 17, 5, 5, 18, 0, 1, 0, 0, 1, 3, 3, 2, 4, 0, 1, 17, 0, 1, 0, 1, 2, 3, 4, 2]),
  (50, [0, 1, 5, 0, 1, 11, 3, 0, 1, 0, 1, 5, 3, 0, 1, 4, 3, 12, 7, 4, 2, 6, 7, 8, 0, 0, 1, 0, 0, 1, 3, 3, 2, 4, 0, 1, 9, 3, 8, 7, 4, 2, 7, 7, 5, 13, 5, 5, 0, 0]),
  (50, [1, 3, 0, 1, 4, 0, 1, 6, 0, 1, 0, 1, 2, 0, 0, 1, 3, 3, 5, 4, 0, 1, 0, 1, 5, 3, 4, 2, 0, 0, 1, 3, 3, 5, 0, 0, 1, 3, 3, 5, 4, 2, 2, 0, 0, 1, 3, 3, 5, 4]),
  (50, [2, 2, 0, 1, 5, 0, 1, 12, 3, 2, 8, 4, 2, 5, 14, 0, 1, 7, 3, 21, 7, 4, 2, 0, 1, 8, 3, 0, 1, 0, 0, 1, 0, 0, 1, 3, 3, 2, 4, 2, 2, 6, 7, 12, 0, 1, 5, 3, 0, 1]),
  (50, [4, 3, 5, 18, 0, 1, 6, 0, 1, 7, 3, 2, 0, 0, 1, 0, 1, 5, 0, 0, 1, 3, 0, 1, 4, 3, 2, 0, 0, 1, 3, 3, 5, 4, 0, 1, 6, 3, 5, 0, 0, 1, 3, 3, 8, 0, 1, 2, 3, 7]),
  (50, [8, 4, 0, 1, 7, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 4, 0, 1, 23, 0, 1, 7, 3, 2, 7, 4, 2, 0, 1, 12, 3, 7, 5, 0, 0, 1, 0, 1, 5, 3, 2, 2, 4, 0, 1, 9, 0, 1, 0]),
  (50, [1, 2, 3, 0, 1, 4, 3, 21, 0, 1, 2, 3, 0, 1, 4, 0, 1, 18, 0, 1, 6, 3, 2, 7, 4, 2, 17, 7, 8, 0, 1, 5, 0, 0, 1, 3, 3, 5, 0, 1, 2, 3, 13, 8, 4, 0, 1, 0, 1, 8]),
  (50, [0, 1, 2, 3, 2, 21, 4, 2, 11, 0, 0, 1, 3, 3, 5, 0, 1, 2, 3, 5, 21, 4, 0, 1, 0, 0, 1, 3, 3, 2, 0, 1, 2, 3, 5, 24, 4, 0, 1, 0, 1, 5, 3, 0, 1, 4, 3, 21, 18, 4]),
  (50, [2, 6, 0, 1, 0, 1, 5, 0, 0, 1, 0, 1, 5, 0, 0, 1, 3, 3, 8, 4, 0, 1, 0, 1, 8, 3, 4, 2, 4, 2, 12, 14, 0, 1, 13, 3, 12, 7, 4, 2, 18, 5, 12, 0, 1, 8, 3, 7, 12, 0]),
  (50, [0, 1, 0, 1, 11, 0, 1, 2, 0, 0, 1, 3, 0, 1, 4, 3, 2, 7, 4, 2, 7, 5, 10, 0, 0, 1, 3, 0, 1, 4, 3, 2, 18, 4, 2, 0, 1, 12, 0, 1, 8, 3, 2, 5, 0, 0, 1, 3, 0, 1]),
  (50, [4, 3, 2, 7, 0, 1, 6, 3, 8, 7, 4, 2, 0, 0, 1, 0, 1, 5, 0, 1, 2, 3, 2, 5, 4, 0, 1, 0, 0, 1, 3, 3, 2, 4, 2, 2, 6, 0, 1, 13, 3, 12, 7, 4, 2, 18, 5, 5, 6, 0]),
  (50, [1, 6, 3, 12, 0, 1, 2, 0, 0, 1, 3, 3, 21, 0, 0, 1, 3, 3, 5, 0, 0, 1, 3, 3, 11, 0, 1, 2, 0, 0, 1, 3, 3, 5, 0, 0, 1, 3, 3, 5, 0, 1, 2, 0, 1, 8, 3, 0, 1, 4]),
  (50, [3, 8, 13, 4, 2, 7, 8, 12, 7, 5, 8, 20, 0, 1, 13, 3, 5, 0, 0, 1, 3, 3, 10, 0, 1, 2, 3, 0, 1, 4, 0, 1, 7, 3, 2, 0, 1, 2, 3, 11, 12, 4, 2, 8, 0, 1, 5, 0, 1, 5]),
  (50, [3, 2, 15, 0, 1, 12, 3, 13, 8, 0, 0, 1, 3, 3, 11, 4, 2, 2, 7, 0, 1, 17, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 10, 3, 2, 15, 4, 2, 5, 0, 0, 1, 3, 3, 10, 0, 1, 2, 3, 5]),
  (50, [8, 4, 0, 1, 7, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 2, 4, 2, 12, 13, 7, 5, 0, 0, 1, 3, 3, 5, 4, 0, 1, 17, 0, 1, 13, 3, 2, 7, 4, 2, 0, 1, 5, 3, 0, 1, 4, 0, 1, 18]),
  (50, [0, 1, 13, 3, 2, 7, 4, 2, 6, 0, 1, 17, 3, 5, 20, 4, 2, 0, 0, 1, 0, 1, 12, 0, 0, 1, 3, 0, 1, 4, 0, 1, 7, 3, 2, 0, 1, 2, 0, 1, 8, 3, 2, 5, 0, 1, 5, 3, 8, 5]),
  (50, [0, 1, 12, 3, 5, 8, 4, 2, 8, 0, 0, 1, 3, 0, 1, 0, 1, 2, 3, 4, 2, 4, 2, 11, 0, 1, 11, 3, 0, 1, 4, 3, 5, 13, 4, 2, 6, 12, 12, 7, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0]),
  (50, [1, 3, 3, 21, 4, 0, 1, 0, 1, 5, 3, 4, 2, 4, 0, 1, 14, 3, 5, 13, 4, 2, 7, 8, 5, 18, 5, 12, 6, 0, 1, 17, 3, 5, 0, 1, 2, 0, 1, 11, 3, 2, 12, 0, 1, 8, 3, 10, 5, 4]),
  (50, [0, 1, 7, 0, 1, 6, 3, 2, 0, 1, 2, 3, 5, 21, 0, 0, 1, 0, 1, 5, 0, 1, 2, 3, 0, 1, 4, 0, 1, 7, 3, 2, 0, 0, 1, 0, 1, 10, 3, 2, 2, 4, 0, 1, 18, 0, 1, 7, 0, 1]),
  (50, [0, 1, 2, 0, 0, 1, 3, 3, 8, 0, 0, 1, 3, 3, 5, 4, 2, 2, 0, 1, 12, 3, 5, 5, 0, 1, 8, 3, 0, 1, 4, 3, 12, 7, 4, 2, 14, 0, 1, 0, 1, 8, 0, 1, 2, 3, 2, 5, 0, 0]),
  (50, [1, 3, 0, 1, 4, 0, 1, 7, 0, 1, 18, 3, 2, 7, 4, 2, 6, 7, 5, 13, 7, 5, 0, 1, 5, 0, 1, 5, 3, 2, 8, 4, 0, 1, 0, 1, 8, 3, 0, 1, 4, 3, 10, 0, 1, 2, 3, 0, 1, 4]),
  (50, [3, 5, 6, 0, 1, 6, 3, 5, 7, 4, 2, 6, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 2, 4, 2, 12, 17, 7, 8, 0, 1, 5, 3, 5, 5, 0, 1, 21, 0, 0, 1, 3, 3, 8, 4, 2, 2, 0, 1, 11]),
  (50, [0, 1, 10, 0, 1, 10, 3, 2, 5, 4, 0, 1, 7, 3, 15, 0, 1, 2, 3, 5, 8, 4, 0, 1, 0, 1, 15, 3, 4, 2, 4, 2, 21, 13, 5, 11, 20, 7, 12, 0, 1, 5, 0, 1, 10, 0, 1, 21, 0, 1]),
  (50, [12, 3, 0, 1, 4, 0, 1, 0, 0, 1, 3, 3, 2, 4, 0, 1, 6, 0, 1, 0, 0, 1, 3, 0, 1, 4, 3, 2, 6, 4, 2, 14, 7, 5, 0, 1, 5, 0, 0, 1, 0, 1, 5, 3, 2, 2, 4, 2, 8, 0]),
  (50, [0, 1, 0, 1, 8, 3, 2, 2, 0, 0, 1, 3, 0, 1, 0, 1, 2, 3, 4, 2, 4, 2, 25, 7, 7, 26, 20, 0, 1, 7, 0, 1, 13, 0, 1, 0, 1, 2, 3, 0, 1, 4, 3, 8, 0, 1, 2, 3, 7, 5]),
  (50, [4, 2, 5, 13, 7, 12, 17, 13, 5, 7, 0, 1, 6, 3, 8, 6, 4, 2, 0, 0, 1, 3, 0, 1, 0, 0, 1, 0, 0, 1, 3, 3, 2, 0, 1, 2, 3, 7, 5, 4, 0, 1, 7, 0, 1, 0, 1, 2, 3, 0]),
  (50, [1, 4, 3, 8, 0, 1, 2, 0, 1, 5, 3, 2, 5, 4, 2, 11, 17, 0, 1, 0, 0, 1, 3, 0, 1, 4, 3, 2, 13, 4, 2, 6, 7, 24, 7, 7, 5, 6, 0, 1, 0, 1, 5, 3, 0, 1, 4, 3, 8, 0]),
  (50, [1, 2, 0, 1, 8, 0, 1, 5, 3, 0, 1, 4, 0, 1, 7, 3, 2, 7, 0, 1, 0, 1, 12, 0, 0, 1, 3, 0, 1, 0, 1, 2, 0, 0, 1, 3, 3, 5, 0, 0, 1, 3, 3, 5, 4, 2, 2, 0, 1, 8]),
  (49, [0, 1, 5, 3, 2, 8, 4, 2, 5, 18, 0, 1, 0, 1, 8, 3, 4, 2, 0, 1, 8, 3, 13, 11, 4, 0, 1, 7, 3, 5, 18, 4, 2, 7, 13, 11, 6, 5, 12, 0, 1, 8, 0, 1, 5, 3, 2, 21, 4])
]

private lemma witnessBlocks_sum : (witnessBlocks.map (fun b => b.1)).sum = 2999 := rfl

private lemma witnessBlocks_ok : checkBlocks 2 witnessBlocks = true := rfl

theorem solve : OMA.R_oeis_a233793_R1.H1 := by
  intro n hn1 hn2
  exact checkBlocks_sound witnessBlocks 2 2999 witnessBlocks_sum witnessBlocks_ok n (by omega) (by omega)

end A233793H1

theorem OMA.solution : OMA.R_oeis_a233793_R1.H1 := A233793H1.solve
