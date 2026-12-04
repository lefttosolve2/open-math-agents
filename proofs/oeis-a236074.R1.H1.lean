import OMAReductions.R_oeis_a236074_R1

-- Step oeis-a236074.R1.H1: hypothesis H1 of reduction oeis-a236074.R1
-- Credit: @edward

open OMA.S_oeis_a236074

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private def isPrime83 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => n == p || n % p != 0)

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  intro p hp
  repeat' (rcases List.mem_cons.mp hp with rfl | hp; · norm_num)
  cases hp

private lemma prime_lt_89_mem {p : ℕ} (hp : Nat.Prime p) (h89 : p < 89) :
    p ∈ smallPrimes := by
  by_contra hmem
  have h2 : 2 ≤ p := hp.two_le
  have hnot : ∀ q ∈ ([2, 3, 5, 7] : List ℕ), p % q ≠ 0 := by
    intro q hq hmod
    have hqp : Nat.Prime q := by
      repeat' (rcases List.mem_cons.mp hq with rfl | hq; · norm_num)
      cases hq
    have hq_mem : q ∈ smallPrimes := by
      repeat' (rcases List.mem_cons.mp hq with rfl | hq; · decide)
      cases hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · exact hqp.ne_one rfl
    · exact hmem hq_mem
  have hmem_dec : (List.range 89).all (fun k =>
      !(decide (k % 2 ≠ 0) && decide (k % 3 ≠ 0) && decide (k % 5 ≠ 0) && decide (k % 7 ≠ 0)) ||
      decide (k < 2) || smallPrimes.contains k) = true := by decide
  have hk := List.all_eq_true.mp hmem_dec p (List.mem_range.mpr h89)
  have h2357 : (decide (p % 2 ≠ 0) && decide (p % 3 ≠ 0) && decide (p % 5 ≠ 0) && decide (p % 7 ≠ 0)) = true := by
    simp [hnot 2 (by simp), hnot 3 (by simp), hnot 5 (by simp), hnot 7 (by simp)]
  simp only [h2357, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_eq_mem] at hk
  rcases hk with hk | hk
  · omega
  · exact hmem hk

private lemma isPrime83_iff {n : ℕ} (hn : n < 7921) :
    isPrime83 n = true ↔ Nat.Prime n := by
  constructor
  · intro h
    simp only [isPrime83, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hmf_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt89 : n.minFac < 89 := by nlinarith
    have hmf_mem := prime_lt_89_mem hmf_prime hmf_lt89
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_ne : n ≠ n.minFac := by
      intro heq; rw [heq] at hnp; exact hnp hmf_prime
    rcases hall n.minFac hmf_mem with heq | hmod
    · exact hmf_ne heq
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    simp only [isPrime83, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun p hmem => ?_⟩
    by_cases heq : n = p
    · exact Or.inl heq
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hpp : Nat.Prime p := smallPrimes_prime p hmem
      rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl
      · exact hpp.ne_one rfl
      · exact heq rfl

private def countSpan2 : ℕ → ℕ → ℕ
  | 0, lo => if isPrime83 lo then 1 else 0
  | d + 1, lo => countSpan2 d lo + countSpan2 d (lo + 2 ^ d)

private lemma countSpan2_eq (d lo : ℕ) (h : lo + 2 ^ d ≤ 7921) :
    Nat.count Nat.Prime (lo + 2 ^ d) = Nat.count Nat.Prime lo + countSpan2 d lo := by
  classical
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero, countSpan2]
    rw [Nat.count_succ]
    have hiff := isPrime83_iff (by omega : lo < 7921)
    by_cases hp : Nat.Prime lo
    · rw [if_pos hp, if_pos (hiff.mpr hp)]
    · rw [if_neg hp, if_neg (fun h1 => hp (hiff.mp h1)), add_zero]
  | succ d ih =>
    have hpow : lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d := by ring
    have hle1 : lo + 2 ^ d ≤ 7921 := by
      have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
      omega
    rw [hpow, ih (lo + 2 ^ d) (by rw [← hpow]; exact h), ih lo hle1, countSpan2, add_assoc]

private def countUp : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, lo => (if isPrime83 lo then 1 else 0) + countUp m (lo + 1)

private lemma countUp_eq (m lo : ℕ) (h : lo + m ≤ 7921) :
    Nat.count Nat.Prime (lo + m) = Nat.count Nat.Prime lo + countUp m lo := by
  classical
  induction m generalizing lo with
  | zero => simp [countUp]
  | succ m ih =>
    have h1 : lo + (m + 1) = (lo + 1) + m := by omega
    rw [h1, ih (lo + 1) (by omega), Nat.count_succ, countUp]
    have hiff := isPrime83_iff (by omega : lo < 7921)
    by_cases hp : Nat.Prime lo
    · rw [if_pos hp, if_pos (hiff.mpr hp)]; omega
    · rw [if_neg hp, if_neg (fun h1 => hp (hiff.mp h1))]; omega

private lemma la {n k : ℕ} (h1 : n ≤ k) (h2 : k ≤ n) : k = n := Nat.le_antisymm h2 h1
private lemma nl {n k : ℕ} (h : ¬ n ≤ k) : k + 1 ≤ n := Nat.not_le.mp h

private lemma pos_of_mem {n k : ℕ} (hk : P n k) : 0 < a n := by
  unfold a
  have hsub : {t : ℕ | P n t} ⊆ ↑(Finset.range n) := fun t ht =>
    Finset.mem_coe.mpr (Finset.mem_range.mpr ht.2.1)
  have hfin : {t : ℕ | P n t}.Finite := (Finset.finite_toSet _).subset hsub
  exact (Set.ncard_pos hfin).mpr ⟨k, hk⟩

private abbrev GoodP (P0 : ℕ) : Prop :=
  P0.Prime ∧ (pr (2 * P0) - 2 * pr P0).Prime ∧ (pr P0 - 2 * pr ((P0 - 1) / 2)).Prime

private lemma mk_P {n k m tk tm P0 : ℕ} (hk0 : 0 < k) (hm0 : 0 < m) (hkm : k + m = n)
    (htk : Nat.totient k = tk) (htm : Nat.totient m = tm)
    (hdiv : 6 ∣ tm) (hp : tk + tm / 6 + 1 = P0) (hg : GoodP P0) : 0 < a n := by
  apply pos_of_mem (n := n) (k := k)
  have hmn : n - k = m := by omega
  have hp_eq : p n k = P0 := by simp only [p, hmn, htk, htm, hp]
  refine ⟨hk0, by omega, by rw [hmn, htm]; exact hdiv, ?_, ?_, ?_⟩
  · rw [hp_eq]; exact hg.1
  · rw [hp_eq]; exact hg.2.1
  · rw [hp_eq]; exact hg.2.2

private lemma c0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
private lemma c1 : Nat.count Nat.Prime 64 = 18 := by rw [show 64 = 0 + 2 ^ 6 from rfl, countSpan2_eq 6 0 (by omega), c0, show countSpan2 6 0 = 18 from rfl]
private lemma c2 : Nat.count Nat.Prime 128 = 31 := by rw [show 128 = 64 + 2 ^ 6 from rfl, countSpan2_eq 6 64 (by omega), c1, show countSpan2 6 64 = 13 from rfl]
private lemma c3 : Nat.count Nat.Prime 192 = 43 := by rw [show 192 = 128 + 2 ^ 6 from rfl, countSpan2_eq 6 128 (by omega), c2, show countSpan2 6 128 = 12 from rfl]
private lemma c4 : Nat.count Nat.Prime 256 = 54 := by rw [show 256 = 192 + 2 ^ 6 from rfl, countSpan2_eq 6 192 (by omega), c3, show countSpan2 6 192 = 11 from rfl]
private lemma c5 : Nat.count Nat.Prime 320 = 66 := by rw [show 320 = 256 + 2 ^ 6 from rfl, countSpan2_eq 6 256 (by omega), c4, show countSpan2 6 256 = 12 from rfl]
private lemma c6 : Nat.count Nat.Prime 384 = 76 := by rw [show 384 = 320 + 2 ^ 6 from rfl, countSpan2_eq 6 320 (by omega), c5, show countSpan2 6 320 = 10 from rfl]
private lemma c7 : Nat.count Nat.Prime 448 = 86 := by rw [show 448 = 384 + 2 ^ 6 from rfl, countSpan2_eq 6 384 (by omega), c6, show countSpan2 6 384 = 10 from rfl]
private lemma c8 : Nat.count Nat.Prime 512 = 97 := by rw [show 512 = 448 + 2 ^ 6 from rfl, countSpan2_eq 6 448 (by omega), c7, show countSpan2 6 448 = 11 from rfl]
private lemma c9 : Nat.count Nat.Prime 576 = 105 := by rw [show 576 = 512 + 2 ^ 6 from rfl, countSpan2_eq 6 512 (by omega), c8, show countSpan2 6 512 = 8 from rfl]
private lemma c10 : Nat.count Nat.Prime 640 = 115 := by rw [show 640 = 576 + 2 ^ 6 from rfl, countSpan2_eq 6 576 (by omega), c9, show countSpan2 6 576 = 10 from rfl]
private lemma c11 : Nat.count Nat.Prime 704 = 126 := by rw [show 704 = 640 + 2 ^ 6 from rfl, countSpan2_eq 6 640 (by omega), c10, show countSpan2 6 640 = 11 from rfl]
private lemma c12 : Nat.count Nat.Prime 768 = 135 := by rw [show 768 = 704 + 2 ^ 6 from rfl, countSpan2_eq 6 704 (by omega), c11, show countSpan2 6 704 = 9 from rfl]
private lemma c13 : Nat.count Nat.Prime 832 = 145 := by rw [show 832 = 768 + 2 ^ 6 from rfl, countSpan2_eq 6 768 (by omega), c12, show countSpan2 6 768 = 10 from rfl]
private lemma c14 : Nat.count Nat.Prime 896 = 154 := by rw [show 896 = 832 + 2 ^ 6 from rfl, countSpan2_eq 6 832 (by omega), c13, show countSpan2 6 832 = 9 from rfl]
private lemma c15 : Nat.count Nat.Prime 960 = 162 := by rw [show 960 = 896 + 2 ^ 6 from rfl, countSpan2_eq 6 896 (by omega), c14, show countSpan2 6 896 = 8 from rfl]
private lemma c16 : Nat.count Nat.Prime 1024 = 172 := by rw [show 1024 = 960 + 2 ^ 6 from rfl, countSpan2_eq 6 960 (by omega), c15, show countSpan2 6 960 = 10 from rfl]
private lemma c17 : Nat.count Nat.Prime 1088 = 181 := by rw [show 1088 = 1024 + 2 ^ 6 from rfl, countSpan2_eq 6 1024 (by omega), c16, show countSpan2 6 1024 = 9 from rfl]
private lemma c18 : Nat.count Nat.Prime 1152 = 190 := by rw [show 1152 = 1088 + 2 ^ 6 from rfl, countSpan2_eq 6 1088 (by omega), c17, show countSpan2 6 1088 = 9 from rfl]
private lemma c19 : Nat.count Nat.Prime 1216 = 198 := by rw [show 1216 = 1152 + 2 ^ 6 from rfl, countSpan2_eq 6 1152 (by omega), c18, show countSpan2 6 1152 = 8 from rfl]
private lemma c20 : Nat.count Nat.Prime 1280 = 207 := by rw [show 1280 = 1216 + 2 ^ 6 from rfl, countSpan2_eq 6 1216 (by omega), c19, show countSpan2 6 1216 = 9 from rfl]
private lemma c21 : Nat.count Nat.Prime 1344 = 217 := by rw [show 1344 = 1280 + 2 ^ 6 from rfl, countSpan2_eq 6 1280 (by omega), c20, show countSpan2 6 1280 = 10 from rfl]
private lemma c22 : Nat.count Nat.Prime 1408 = 222 := by rw [show 1408 = 1344 + 2 ^ 6 from rfl, countSpan2_eq 6 1344 (by omega), c21, show countSpan2 6 1344 = 5 from rfl]

private lemma p2 : Nat.Prime 2 := by norm_num
private lemma p3 : Nat.Prime 3 := by norm_num
private lemma p5 : Nat.Prime 5 := by norm_num
private lemma p7 : Nat.Prime 7 := by norm_num
private lemma p11 : Nat.Prime 11 := by norm_num
private lemma p13 : Nat.Prime 13 := by norm_num
private lemma p17 : Nat.Prime 17 := by norm_num
private lemma p19 : Nat.Prime 19 := by norm_num
private lemma p23 : Nat.Prime 23 := by norm_num
private lemma p29 : Nat.Prime 29 := by norm_num
private lemma p31 : Nat.Prime 31 := by norm_num
private lemma p37 : Nat.Prime 37 := by norm_num
private lemma p41 : Nat.Prime 41 := by norm_num
private lemma p43 : Nat.Prime 43 := by norm_num
private lemma p47 : Nat.Prime 47 := by norm_num
private lemma p53 : Nat.Prime 53 := by norm_num
private lemma p59 : Nat.Prime 59 := by norm_num
private lemma p61 : Nat.Prime 61 := by norm_num
private lemma p67 : Nat.Prime 67 := by norm_num
private lemma p71 : Nat.Prime 71 := by norm_num
private lemma p73 : Nat.Prime 73 := by norm_num
private lemma p79 : Nat.Prime 79 := by norm_num
private lemma p83 : Nat.Prime 83 := by norm_num
private lemma p89 : Nat.Prime 89 := by norm_num
private lemma p97 : Nat.Prime 97 := by norm_num
private lemma p101 : Nat.Prime 101 := by norm_num
private lemma p103 : Nat.Prime 103 := by norm_num
private lemma p109 : Nat.Prime 109 := by norm_num
private lemma p127 : Nat.Prime 127 := by norm_num
private lemma p137 : Nat.Prime 137 := by norm_num
private lemma p139 : Nat.Prime 139 := by norm_num
private lemma p151 : Nat.Prime 151 := by norm_num
private lemma p157 : Nat.Prime 157 := by norm_num
private lemma p163 : Nat.Prime 163 := by norm_num
private lemma p167 : Nat.Prime 167 := by norm_num
private lemma p181 : Nat.Prime 181 := by norm_num
private lemma p199 : Nat.Prime 199 := by norm_num
private lemma p211 : Nat.Prime 211 := by norm_num
private lemma p223 : Nat.Prime 223 := by norm_num
private lemma p229 : Nat.Prime 229 := by norm_num
private lemma p233 : Nat.Prime 233 := by norm_num
private lemma p241 : Nat.Prime 241 := by norm_num
private lemma p251 : Nat.Prime 251 := by norm_num
private lemma p271 : Nat.Prime 271 := by norm_num
private lemma p277 : Nat.Prime 277 := by norm_num
private lemma p283 : Nat.Prime 283 := by norm_num
private lemma p337 : Nat.Prime 337 := by norm_num
private lemma p349 : Nat.Prime 349 := by norm_num
private lemma p373 : Nat.Prime 373 := by norm_num
private lemma p397 : Nat.Prime 397 := by norm_num
private lemma p401 : Nat.Prime 401 := by norm_num
private lemma p409 : Nat.Prime 409 := by norm_num
private lemma p421 : Nat.Prime 421 := by norm_num
private lemma p433 : Nat.Prime 433 := by norm_num
private lemma p457 : Nat.Prime 457 := by norm_num
private lemma p463 : Nat.Prime 463 := by norm_num
private lemma p547 : Nat.Prime 547 := by norm_num
private lemma p563 : Nat.Prime 563 := by norm_num
private lemma p577 : Nat.Prime 577 := by norm_num
private lemma p599 : Nat.Prime 599 := by norm_num
private lemma p929 : Nat.Prime 929 := by norm_num
private lemma p1231 : Nat.Prime 1231 := by norm_num
private lemma p1277 : Nat.Prime 1277 := by norm_num
private lemma p1361 : Nat.Prime 1361 := by norm_num

private lemma pr14 : pr 14 = 43 := by rw [pr, show 14 - 1 = 13 from rfl, ← (by rw [show 43 = 0 + 43 from rfl, countUp_eq 43 0 (by omega), c0]; rfl : Nat.count Nat.Prime 43 = 13), Nat.nth_count p43]
private lemma pr29 : pr 29 = 109 := by rw [pr, show 29 - 1 = 28 from rfl, ← (by rw [show 109 = 64 + 45 from rfl, countUp_eq 45 64 (by omega), c1]; rfl : Nat.count Nat.Prime 109 = 28), Nat.nth_count p109]
private lemma pr39 : pr 39 = 167 := by rw [pr, show 39 - 1 = 38 from rfl, ← (by rw [show 167 = 128 + 39 from rfl, countUp_eq 39 128 (by omega), c2]; rfl : Nat.count Nat.Prime 167 = 38), Nat.nth_count p167]
private lemma pr50 : pr 50 = 229 := by rw [pr, show 50 - 1 = 49 from rfl, ← (by rw [show 229 = 192 + 37 from rfl, countUp_eq 37 192 (by omega), c3]; rfl : Nat.count Nat.Prime 229 = 49), Nat.nth_count p229]
private lemma pr51 : pr 51 = 233 := by rw [pr, show 51 - 1 = 50 from rfl, ← (by rw [show 233 = 192 + 41 from rfl, countUp_eq 41 192 (by omega), c3]; rfl : Nat.count Nat.Prime 233 = 50), Nat.nth_count p233]
private lemma pr54 : pr 54 = 251 := by rw [pr, show 54 - 1 = 53 from rfl, ← (by rw [show 251 = 192 + 59 from rfl, countUp_eq 59 192 (by omega), c3]; rfl : Nat.count Nat.Prime 251 = 53), Nat.nth_count p251]
private lemma pr58 : pr 58 = 271 := by rw [pr, show 58 - 1 = 57 from rfl, ← (by rw [show 271 = 256 + 15 from rfl, countUp_eq 15 256 (by omega), c4]; rfl : Nat.count Nat.Prime 271 = 57), Nat.nth_count p271]
private lemma pr79 : pr 79 = 401 := by rw [pr, show 79 - 1 = 78 from rfl, ← (by rw [show 401 = 384 + 17 from rfl, countUp_eq 17 384 (by omega), c6]; rfl : Nat.count Nat.Prime 401 = 78), Nat.nth_count p401]
private lemma pr101 : pr 101 = 547 := by rw [pr, show 101 - 1 = 100 from rfl, ← (by rw [show 547 = 512 + 35 from rfl, countUp_eq 35 512 (by omega), c8]; rfl : Nat.count Nat.Prime 547 = 100), Nat.nth_count p547]
private lemma pr103 : pr 103 = 563 := by rw [pr, show 103 - 1 = 102 from rfl, ← (by rw [show 563 = 512 + 51 from rfl, countUp_eq 51 512 (by omega), c8]; rfl : Nat.count Nat.Prime 563 = 102), Nat.nth_count p563]
private lemma pr109 : pr 109 = 599 := by rw [pr, show 109 - 1 = 108 from rfl, ← (by rw [show 599 = 576 + 23 from rfl, countUp_eq 23 576 (by omega), c9]; rfl : Nat.count Nat.Prime 599 = 108), Nat.nth_count p599]
private lemma pr158 : pr 158 = 929 := by rw [pr, show 158 - 1 = 157 from rfl, ← (by rw [show 929 = 896 + 33 from rfl, countUp_eq 33 896 (by omega), c14]; rfl : Nat.count Nat.Prime 929 = 157), Nat.nth_count p929]
private lemma pr202 : pr 202 = 1231 := by rw [pr, show 202 - 1 = 201 from rfl, ← (by rw [show 1231 = 1216 + 15 from rfl, countUp_eq 15 1216 (by omega), c19]; rfl : Nat.count Nat.Prime 1231 = 201), Nat.nth_count p1231]
private lemma pr206 : pr 206 = 1277 := by rw [pr, show 206 - 1 = 205 from rfl, ← (by rw [show 1277 = 1216 + 61 from rfl, countUp_eq 61 1216 (by omega), c19]; rfl : Nat.count Nat.Prime 1277 = 205), Nat.nth_count p1277]
private lemma pr218 : pr 218 = 1361 := by rw [pr, show 218 - 1 = 217 from rfl, ← (by rw [show 1361 = 1344 + 17 from rfl, countUp_eq 17 1344 (by omega), c21]; rfl : Nat.count Nat.Prime 1361 = 217), Nat.nth_count p1361]

private lemma gp29 : GoodP 29 := ⟨p29, by rw [show 2 * 29 = 58 from rfl, pr58, pr29]; exact p53, by rw [pr29, show (29 - 1) / 2 = 14 from rfl, pr14]; exact p23⟩
private lemma gp79 : GoodP 79 := ⟨p79, by rw [show 2 * 79 = 158 from rfl, pr158, pr79]; exact p127, by rw [pr79, show (79 - 1) / 2 = 39 from rfl, pr39]; exact p67⟩
private lemma gp101 : GoodP 101 := ⟨p101, by rw [show 2 * 101 = 202 from rfl, pr202, pr101]; exact p137, by rw [pr101, show (101 - 1) / 2 = 50 from rfl, pr50]; exact p89⟩
private lemma gp103 : GoodP 103 := ⟨p103, by rw [show 2 * 103 = 206 from rfl, pr206, pr103]; exact p151, by rw [pr103, show (103 - 1) / 2 = 51 from rfl, pr51]; exact p97⟩
private lemma gp109 : GoodP 109 := ⟨p109, by rw [show 2 * 109 = 218 from rfl, pr218, pr109]; exact p163, by rw [pr109, show (109 - 1) / 2 = 54 from rfl, pr54]; exact p97⟩

private lemma t1 : Nat.totient 1 = 1 := Nat.totient_one
private lemma t2 : Nat.totient 2 = 1 := Nat.totient_prime p2
private lemma t3 : Nat.totient 3 = 2 := Nat.totient_prime p3
private lemma t4 : Nat.totient 4 = 2 := by rw [show 4 = 2 ^ 2 from rfl, Nat.totient_prime_pow p2 (by omega)]; rfl
private lemma t5 : Nat.totient 5 = 4 := Nat.totient_prime p5
private lemma t6 : Nat.totient 6 = 2 := by rw [show 6 = 2 * 3 from rfl, Nat.totient_mul (by decide), t2, t3]
private lemma t7 : Nat.totient 7 = 6 := Nat.totient_prime p7
private lemma t8 : Nat.totient 8 = 4 := by rw [show 8 = 2 ^ 3 from rfl, Nat.totient_prime_pow p2 (by omega)]; rfl
private lemma t9 : Nat.totient 9 = 6 := by rw [show 9 = 3 ^ 2 from rfl, Nat.totient_prime_pow p3 (by omega)]; rfl
private lemma t10 : Nat.totient 10 = 4 := by rw [show 10 = 2 * 5 from rfl, Nat.totient_mul (by decide), t2, t5]
private lemma t11 : Nat.totient 11 = 10 := Nat.totient_prime p11
private lemma t12 : Nat.totient 12 = 4 := by rw [show 12 = 4 * 3 from rfl, Nat.totient_mul (by decide), t4, t3]
private lemma t13 : Nat.totient 13 = 12 := Nat.totient_prime p13
private lemma t14 : Nat.totient 14 = 6 := by rw [show 14 = 2 * 7 from rfl, Nat.totient_mul (by decide), t2, t7]
private lemma t15 : Nat.totient 15 = 8 := by rw [show 15 = 3 * 5 from rfl, Nat.totient_mul (by decide), t3, t5]
private lemma t16 : Nat.totient 16 = 8 := by rw [show 16 = 2 ^ 4 from rfl, Nat.totient_prime_pow p2 (by omega)]; rfl
private lemma t17 : Nat.totient 17 = 16 := Nat.totient_prime p17
private lemma t18 : Nat.totient 18 = 6 := by rw [show 18 = 2 * 9 from rfl, Nat.totient_mul (by decide), t2, t9]
private lemma t19 : Nat.totient 19 = 18 := Nat.totient_prime p19
private lemma t20 : Nat.totient 20 = 8 := by rw [show 20 = 4 * 5 from rfl, Nat.totient_mul (by decide), t4, t5]
private lemma t21 : Nat.totient 21 = 12 := by rw [show 21 = 3 * 7 from rfl, Nat.totient_mul (by decide), t3, t7]
private lemma t22 : Nat.totient 22 = 10 := by rw [show 22 = 2 * 11 from rfl, Nat.totient_mul (by decide), t2, t11]
private lemma t23 : Nat.totient 23 = 22 := Nat.totient_prime p23
private lemma t24 : Nat.totient 24 = 8 := by rw [show 24 = 8 * 3 from rfl, Nat.totient_mul (by decide), t8, t3]
private lemma t25 : Nat.totient 25 = 20 := by rw [show 25 = 5 ^ 2 from rfl, Nat.totient_prime_pow p5 (by omega)]; rfl
private lemma t26 : Nat.totient 26 = 12 := by rw [show 26 = 2 * 13 from rfl, Nat.totient_mul (by decide), t2, t13]
private lemma t27 : Nat.totient 27 = 18 := by rw [show 27 = 3 ^ 3 from rfl, Nat.totient_prime_pow p3 (by omega)]; rfl
private lemma t28 : Nat.totient 28 = 12 := by rw [show 28 = 4 * 7 from rfl, Nat.totient_mul (by decide), t4, t7]
private lemma t29 : Nat.totient 29 = 28 := Nat.totient_prime p29
private lemma t30 : Nat.totient 30 = 8 := by rw [show 30 = 2 * 15 from rfl, Nat.totient_mul (by decide), t2, t15]
private lemma t31 : Nat.totient 31 = 30 := Nat.totient_prime p31
private lemma t32 : Nat.totient 32 = 16 := by rw [show 32 = 2 ^ 5 from rfl, Nat.totient_prime_pow p2 (by omega)]; rfl
private lemma t33 : Nat.totient 33 = 20 := by rw [show 33 = 3 * 11 from rfl, Nat.totient_mul (by decide), t3, t11]
private lemma t34 : Nat.totient 34 = 16 := by rw [show 34 = 2 * 17 from rfl, Nat.totient_mul (by decide), t2, t17]
private lemma t35 : Nat.totient 35 = 24 := by rw [show 35 = 5 * 7 from rfl, Nat.totient_mul (by decide), t5, t7]
private lemma t36 : Nat.totient 36 = 12 := by rw [show 36 = 4 * 9 from rfl, Nat.totient_mul (by decide), t4, t9]
private lemma t37 : Nat.totient 37 = 36 := Nat.totient_prime p37
private lemma t38 : Nat.totient 38 = 18 := by rw [show 38 = 2 * 19 from rfl, Nat.totient_mul (by decide), t2, t19]
private lemma t39 : Nat.totient 39 = 24 := by rw [show 39 = 3 * 13 from rfl, Nat.totient_mul (by decide), t3, t13]
private lemma t40 : Nat.totient 40 = 16 := by rw [show 40 = 8 * 5 from rfl, Nat.totient_mul (by decide), t8, t5]
private lemma t41 : Nat.totient 41 = 40 := Nat.totient_prime p41
private lemma t42 : Nat.totient 42 = 12 := by rw [show 42 = 2 * 21 from rfl, Nat.totient_mul (by decide), t2, t21]
private lemma t43 : Nat.totient 43 = 42 := Nat.totient_prime p43
private lemma t44 : Nat.totient 44 = 20 := by rw [show 44 = 4 * 11 from rfl, Nat.totient_mul (by decide), t4, t11]
private lemma t45 : Nat.totient 45 = 24 := by rw [show 45 = 9 * 5 from rfl, Nat.totient_mul (by decide), t9, t5]
private lemma t46 : Nat.totient 46 = 22 := by rw [show 46 = 2 * 23 from rfl, Nat.totient_mul (by decide), t2, t23]
private lemma t47 : Nat.totient 47 = 46 := Nat.totient_prime p47
private lemma t48 : Nat.totient 48 = 16 := by rw [show 48 = 16 * 3 from rfl, Nat.totient_mul (by decide), t16, t3]
private lemma t49 : Nat.totient 49 = 42 := by rw [show 49 = 7 ^ 2 from rfl, Nat.totient_prime_pow p7 (by omega)]; rfl
private lemma t50 : Nat.totient 50 = 20 := by rw [show 50 = 2 * 25 from rfl, Nat.totient_mul (by decide), t2, t25]
private lemma t51 : Nat.totient 51 = 32 := by rw [show 51 = 3 * 17 from rfl, Nat.totient_mul (by decide), t3, t17]
private lemma t52 : Nat.totient 52 = 24 := by rw [show 52 = 4 * 13 from rfl, Nat.totient_mul (by decide), t4, t13]
private lemma t53 : Nat.totient 53 = 52 := Nat.totient_prime p53
private lemma t54 : Nat.totient 54 = 18 := by rw [show 54 = 2 * 27 from rfl, Nat.totient_mul (by decide), t2, t27]
private lemma t55 : Nat.totient 55 = 40 := by rw [show 55 = 5 * 11 from rfl, Nat.totient_mul (by decide), t5, t11]
private lemma t56 : Nat.totient 56 = 24 := by rw [show 56 = 8 * 7 from rfl, Nat.totient_mul (by decide), t8, t7]
private lemma t57 : Nat.totient 57 = 36 := by rw [show 57 = 3 * 19 from rfl, Nat.totient_mul (by decide), t3, t19]
private lemma t58 : Nat.totient 58 = 28 := by rw [show 58 = 2 * 29 from rfl, Nat.totient_mul (by decide), t2, t29]
private lemma t59 : Nat.totient 59 = 58 := Nat.totient_prime p59
private lemma t60 : Nat.totient 60 = 16 := by rw [show 60 = 4 * 15 from rfl, Nat.totient_mul (by decide), t4, t15]
private lemma t61 : Nat.totient 61 = 60 := Nat.totient_prime p61
private lemma t62 : Nat.totient 62 = 30 := by rw [show 62 = 2 * 31 from rfl, Nat.totient_mul (by decide), t2, t31]
private lemma t63 : Nat.totient 63 = 36 := by rw [show 63 = 9 * 7 from rfl, Nat.totient_mul (by decide), t9, t7]
private lemma t64 : Nat.totient 64 = 32 := by rw [show 64 = 2 ^ 6 from rfl, Nat.totient_prime_pow p2 (by omega)]; rfl
private lemma t65 : Nat.totient 65 = 48 := by rw [show 65 = 5 * 13 from rfl, Nat.totient_mul (by decide), t5, t13]
private lemma t66 : Nat.totient 66 = 20 := by rw [show 66 = 2 * 33 from rfl, Nat.totient_mul (by decide), t2, t33]
private lemma t67 : Nat.totient 67 = 66 := Nat.totient_prime p67
private lemma t68 : Nat.totient 68 = 32 := by rw [show 68 = 4 * 17 from rfl, Nat.totient_mul (by decide), t4, t17]
private lemma t69 : Nat.totient 69 = 44 := by rw [show 69 = 3 * 23 from rfl, Nat.totient_mul (by decide), t3, t23]
private lemma t70 : Nat.totient 70 = 24 := by rw [show 70 = 2 * 35 from rfl, Nat.totient_mul (by decide), t2, t35]
private lemma t71 : Nat.totient 71 = 70 := Nat.totient_prime p71
private lemma t72 : Nat.totient 72 = 24 := by rw [show 72 = 8 * 9 from rfl, Nat.totient_mul (by decide), t8, t9]
private lemma t73 : Nat.totient 73 = 72 := Nat.totient_prime p73
private lemma t74 : Nat.totient 74 = 36 := by rw [show 74 = 2 * 37 from rfl, Nat.totient_mul (by decide), t2, t37]
private lemma t75 : Nat.totient 75 = 40 := by rw [show 75 = 3 * 25 from rfl, Nat.totient_mul (by decide), t3, t25]
private lemma t76 : Nat.totient 76 = 36 := by rw [show 76 = 4 * 19 from rfl, Nat.totient_mul (by decide), t4, t19]
private lemma t77 : Nat.totient 77 = 60 := by rw [show 77 = 7 * 11 from rfl, Nat.totient_mul (by decide), t7, t11]
private lemma t78 : Nat.totient 78 = 24 := by rw [show 78 = 2 * 39 from rfl, Nat.totient_mul (by decide), t2, t39]
private lemma t79 : Nat.totient 79 = 78 := Nat.totient_prime p79
private lemma t80 : Nat.totient 80 = 32 := by rw [show 80 = 16 * 5 from rfl, Nat.totient_mul (by decide), t16, t5]
private lemma t81 : Nat.totient 81 = 54 := by rw [show 81 = 3 ^ 4 from rfl, Nat.totient_prime_pow p3 (by omega)]; rfl
private lemma t82 : Nat.totient 82 = 40 := by rw [show 82 = 2 * 41 from rfl, Nat.totient_mul (by decide), t2, t41]
private lemma t83 : Nat.totient 83 = 82 := Nat.totient_prime p83
private lemma t84 : Nat.totient 84 = 24 := by rw [show 84 = 4 * 21 from rfl, Nat.totient_mul (by decide), t4, t21]
private lemma t85 : Nat.totient 85 = 64 := by rw [show 85 = 5 * 17 from rfl, Nat.totient_mul (by decide), t5, t17]
private lemma t86 : Nat.totient 86 = 42 := by rw [show 86 = 2 * 43 from rfl, Nat.totient_mul (by decide), t2, t43]
private lemma t87 : Nat.totient 87 = 56 := by rw [show 87 = 3 * 29 from rfl, Nat.totient_mul (by decide), t3, t29]
private lemma t88 : Nat.totient 88 = 40 := by rw [show 88 = 8 * 11 from rfl, Nat.totient_mul (by decide), t8, t11]
private lemma t89 : Nat.totient 89 = 88 := Nat.totient_prime p89
private lemma t90 : Nat.totient 90 = 24 := by rw [show 90 = 2 * 45 from rfl, Nat.totient_mul (by decide), t2, t45]
private lemma t91 : Nat.totient 91 = 72 := by rw [show 91 = 7 * 13 from rfl, Nat.totient_mul (by decide), t7, t13]
private lemma t92 : Nat.totient 92 = 44 := by rw [show 92 = 4 * 23 from rfl, Nat.totient_mul (by decide), t4, t23]
private lemma t93 : Nat.totient 93 = 60 := by rw [show 93 = 3 * 31 from rfl, Nat.totient_mul (by decide), t3, t31]
private lemma t94 : Nat.totient 94 = 46 := by rw [show 94 = 2 * 47 from rfl, Nat.totient_mul (by decide), t2, t47]
private lemma t95 : Nat.totient 95 = 72 := by rw [show 95 = 5 * 19 from rfl, Nat.totient_mul (by decide), t5, t19]
private lemma t96 : Nat.totient 96 = 32 := by rw [show 96 = 32 * 3 from rfl, Nat.totient_mul (by decide), t32, t3]
private lemma t97 : Nat.totient 97 = 96 := Nat.totient_prime p97
private lemma t98 : Nat.totient 98 = 42 := by rw [show 98 = 2 * 49 from rfl, Nat.totient_mul (by decide), t2, t49]
private lemma t99 : Nat.totient 99 = 60 := by rw [show 99 = 9 * 11 from rfl, Nat.totient_mul (by decide), t9, t11]
private lemma t100 : Nat.totient 100 = 40 := by rw [show 100 = 4 * 25 from rfl, Nat.totient_mul (by decide), t4, t25]
private lemma t102 : Nat.totient 102 = 32 := by rw [show 102 = 2 * 51 from rfl, Nat.totient_mul (by decide), t2, t51]
private lemma t103 : Nat.totient 103 = 102 := Nat.totient_prime p103
private lemma t104 : Nat.totient 104 = 48 := by rw [show 104 = 8 * 13 from rfl, Nat.totient_mul (by decide), t8, t13]
private lemma t105 : Nat.totient 105 = 48 := by rw [show 105 = 3 * 35 from rfl, Nat.totient_mul (by decide), t3, t35]
private lemma t106 : Nat.totient 106 = 52 := by rw [show 106 = 2 * 53 from rfl, Nat.totient_mul (by decide), t2, t53]
private lemma t108 : Nat.totient 108 = 36 := by rw [show 108 = 4 * 27 from rfl, Nat.totient_mul (by decide), t4, t27]
private lemma t109 : Nat.totient 109 = 108 := Nat.totient_prime p109
private lemma t110 : Nat.totient 110 = 40 := by rw [show 110 = 2 * 55 from rfl, Nat.totient_mul (by decide), t2, t55]
private lemma t111 : Nat.totient 111 = 72 := by rw [show 111 = 3 * 37 from rfl, Nat.totient_mul (by decide), t3, t37]
private lemma t112 : Nat.totient 112 = 48 := by rw [show 112 = 16 * 7 from rfl, Nat.totient_mul (by decide), t16, t7]
private lemma t114 : Nat.totient 114 = 36 := by rw [show 114 = 2 * 57 from rfl, Nat.totient_mul (by decide), t2, t57]
private lemma t115 : Nat.totient 115 = 88 := by rw [show 115 = 5 * 23 from rfl, Nat.totient_mul (by decide), t5, t23]
private lemma t116 : Nat.totient 116 = 56 := by rw [show 116 = 4 * 29 from rfl, Nat.totient_mul (by decide), t4, t29]
private lemma t117 : Nat.totient 117 = 72 := by rw [show 117 = 9 * 13 from rfl, Nat.totient_mul (by decide), t9, t13]
private lemma t118 : Nat.totient 118 = 58 := by rw [show 118 = 2 * 59 from rfl, Nat.totient_mul (by decide), t2, t59]
private lemma t119 : Nat.totient 119 = 96 := by rw [show 119 = 7 * 17 from rfl, Nat.totient_mul (by decide), t7, t17]
private lemma t120 : Nat.totient 120 = 32 := by rw [show 120 = 8 * 15 from rfl, Nat.totient_mul (by decide), t8, t15]
private lemma t122 : Nat.totient 122 = 60 := by rw [show 122 = 2 * 61 from rfl, Nat.totient_mul (by decide), t2, t61]
private lemma t123 : Nat.totient 123 = 80 := by rw [show 123 = 3 * 41 from rfl, Nat.totient_mul (by decide), t3, t41]
private lemma t124 : Nat.totient 124 = 60 := by rw [show 124 = 4 * 31 from rfl, Nat.totient_mul (by decide), t4, t31]
private lemma t125 : Nat.totient 125 = 100 := by rw [show 125 = 5 ^ 3 from rfl, Nat.totient_prime_pow p5 (by omega)]; rfl
private lemma t126 : Nat.totient 126 = 36 := by rw [show 126 = 2 * 63 from rfl, Nat.totient_mul (by decide), t2, t63]
private lemma t127 : Nat.totient 127 = 126 := Nat.totient_prime p127
private lemma t128 : Nat.totient 128 = 64 := by rw [show 128 = 2 ^ 7 from rfl, Nat.totient_prime_pow p2 (by omega)]; rfl
private lemma t129 : Nat.totient 129 = 84 := by rw [show 129 = 3 * 43 from rfl, Nat.totient_mul (by decide), t3, t43]
private lemma t130 : Nat.totient 130 = 48 := by rw [show 130 = 2 * 65 from rfl, Nat.totient_mul (by decide), t2, t65]
private lemma t132 : Nat.totient 132 = 40 := by rw [show 132 = 4 * 33 from rfl, Nat.totient_mul (by decide), t4, t33]
private lemma t133 : Nat.totient 133 = 108 := by rw [show 133 = 7 * 19 from rfl, Nat.totient_mul (by decide), t7, t19]
private lemma t134 : Nat.totient 134 = 66 := by rw [show 134 = 2 * 67 from rfl, Nat.totient_mul (by decide), t2, t67]
private lemma t135 : Nat.totient 135 = 72 := by rw [show 135 = 27 * 5 from rfl, Nat.totient_mul (by decide), t27, t5]
private lemma t136 : Nat.totient 136 = 64 := by rw [show 136 = 8 * 17 from rfl, Nat.totient_mul (by decide), t8, t17]
private lemma t138 : Nat.totient 138 = 44 := by rw [show 138 = 2 * 69 from rfl, Nat.totient_mul (by decide), t2, t69]
private lemma t139 : Nat.totient 139 = 138 := Nat.totient_prime p139
private lemma t140 : Nat.totient 140 = 48 := by rw [show 140 = 4 * 35 from rfl, Nat.totient_mul (by decide), t4, t35]
private lemma t142 : Nat.totient 142 = 70 := by rw [show 142 = 2 * 71 from rfl, Nat.totient_mul (by decide), t2, t71]
private lemma t143 : Nat.totient 143 = 120 := by rw [show 143 = 11 * 13 from rfl, Nat.totient_mul (by decide), t11, t13]
private lemma t144 : Nat.totient 144 = 48 := by rw [show 144 = 16 * 9 from rfl, Nat.totient_mul (by decide), t16, t9]
private lemma t146 : Nat.totient 146 = 72 := by rw [show 146 = 2 * 73 from rfl, Nat.totient_mul (by decide), t2, t73]
private lemma t147 : Nat.totient 147 = 84 := by rw [show 147 = 3 * 49 from rfl, Nat.totient_mul (by decide), t3, t49]
private lemma t148 : Nat.totient 148 = 72 := by rw [show 148 = 4 * 37 from rfl, Nat.totient_mul (by decide), t4, t37]
private lemma t150 : Nat.totient 150 = 40 := by rw [show 150 = 2 * 75 from rfl, Nat.totient_mul (by decide), t2, t75]
private lemma t151 : Nat.totient 151 = 150 := Nat.totient_prime p151
private lemma t152 : Nat.totient 152 = 72 := by rw [show 152 = 8 * 19 from rfl, Nat.totient_mul (by decide), t8, t19]
private lemma t153 : Nat.totient 153 = 96 := by rw [show 153 = 9 * 17 from rfl, Nat.totient_mul (by decide), t9, t17]
private lemma t154 : Nat.totient 154 = 60 := by rw [show 154 = 2 * 77 from rfl, Nat.totient_mul (by decide), t2, t77]
private lemma t155 : Nat.totient 155 = 120 := by rw [show 155 = 5 * 31 from rfl, Nat.totient_mul (by decide), t5, t31]
private lemma t156 : Nat.totient 156 = 48 := by rw [show 156 = 4 * 39 from rfl, Nat.totient_mul (by decide), t4, t39]
private lemma t157 : Nat.totient 157 = 156 := Nat.totient_prime p157
private lemma t159 : Nat.totient 159 = 104 := by rw [show 159 = 3 * 53 from rfl, Nat.totient_mul (by decide), t3, t53]
private lemma t160 : Nat.totient 160 = 64 := by rw [show 160 = 32 * 5 from rfl, Nat.totient_mul (by decide), t32, t5]
private lemma t161 : Nat.totient 161 = 132 := by rw [show 161 = 7 * 23 from rfl, Nat.totient_mul (by decide), t7, t23]
private lemma t162 : Nat.totient 162 = 54 := by rw [show 162 = 2 * 81 from rfl, Nat.totient_mul (by decide), t2, t81]
private lemma t163 : Nat.totient 163 = 162 := Nat.totient_prime p163
private lemma t164 : Nat.totient 164 = 80 := by rw [show 164 = 4 * 41 from rfl, Nat.totient_mul (by decide), t4, t41]
private lemma t165 : Nat.totient 165 = 80 := by rw [show 165 = 3 * 55 from rfl, Nat.totient_mul (by decide), t3, t55]
private lemma t168 : Nat.totient 168 = 48 := by rw [show 168 = 8 * 21 from rfl, Nat.totient_mul (by decide), t8, t21]
private lemma t169 : Nat.totient 169 = 156 := by rw [show 169 = 13 ^ 2 from rfl, Nat.totient_prime_pow p13 (by omega)]; rfl
private lemma t170 : Nat.totient 170 = 64 := by rw [show 170 = 2 * 85 from rfl, Nat.totient_mul (by decide), t2, t85]
private lemma t171 : Nat.totient 171 = 108 := by rw [show 171 = 9 * 19 from rfl, Nat.totient_mul (by decide), t9, t19]
private lemma t174 : Nat.totient 174 = 56 := by rw [show 174 = 2 * 87 from rfl, Nat.totient_mul (by decide), t2, t87]
private lemma t175 : Nat.totient 175 = 120 := by rw [show 175 = 25 * 7 from rfl, Nat.totient_mul (by decide), t25, t7]
private lemma t180 : Nat.totient 180 = 48 := by rw [show 180 = 4 * 45 from rfl, Nat.totient_mul (by decide), t4, t45]
private lemma t181 : Nat.totient 181 = 180 := Nat.totient_prime p181
private lemma t182 : Nat.totient 182 = 72 := by rw [show 182 = 2 * 91 from rfl, Nat.totient_mul (by decide), t2, t91]
private lemma t183 : Nat.totient 183 = 120 := by rw [show 183 = 3 * 61 from rfl, Nat.totient_mul (by decide), t3, t61]
private lemma t185 : Nat.totient 185 = 144 := by rw [show 185 = 5 * 37 from rfl, Nat.totient_mul (by decide), t5, t37]
private lemma t186 : Nat.totient 186 = 60 := by rw [show 186 = 2 * 93 from rfl, Nat.totient_mul (by decide), t2, t93]
private lemma t189 : Nat.totient 189 = 108 := by rw [show 189 = 27 * 7 from rfl, Nat.totient_mul (by decide), t27, t7]
private lemma t190 : Nat.totient 190 = 72 := by rw [show 190 = 2 * 95 from rfl, Nat.totient_mul (by decide), t2, t95]
private lemma t194 : Nat.totient 194 = 96 := by rw [show 194 = 2 * 97 from rfl, Nat.totient_mul (by decide), t2, t97]
private lemma t195 : Nat.totient 195 = 96 := by rw [show 195 = 3 * 65 from rfl, Nat.totient_mul (by decide), t3, t65]
private lemma t198 : Nat.totient 198 = 60 := by rw [show 198 = 2 * 99 from rfl, Nat.totient_mul (by decide), t2, t99]
private lemma t199 : Nat.totient 199 = 198 := Nat.totient_prime p199
private lemma t201 : Nat.totient 201 = 132 := by rw [show 201 = 3 * 67 from rfl, Nat.totient_mul (by decide), t3, t67]
private lemma t203 : Nat.totient 203 = 168 := by rw [show 203 = 7 * 29 from rfl, Nat.totient_mul (by decide), t7, t29]
private lemma t204 : Nat.totient 204 = 64 := by rw [show 204 = 4 * 51 from rfl, Nat.totient_mul (by decide), t4, t51]
private lemma t207 : Nat.totient 207 = 132 := by rw [show 207 = 9 * 23 from rfl, Nat.totient_mul (by decide), t9, t23]
private lemma t208 : Nat.totient 208 = 96 := by rw [show 208 = 16 * 13 from rfl, Nat.totient_mul (by decide), t16, t13]
private lemma t209 : Nat.totient 209 = 180 := by rw [show 209 = 11 * 19 from rfl, Nat.totient_mul (by decide), t11, t19]
private lemma t210 : Nat.totient 210 = 48 := by rw [show 210 = 2 * 105 from rfl, Nat.totient_mul (by decide), t2, t105]
private lemma t211 : Nat.totient 211 = 210 := Nat.totient_prime p211
private lemma t215 : Nat.totient 215 = 168 := by rw [show 215 = 5 * 43 from rfl, Nat.totient_mul (by decide), t5, t43]
private lemma t216 : Nat.totient 216 = 72 := by rw [show 216 = 8 * 27 from rfl, Nat.totient_mul (by decide), t8, t27]
private lemma t217 : Nat.totient 217 = 180 := by rw [show 217 = 7 * 31 from rfl, Nat.totient_mul (by decide), t7, t31]
private lemma t218 : Nat.totient 218 = 108 := by rw [show 218 = 2 * 109 from rfl, Nat.totient_mul (by decide), t2, t109]
private lemma t219 : Nat.totient 219 = 144 := by rw [show 219 = 3 * 73 from rfl, Nat.totient_mul (by decide), t3, t73]
private lemma t221 : Nat.totient 221 = 192 := by rw [show 221 = 13 * 17 from rfl, Nat.totient_mul (by decide), t13, t17]
private lemma t222 : Nat.totient 222 = 72 := by rw [show 222 = 2 * 111 from rfl, Nat.totient_mul (by decide), t2, t111]
private lemma t223 : Nat.totient 223 = 222 := Nat.totient_prime p223
private lemma t224 : Nat.totient 224 = 96 := by rw [show 224 = 32 * 7 from rfl, Nat.totient_mul (by decide), t32, t7]
private lemma t225 : Nat.totient 225 = 120 := by rw [show 225 = 9 * 25 from rfl, Nat.totient_mul (by decide), t9, t25]
private lemma t228 : Nat.totient 228 = 72 := by rw [show 228 = 4 * 57 from rfl, Nat.totient_mul (by decide), t4, t57]
private lemma t229 : Nat.totient 229 = 228 := Nat.totient_prime p229
private lemma t231 : Nat.totient 231 = 120 := by rw [show 231 = 3 * 77 from rfl, Nat.totient_mul (by decide), t3, t77]
private lemma t234 : Nat.totient 234 = 72 := by rw [show 234 = 2 * 117 from rfl, Nat.totient_mul (by decide), t2, t117]
private lemma t237 : Nat.totient 237 = 156 := by rw [show 237 = 3 * 79 from rfl, Nat.totient_mul (by decide), t3, t79]
private lemma t238 : Nat.totient 238 = 96 := by rw [show 238 = 2 * 119 from rfl, Nat.totient_mul (by decide), t2, t119]
private lemma t241 : Nat.totient 241 = 240 := Nat.totient_prime p241
private lemma t243 : Nat.totient 243 = 162 := by rw [show 243 = 3 ^ 5 from rfl, Nat.totient_prime_pow p3 (by omega)]; rfl
private lemma t244 : Nat.totient 244 = 120 := by rw [show 244 = 4 * 61 from rfl, Nat.totient_mul (by decide), t4, t61]
private lemma t245 : Nat.totient 245 = 168 := by rw [show 245 = 5 * 49 from rfl, Nat.totient_mul (by decide), t5, t49]
private lemma t247 : Nat.totient 247 = 216 := by rw [show 247 = 13 * 19 from rfl, Nat.totient_mul (by decide), t13, t19]
private lemma t248 : Nat.totient 248 = 120 := by rw [show 248 = 8 * 31 from rfl, Nat.totient_mul (by decide), t8, t31]
private lemma t252 : Nat.totient 252 = 72 := by rw [show 252 = 4 * 63 from rfl, Nat.totient_mul (by decide), t4, t63]
private lemma t259 : Nat.totient 259 = 216 := by rw [show 259 = 7 * 37 from rfl, Nat.totient_mul (by decide), t7, t37]
private lemma t260 : Nat.totient 260 = 96 := by rw [show 260 = 4 * 65 from rfl, Nat.totient_mul (by decide), t4, t65]
private lemma t261 : Nat.totient 261 = 168 := by rw [show 261 = 9 * 29 from rfl, Nat.totient_mul (by decide), t9, t29]
private lemma t266 : Nat.totient 266 = 108 := by rw [show 266 = 2 * 133 from rfl, Nat.totient_mul (by decide), t2, t133]
private lemma t268 : Nat.totient 268 = 132 := by rw [show 268 = 4 * 67 from rfl, Nat.totient_mul (by decide), t4, t67]
private lemma t270 : Nat.totient 270 = 72 := by rw [show 270 = 2 * 135 from rfl, Nat.totient_mul (by decide), t2, t135]
private lemma t271 : Nat.totient 271 = 270 := Nat.totient_prime p271
private lemma t273 : Nat.totient 273 = 144 := by rw [show 273 = 3 * 91 from rfl, Nat.totient_mul (by decide), t3, t91]
private lemma t277 : Nat.totient 277 = 276 := Nat.totient_prime p277
private lemma t279 : Nat.totient 279 = 180 := by rw [show 279 = 9 * 31 from rfl, Nat.totient_mul (by decide), t9, t31]
private lemma t283 : Nat.totient 283 = 282 := Nat.totient_prime p283
private lemma t285 : Nat.totient 285 = 144 := by rw [show 285 = 3 * 95 from rfl, Nat.totient_mul (by decide), t3, t95]
private lemma t286 : Nat.totient 286 = 120 := by rw [show 286 = 2 * 143 from rfl, Nat.totient_mul (by decide), t2, t143]
private lemma t287 : Nat.totient 287 = 240 := by rw [show 287 = 7 * 41 from rfl, Nat.totient_mul (by decide), t7, t41]
private lemma t292 : Nat.totient 292 = 144 := by rw [show 292 = 4 * 73 from rfl, Nat.totient_mul (by decide), t4, t73]
private lemma t294 : Nat.totient 294 = 84 := by rw [show 294 = 2 * 147 from rfl, Nat.totient_mul (by decide), t2, t147]
private lemma t296 : Nat.totient 296 = 144 := by rw [show 296 = 8 * 37 from rfl, Nat.totient_mul (by decide), t8, t37]
private lemma t297 : Nat.totient 297 = 180 := by rw [show 297 = 27 * 11 from rfl, Nat.totient_mul (by decide), t27, t11]
private lemma t299 : Nat.totient 299 = 264 := by rw [show 299 = 13 * 23 from rfl, Nat.totient_mul (by decide), t13, t23]
private lemma t301 : Nat.totient 301 = 252 := by rw [show 301 = 7 * 43 from rfl, Nat.totient_mul (by decide), t7, t43]
private lemma t304 : Nat.totient 304 = 144 := by rw [show 304 = 16 * 19 from rfl, Nat.totient_mul (by decide), t16, t19]
private lemma t305 : Nat.totient 305 = 240 := by rw [show 305 = 5 * 61 from rfl, Nat.totient_mul (by decide), t5, t61]
private lemma t308 : Nat.totient 308 = 120 := by rw [show 308 = 4 * 77 from rfl, Nat.totient_mul (by decide), t4, t77]
private lemma t309 : Nat.totient 309 = 204 := by rw [show 309 = 3 * 103 from rfl, Nat.totient_mul (by decide), t3, t103]
private lemma t310 : Nat.totient 310 = 120 := by rw [show 310 = 2 * 155 from rfl, Nat.totient_mul (by decide), t2, t155]
private lemma t312 : Nat.totient 312 = 96 := by rw [show 312 = 8 * 39 from rfl, Nat.totient_mul (by decide), t8, t39]
private lemma t314 : Nat.totient 314 = 156 := by rw [show 314 = 2 * 157 from rfl, Nat.totient_mul (by decide), t2, t157]
private lemma t315 : Nat.totient 315 = 144 := by rw [show 315 = 9 * 35 from rfl, Nat.totient_mul (by decide), t9, t35]
private lemma t316 : Nat.totient 316 = 156 := by rw [show 316 = 4 * 79 from rfl, Nat.totient_mul (by decide), t4, t79]
private lemma t322 : Nat.totient 322 = 132 := by rw [show 322 = 2 * 161 from rfl, Nat.totient_mul (by decide), t2, t161]
private lemma t323 : Nat.totient 323 = 288 := by rw [show 323 = 17 * 19 from rfl, Nat.totient_mul (by decide), t17, t19]
private lemma t324 : Nat.totient 324 = 108 := by rw [show 324 = 4 * 81 from rfl, Nat.totient_mul (by decide), t4, t81]
private lemma t325 : Nat.totient 325 = 240 := by rw [show 325 = 25 * 13 from rfl, Nat.totient_mul (by decide), t25, t13]
private lemma t326 : Nat.totient 326 = 162 := by rw [show 326 = 2 * 163 from rfl, Nat.totient_mul (by decide), t2, t163]
private lemma t327 : Nat.totient 327 = 216 := by rw [show 327 = 3 * 109 from rfl, Nat.totient_mul (by decide), t3, t109]
private lemma t329 : Nat.totient 329 = 276 := by rw [show 329 = 7 * 47 from rfl, Nat.totient_mul (by decide), t7, t47]
private lemma t333 : Nat.totient 333 = 216 := by rw [show 333 = 9 * 37 from rfl, Nat.totient_mul (by decide), t9, t37]
private lemma t336 : Nat.totient 336 = 96 := by rw [show 336 = 16 * 21 from rfl, Nat.totient_mul (by decide), t16, t21]
private lemma t337 : Nat.totient 337 = 336 := Nat.totient_prime p337
private lemma t338 : Nat.totient 338 = 156 := by rw [show 338 = 2 * 169 from rfl, Nat.totient_mul (by decide), t2, t169]
private lemma t341 : Nat.totient 341 = 300 := by rw [show 341 = 11 * 31 from rfl, Nat.totient_mul (by decide), t11, t31]
private lemma t342 : Nat.totient 342 = 108 := by rw [show 342 = 2 * 171 from rfl, Nat.totient_mul (by decide), t2, t171]
private lemma t349 : Nat.totient 349 = 348 := Nat.totient_prime p349
private lemma t350 : Nat.totient 350 = 120 := by rw [show 350 = 2 * 175 from rfl, Nat.totient_mul (by decide), t2, t175]
private lemma t351 : Nat.totient 351 = 216 := by rw [show 351 = 27 * 13 from rfl, Nat.totient_mul (by decide), t27, t13]
private lemma t357 : Nat.totient 357 = 192 := by rw [show 357 = 3 * 119 from rfl, Nat.totient_mul (by decide), t3, t119]
private lemma t360 : Nat.totient 360 = 96 := by rw [show 360 = 8 * 45 from rfl, Nat.totient_mul (by decide), t8, t45]
private lemma t362 : Nat.totient 362 = 180 := by rw [show 362 = 2 * 181 from rfl, Nat.totient_mul (by decide), t2, t181]
private lemma t364 : Nat.totient 364 = 144 := by rw [show 364 = 4 * 91 from rfl, Nat.totient_mul (by decide), t4, t91]
private lemma t365 : Nat.totient 365 = 288 := by rw [show 365 = 5 * 73 from rfl, Nat.totient_mul (by decide), t5, t73]
private lemma t366 : Nat.totient 366 = 120 := by rw [show 366 = 2 * 183 from rfl, Nat.totient_mul (by decide), t2, t183]
private lemma t370 : Nat.totient 370 = 144 := by rw [show 370 = 2 * 185 from rfl, Nat.totient_mul (by decide), t2, t185]
private lemma t371 : Nat.totient 371 = 312 := by rw [show 371 = 7 * 53 from rfl, Nat.totient_mul (by decide), t7, t53]
private lemma t372 : Nat.totient 372 = 120 := by rw [show 372 = 4 * 93 from rfl, Nat.totient_mul (by decide), t4, t93]
private lemma t373 : Nat.totient 373 = 372 := Nat.totient_prime p373
private lemma t377 : Nat.totient 377 = 336 := by rw [show 377 = 13 * 29 from rfl, Nat.totient_mul (by decide), t13, t29]
private lemma t378 : Nat.totient 378 = 108 := by rw [show 378 = 2 * 189 from rfl, Nat.totient_mul (by decide), t2, t189]
private lemma t380 : Nat.totient 380 = 144 := by rw [show 380 = 4 * 95 from rfl, Nat.totient_mul (by decide), t4, t95]
private lemma t381 : Nat.totient 381 = 252 := by rw [show 381 = 3 * 127 from rfl, Nat.totient_mul (by decide), t3, t127]
private lemma t387 : Nat.totient 387 = 252 := by rw [show 387 = 9 * 43 from rfl, Nat.totient_mul (by decide), t9, t43]
private lemma t388 : Nat.totient 388 = 192 := by rw [show 388 = 4 * 97 from rfl, Nat.totient_mul (by decide), t4, t97]
private lemma t390 : Nat.totient 390 = 96 := by rw [show 390 = 2 * 195 from rfl, Nat.totient_mul (by decide), t2, t195]
private lemma t392 : Nat.totient 392 = 168 := by rw [show 392 = 8 * 49 from rfl, Nat.totient_mul (by decide), t8, t49]
private lemma t396 : Nat.totient 396 = 120 := by rw [show 396 = 4 * 99 from rfl, Nat.totient_mul (by decide), t4, t99]
private lemma t397 : Nat.totient 397 = 396 := Nat.totient_prime p397
private lemma t399 : Nat.totient 399 = 216 := by rw [show 399 = 3 * 133 from rfl, Nat.totient_mul (by decide), t3, t133]
private lemma t402 : Nat.totient 402 = 132 := by rw [show 402 = 2 * 201 from rfl, Nat.totient_mul (by decide), t2, t201]
private lemma t403 : Nat.totient 403 = 360 := by rw [show 403 = 13 * 31 from rfl, Nat.totient_mul (by decide), t13, t31]
private lemma t405 : Nat.totient 405 = 216 := by rw [show 405 = 81 * 5 from rfl, Nat.totient_mul (by decide), t81, t5]
private lemma t407 : Nat.totient 407 = 360 := by rw [show 407 = 11 * 37 from rfl, Nat.totient_mul (by decide), t11, t37]
private lemma t409 : Nat.totient 409 = 408 := Nat.totient_prime p409
private lemma t413 : Nat.totient 413 = 348 := by rw [show 413 = 7 * 59 from rfl, Nat.totient_mul (by decide), t7, t59]
private lemma t414 : Nat.totient 414 = 132 := by rw [show 414 = 2 * 207 from rfl, Nat.totient_mul (by decide), t2, t207]
private lemma t416 : Nat.totient 416 = 192 := by rw [show 416 = 32 * 13 from rfl, Nat.totient_mul (by decide), t32, t13]
private lemma t417 : Nat.totient 417 = 276 := by rw [show 417 = 3 * 139 from rfl, Nat.totient_mul (by decide), t3, t139]
private lemma t418 : Nat.totient 418 = 180 := by rw [show 418 = 2 * 209 from rfl, Nat.totient_mul (by decide), t2, t209]
private lemma t420 : Nat.totient 420 = 96 := by rw [show 420 = 4 * 105 from rfl, Nat.totient_mul (by decide), t4, t105]
private lemma t421 : Nat.totient 421 = 420 := Nat.totient_prime p421
private lemma t423 : Nat.totient 423 = 276 := by rw [show 423 = 9 * 47 from rfl, Nat.totient_mul (by decide), t9, t47]
private lemma t427 : Nat.totient 427 = 360 := by rw [show 427 = 7 * 61 from rfl, Nat.totient_mul (by decide), t7, t61]
private lemma t429 : Nat.totient 429 = 240 := by rw [show 429 = 3 * 143 from rfl, Nat.totient_mul (by decide), t3, t143]
private lemma t432 : Nat.totient 432 = 144 := by rw [show 432 = 16 * 27 from rfl, Nat.totient_mul (by decide), t16, t27]
private lemma t433 : Nat.totient 433 = 432 := Nat.totient_prime p433
private lemma t434 : Nat.totient 434 = 180 := by rw [show 434 = 2 * 217 from rfl, Nat.totient_mul (by decide), t2, t217]
private lemma t436 : Nat.totient 436 = 216 := by rw [show 436 = 4 * 109 from rfl, Nat.totient_mul (by decide), t4, t109]
private lemma t437 : Nat.totient 437 = 396 := by rw [show 437 = 19 * 23 from rfl, Nat.totient_mul (by decide), t19, t23]
private lemma t438 : Nat.totient 438 = 144 := by rw [show 438 = 2 * 219 from rfl, Nat.totient_mul (by decide), t2, t219]
private lemma t441 : Nat.totient 441 = 252 := by rw [show 441 = 9 * 49 from rfl, Nat.totient_mul (by decide), t9, t49]
private lemma t442 : Nat.totient 442 = 192 := by rw [show 442 = 2 * 221 from rfl, Nat.totient_mul (by decide), t2, t221]
private lemma t444 : Nat.totient 444 = 144 := by rw [show 444 = 4 * 111 from rfl, Nat.totient_mul (by decide), t4, t111]
private lemma t448 : Nat.totient 448 = 192 := by rw [show 448 = 64 * 7 from rfl, Nat.totient_mul (by decide), t64, t7]
private lemma t450 : Nat.totient 450 = 120 := by rw [show 450 = 2 * 225 from rfl, Nat.totient_mul (by decide), t2, t225]
private lemma t453 : Nat.totient 453 = 300 := by rw [show 453 = 3 * 151 from rfl, Nat.totient_mul (by decide), t3, t151]
private lemma t455 : Nat.totient 455 = 288 := by rw [show 455 = 5 * 91 from rfl, Nat.totient_mul (by decide), t5, t91]
private lemma t456 : Nat.totient 456 = 144 := by rw [show 456 = 8 * 57 from rfl, Nat.totient_mul (by decide), t8, t57]
private lemma t457 : Nat.totient 457 = 456 := Nat.totient_prime p457
private lemma t458 : Nat.totient 458 = 228 := by rw [show 458 = 2 * 229 from rfl, Nat.totient_mul (by decide), t2, t229]
private lemma t459 : Nat.totient 459 = 288 := by rw [show 459 = 27 * 17 from rfl, Nat.totient_mul (by decide), t27, t17]
private lemma t462 : Nat.totient 462 = 120 := by rw [show 462 = 2 * 231 from rfl, Nat.totient_mul (by decide), t2, t231]
private lemma t463 : Nat.totient 463 = 462 := Nat.totient_prime p463
private lemma t468 : Nat.totient 468 = 144 := by rw [show 468 = 4 * 117 from rfl, Nat.totient_mul (by decide), t4, t117]
private lemma t469 : Nat.totient 469 = 396 := by rw [show 469 = 7 * 67 from rfl, Nat.totient_mul (by decide), t7, t67]
private lemma t473 : Nat.totient 473 = 420 := by rw [show 473 = 11 * 43 from rfl, Nat.totient_mul (by decide), t11, t43]
private lemma t474 : Nat.totient 474 = 156 := by rw [show 474 = 2 * 237 from rfl, Nat.totient_mul (by decide), t2, t237]
private lemma t475 : Nat.totient 475 = 360 := by rw [show 475 = 25 * 19 from rfl, Nat.totient_mul (by decide), t25, t19]
private lemma t476 : Nat.totient 476 = 192 := by rw [show 476 = 4 * 119 from rfl, Nat.totient_mul (by decide), t4, t119]
private lemma t481 : Nat.totient 481 = 432 := by rw [show 481 = 13 * 37 from rfl, Nat.totient_mul (by decide), t13, t37]
private lemma t486 : Nat.totient 486 = 162 := by rw [show 486 = 2 * 243 from rfl, Nat.totient_mul (by decide), t2, t243]
private lemma t489 : Nat.totient 489 = 324 := by rw [show 489 = 3 * 163 from rfl, Nat.totient_mul (by decide), t3, t163]
private lemma t490 : Nat.totient 490 = 168 := by rw [show 490 = 2 * 245 from rfl, Nat.totient_mul (by decide), t2, t245]
private lemma t494 : Nat.totient 494 = 216 := by rw [show 494 = 2 * 247 from rfl, Nat.totient_mul (by decide), t2, t247]
private lemma t496 : Nat.totient 496 = 240 := by rw [show 496 = 16 * 31 from rfl, Nat.totient_mul (by decide), t16, t31]
private lemma t497 : Nat.totient 497 = 420 := by rw [show 497 = 7 * 71 from rfl, Nat.totient_mul (by decide), t7, t71]
private lemma t504 : Nat.totient 504 = 144 := by rw [show 504 = 8 * 63 from rfl, Nat.totient_mul (by decide), t8, t63]
private lemma t507 : Nat.totient 507 = 312 := by rw [show 507 = 3 * 169 from rfl, Nat.totient_mul (by decide), t3, t169]
private lemma t508 : Nat.totient 508 = 252 := by rw [show 508 = 4 * 127 from rfl, Nat.totient_mul (by decide), t4, t127]
private lemma t511 : Nat.totient 511 = 432 := by rw [show 511 = 7 * 73 from rfl, Nat.totient_mul (by decide), t7, t73]
private lemma t513 : Nat.totient 513 = 324 := by rw [show 513 = 27 * 19 from rfl, Nat.totient_mul (by decide), t27, t19]
private lemma t515 : Nat.totient 515 = 408 := by rw [show 515 = 5 * 103 from rfl, Nat.totient_mul (by decide), t5, t103]
private lemma t518 : Nat.totient 518 = 216 := by rw [show 518 = 2 * 259 from rfl, Nat.totient_mul (by decide), t2, t259]
private lemma t520 : Nat.totient 520 = 192 := by rw [show 520 = 8 * 65 from rfl, Nat.totient_mul (by decide), t8, t65]
private lemma t522 : Nat.totient 522 = 168 := by rw [show 522 = 2 * 261 from rfl, Nat.totient_mul (by decide), t2, t261]
private lemma t527 : Nat.totient 527 = 480 := by rw [show 527 = 17 * 31 from rfl, Nat.totient_mul (by decide), t17, t31]
private lemma t531 : Nat.totient 531 = 348 := by rw [show 531 = 9 * 59 from rfl, Nat.totient_mul (by decide), t9, t59]
private lemma t532 : Nat.totient 532 = 216 := by rw [show 532 = 4 * 133 from rfl, Nat.totient_mul (by decide), t4, t133]
private lemma t533 : Nat.totient 533 = 480 := by rw [show 533 = 13 * 41 from rfl, Nat.totient_mul (by decide), t13, t41]
private lemma t539 : Nat.totient 539 = 420 := by rw [show 539 = 49 * 11 from rfl, Nat.totient_mul (by decide), t49, t11]
private lemma t540 : Nat.totient 540 = 144 := by rw [show 540 = 4 * 135 from rfl, Nat.totient_mul (by decide), t4, t135]
private lemma t543 : Nat.totient 543 = 360 := by rw [show 543 = 3 * 181 from rfl, Nat.totient_mul (by decide), t3, t181]
private lemma t545 : Nat.totient 545 = 432 := by rw [show 545 = 5 * 109 from rfl, Nat.totient_mul (by decide), t5, t109]
private lemma t546 : Nat.totient 546 = 144 := by rw [show 546 = 2 * 273 from rfl, Nat.totient_mul (by decide), t2, t273]
private lemma t549 : Nat.totient 549 = 360 := by rw [show 549 = 9 * 61 from rfl, Nat.totient_mul (by decide), t9, t61]
private lemma t554 : Nat.totient 554 = 276 := by rw [show 554 = 2 * 277 from rfl, Nat.totient_mul (by decide), t2, t277]
private lemma t555 : Nat.totient 555 = 288 := by rw [show 555 = 3 * 185 from rfl, Nat.totient_mul (by decide), t3, t185]
private lemma t556 : Nat.totient 556 = 276 := by rw [show 556 = 4 * 139 from rfl, Nat.totient_mul (by decide), t4, t139]
private lemma t558 : Nat.totient 558 = 180 := by rw [show 558 = 2 * 279 from rfl, Nat.totient_mul (by decide), t2, t279]
private lemma t559 : Nat.totient 559 = 504 := by rw [show 559 = 13 * 43 from rfl, Nat.totient_mul (by decide), t13, t43]
private lemma t560 : Nat.totient 560 = 192 := by rw [show 560 = 16 * 35 from rfl, Nat.totient_mul (by decide), t16, t35]
private lemma t567 : Nat.totient 567 = 324 := by rw [show 567 = 81 * 7 from rfl, Nat.totient_mul (by decide), t81, t7]
private lemma t570 : Nat.totient 570 = 144 := by rw [show 570 = 2 * 285 from rfl, Nat.totient_mul (by decide), t2, t285]
private lemma t574 : Nat.totient 574 = 240 := by rw [show 574 = 2 * 287 from rfl, Nat.totient_mul (by decide), t2, t287]
private lemma t577 : Nat.totient 577 = 576 := Nat.totient_prime p577
private lemma t584 : Nat.totient 584 = 288 := by rw [show 584 = 8 * 73 from rfl, Nat.totient_mul (by decide), t8, t73]
private lemma t588 : Nat.totient 588 = 168 := by rw [show 588 = 4 * 147 from rfl, Nat.totient_mul (by decide), t4, t147]
private lemma t589 : Nat.totient 589 = 540 := by rw [show 589 = 19 * 31 from rfl, Nat.totient_mul (by decide), t19, t31]
private lemma t594 : Nat.totient 594 = 180 := by rw [show 594 = 2 * 297 from rfl, Nat.totient_mul (by decide), t2, t297]
private lemma t595 : Nat.totient 595 = 384 := by rw [show 595 = 5 * 119 from rfl, Nat.totient_mul (by decide), t5, t119]
private lemma t597 : Nat.totient 597 = 396 := by rw [show 597 = 3 * 199 from rfl, Nat.totient_mul (by decide), t3, t199]
private lemma t602 : Nat.totient 602 = 252 := by rw [show 602 = 2 * 301 from rfl, Nat.totient_mul (by decide), t2, t301]
private lemma t603 : Nat.totient 603 = 396 := by rw [show 603 = 9 * 67 from rfl, Nat.totient_mul (by decide), t9, t67]
private lemma t604 : Nat.totient 604 = 300 := by rw [show 604 = 4 * 151 from rfl, Nat.totient_mul (by decide), t4, t151]
private lemma t608 : Nat.totient 608 = 288 := by rw [show 608 = 32 * 19 from rfl, Nat.totient_mul (by decide), t32, t19]
private lemma t609 : Nat.totient 609 = 336 := by rw [show 609 = 3 * 203 from rfl, Nat.totient_mul (by decide), t3, t203]
private lemma t611 : Nat.totient 611 = 552 := by rw [show 611 = 13 * 47 from rfl, Nat.totient_mul (by decide), t13, t47]
private lemma t612 : Nat.totient 612 = 192 := by rw [show 612 = 4 * 153 from rfl, Nat.totient_mul (by decide), t4, t153]
private lemma t618 : Nat.totient 618 = 204 := by rw [show 618 = 2 * 309 from rfl, Nat.totient_mul (by decide), t2, t309]
private lemma t621 : Nat.totient 621 = 396 := by rw [show 621 = 27 * 23 from rfl, Nat.totient_mul (by decide), t27, t23]
private lemma t624 : Nat.totient 624 = 192 := by rw [show 624 = 16 * 39 from rfl, Nat.totient_mul (by decide), t16, t39]
private lemma t627 : Nat.totient 627 = 360 := by rw [show 627 = 3 * 209 from rfl, Nat.totient_mul (by decide), t3, t209]
private lemma t629 : Nat.totient 629 = 576 := by rw [show 629 = 17 * 37 from rfl, Nat.totient_mul (by decide), t17, t37]
private lemma t630 : Nat.totient 630 = 144 := by rw [show 630 = 2 * 315 from rfl, Nat.totient_mul (by decide), t2, t315]
private lemma t632 : Nat.totient 632 = 312 := by rw [show 632 = 8 * 79 from rfl, Nat.totient_mul (by decide), t8, t79]
private lemma t633 : Nat.totient 633 = 420 := by rw [show 633 = 3 * 211 from rfl, Nat.totient_mul (by decide), t3, t211]
private lemma t635 : Nat.totient 635 = 504 := by rw [show 635 = 5 * 127 from rfl, Nat.totient_mul (by decide), t5, t127]
private lemma t637 : Nat.totient 637 = 504 := by rw [show 637 = 49 * 13 from rfl, Nat.totient_mul (by decide), t49, t13]
private lemma t639 : Nat.totient 639 = 420 := by rw [show 639 = 9 * 71 from rfl, Nat.totient_mul (by decide), t9, t71]
private lemma t645 : Nat.totient 645 = 336 := by rw [show 645 = 3 * 215 from rfl, Nat.totient_mul (by decide), t3, t215]
private lemma t648 : Nat.totient 648 = 216 := by rw [show 648 = 8 * 81 from rfl, Nat.totient_mul (by decide), t8, t81]
private lemma t650 : Nat.totient 650 = 240 := by rw [show 650 = 2 * 325 from rfl, Nat.totient_mul (by decide), t2, t325]
private lemma t651 : Nat.totient 651 = 360 := by rw [show 651 = 3 * 217 from rfl, Nat.totient_mul (by decide), t3, t217]
private lemma t652 : Nat.totient 652 = 324 := by rw [show 652 = 4 * 163 from rfl, Nat.totient_mul (by decide), t4, t163]
private lemma t654 : Nat.totient 654 = 216 := by rw [show 654 = 2 * 327 from rfl, Nat.totient_mul (by decide), t2, t327]
private lemma t657 : Nat.totient 657 = 432 := by rw [show 657 = 9 * 73 from rfl, Nat.totient_mul (by decide), t9, t73]
private lemma t658 : Nat.totient 658 = 276 := by rw [show 658 = 2 * 329 from rfl, Nat.totient_mul (by decide), t2, t329]
private lemma t663 : Nat.totient 663 = 384 := by rw [show 663 = 3 * 221 from rfl, Nat.totient_mul (by decide), t3, t221]
private lemma t665 : Nat.totient 665 = 432 := by rw [show 665 = 5 * 133 from rfl, Nat.totient_mul (by decide), t5, t133]
private lemma t666 : Nat.totient 666 = 216 := by rw [show 666 = 2 * 333 from rfl, Nat.totient_mul (by decide), t2, t333]
private lemma t669 : Nat.totient 669 = 444 := by rw [show 669 = 3 * 223 from rfl, Nat.totient_mul (by decide), t3, t223]
private lemma t672 : Nat.totient 672 = 192 := by rw [show 672 = 32 * 21 from rfl, Nat.totient_mul (by decide), t32, t21]
private lemma t674 : Nat.totient 674 = 336 := by rw [show 674 = 2 * 337 from rfl, Nat.totient_mul (by decide), t2, t337]
private lemma t675 : Nat.totient 675 = 360 := by rw [show 675 = 27 * 25 from rfl, Nat.totient_mul (by decide), t27, t25]
private lemma t676 : Nat.totient 676 = 312 := by rw [show 676 = 4 * 169 from rfl, Nat.totient_mul (by decide), t4, t169]
private lemma t679 : Nat.totient 679 = 576 := by rw [show 679 = 7 * 97 from rfl, Nat.totient_mul (by decide), t7, t97]
private lemma t682 : Nat.totient 682 = 300 := by rw [show 682 = 2 * 341 from rfl, Nat.totient_mul (by decide), t2, t341]
private lemma t684 : Nat.totient 684 = 216 := by rw [show 684 = 4 * 171 from rfl, Nat.totient_mul (by decide), t4, t171]
private lemma t687 : Nat.totient 687 = 456 := by rw [show 687 = 3 * 229 from rfl, Nat.totient_mul (by decide), t3, t229]
private lemma t688 : Nat.totient 688 = 336 := by rw [show 688 = 16 * 43 from rfl, Nat.totient_mul (by decide), t16, t43]
private lemma t693 : Nat.totient 693 = 360 := by rw [show 693 = 9 * 77 from rfl, Nat.totient_mul (by decide), t9, t77]
private lemma t695 : Nat.totient 695 = 552 := by rw [show 695 = 5 * 139 from rfl, Nat.totient_mul (by decide), t5, t139]
private lemma t698 : Nat.totient 698 = 348 := by rw [show 698 = 2 * 349 from rfl, Nat.totient_mul (by decide), t2, t349]
private lemma t702 : Nat.totient 702 = 216 := by rw [show 702 = 2 * 351 from rfl, Nat.totient_mul (by decide), t2, t351]
private lemma t711 : Nat.totient 711 = 468 := by rw [show 711 = 9 * 79 from rfl, Nat.totient_mul (by decide), t9, t79]
private lemma t714 : Nat.totient 714 = 192 := by rw [show 714 = 2 * 357 from rfl, Nat.totient_mul (by decide), t2, t357]
private lemma t720 : Nat.totient 720 = 192 := by rw [show 720 = 16 * 45 from rfl, Nat.totient_mul (by decide), t16, t45]
private lemma t723 : Nat.totient 723 = 480 := by rw [show 723 = 3 * 241 from rfl, Nat.totient_mul (by decide), t3, t241]
private lemma t724 : Nat.totient 724 = 360 := by rw [show 724 = 4 * 181 from rfl, Nat.totient_mul (by decide), t4, t181]
private lemma t728 : Nat.totient 728 = 288 := by rw [show 728 = 8 * 91 from rfl, Nat.totient_mul (by decide), t8, t91]
private lemma t730 : Nat.totient 730 = 288 := by rw [show 730 = 2 * 365 from rfl, Nat.totient_mul (by decide), t2, t365]
private lemma t735 : Nat.totient 735 = 336 := by rw [show 735 = 3 * 245 from rfl, Nat.totient_mul (by decide), t3, t245]
private lemma t740 : Nat.totient 740 = 288 := by rw [show 740 = 4 * 185 from rfl, Nat.totient_mul (by decide), t4, t185]
private lemma t741 : Nat.totient 741 = 432 := by rw [show 741 = 3 * 247 from rfl, Nat.totient_mul (by decide), t3, t247]
private lemma t746 : Nat.totient 746 = 372 := by rw [show 746 = 2 * 373 from rfl, Nat.totient_mul (by decide), t2, t373]
private lemma t747 : Nat.totient 747 = 492 := by rw [show 747 = 9 * 83 from rfl, Nat.totient_mul (by decide), t9, t83]
private lemma t754 : Nat.totient 754 = 336 := by rw [show 754 = 2 * 377 from rfl, Nat.totient_mul (by decide), t2, t377]
private lemma t756 : Nat.totient 756 = 216 := by rw [show 756 = 4 * 189 from rfl, Nat.totient_mul (by decide), t4, t189]
private lemma t762 : Nat.totient 762 = 252 := by rw [show 762 = 2 * 381 from rfl, Nat.totient_mul (by decide), t2, t381]
private lemma t774 : Nat.totient 774 = 252 := by rw [show 774 = 2 * 387 from rfl, Nat.totient_mul (by decide), t2, t387]
private lemma t776 : Nat.totient 776 = 384 := by rw [show 776 = 8 * 97 from rfl, Nat.totient_mul (by decide), t8, t97]
private lemma t777 : Nat.totient 777 = 432 := by rw [show 777 = 3 * 259 from rfl, Nat.totient_mul (by decide), t3, t259]
private lemma t780 : Nat.totient 780 = 192 := by rw [show 780 = 4 * 195 from rfl, Nat.totient_mul (by decide), t4, t195]
private lemma t783 : Nat.totient 783 = 504 := by rw [show 783 = 27 * 29 from rfl, Nat.totient_mul (by decide), t27, t29]
private lemma t794 : Nat.totient 794 = 396 := by rw [show 794 = 2 * 397 from rfl, Nat.totient_mul (by decide), t2, t397]
private lemma t796 : Nat.totient 796 = 396 := by rw [show 796 = 4 * 199 from rfl, Nat.totient_mul (by decide), t4, t199]
private lemma t798 : Nat.totient 798 = 216 := by rw [show 798 = 2 * 399 from rfl, Nat.totient_mul (by decide), t2, t399]
private lemma t801 : Nat.totient 801 = 528 := by rw [show 801 = 9 * 89 from rfl, Nat.totient_mul (by decide), t9, t89]
private lemma t805 : Nat.totient 805 = 528 := by rw [show 805 = 5 * 161 from rfl, Nat.totient_mul (by decide), t5, t161]
private lemma t806 : Nat.totient 806 = 360 := by rw [show 806 = 2 * 403 from rfl, Nat.totient_mul (by decide), t2, t403]
private lemma t810 : Nat.totient 810 = 216 := by rw [show 810 = 2 * 405 from rfl, Nat.totient_mul (by decide), t2, t405]
private lemma t813 : Nat.totient 813 = 540 := by rw [show 813 = 3 * 271 from rfl, Nat.totient_mul (by decide), t3, t271]
private lemma t814 : Nat.totient 814 = 360 := by rw [show 814 = 2 * 407 from rfl, Nat.totient_mul (by decide), t2, t407]
private lemma t818 : Nat.totient 818 = 408 := by rw [show 818 = 2 * 409 from rfl, Nat.totient_mul (by decide), t2, t409]
private lemma t819 : Nat.totient 819 = 432 := by rw [show 819 = 9 * 91 from rfl, Nat.totient_mul (by decide), t9, t91]
private lemma t824 : Nat.totient 824 = 408 := by rw [show 824 = 8 * 103 from rfl, Nat.totient_mul (by decide), t8, t103]
private lemma t826 : Nat.totient 826 = 348 := by rw [show 826 = 2 * 413 from rfl, Nat.totient_mul (by decide), t2, t413]
private lemma t828 : Nat.totient 828 = 264 := by rw [show 828 = 4 * 207 from rfl, Nat.totient_mul (by decide), t4, t207]
private lemma t831 : Nat.totient 831 = 552 := by rw [show 831 = 3 * 277 from rfl, Nat.totient_mul (by decide), t3, t277]
private lemma t832 : Nat.totient 832 = 384 := by rw [show 832 = 64 * 13 from rfl, Nat.totient_mul (by decide), t64, t13]
private lemma t834 : Nat.totient 834 = 276 := by rw [show 834 = 2 * 417 from rfl, Nat.totient_mul (by decide), t2, t417]
private lemma t836 : Nat.totient 836 = 360 := by rw [show 836 = 4 * 209 from rfl, Nat.totient_mul (by decide), t4, t209]
private lemma t840 : Nat.totient 840 = 192 := by rw [show 840 = 8 * 105 from rfl, Nat.totient_mul (by decide), t8, t105]
private lemma t842 : Nat.totient 842 = 420 := by rw [show 842 = 2 * 421 from rfl, Nat.totient_mul (by decide), t2, t421]
private lemma t844 : Nat.totient 844 = 420 := by rw [show 844 = 4 * 211 from rfl, Nat.totient_mul (by decide), t4, t211]
private lemma t846 : Nat.totient 846 = 276 := by rw [show 846 = 2 * 423 from rfl, Nat.totient_mul (by decide), t2, t423]
private lemma t849 : Nat.totient 849 = 564 := by rw [show 849 = 3 * 283 from rfl, Nat.totient_mul (by decide), t3, t283]
private lemma t854 : Nat.totient 854 = 360 := by rw [show 854 = 2 * 427 from rfl, Nat.totient_mul (by decide), t2, t427]
private lemma t855 : Nat.totient 855 = 432 := by rw [show 855 = 9 * 95 from rfl, Nat.totient_mul (by decide), t9, t95]
private lemma t858 : Nat.totient 858 = 240 := by rw [show 858 = 2 * 429 from rfl, Nat.totient_mul (by decide), t2, t429]
private lemma t860 : Nat.totient 860 = 336 := by rw [show 860 = 4 * 215 from rfl, Nat.totient_mul (by decide), t4, t215]
private lemma t861 : Nat.totient 861 = 480 := by rw [show 861 = 3 * 287 from rfl, Nat.totient_mul (by decide), t3, t287]
private lemma t864 : Nat.totient 864 = 288 := by rw [show 864 = 32 * 27 from rfl, Nat.totient_mul (by decide), t32, t27]
private lemma t866 : Nat.totient 866 = 432 := by rw [show 866 = 2 * 433 from rfl, Nat.totient_mul (by decide), t2, t433]
private lemma t868 : Nat.totient 868 = 360 := by rw [show 868 = 4 * 217 from rfl, Nat.totient_mul (by decide), t4, t217]
private lemma t872 : Nat.totient 872 = 432 := by rw [show 872 = 8 * 109 from rfl, Nat.totient_mul (by decide), t8, t109]
private lemma t873 : Nat.totient 873 = 576 := by rw [show 873 = 9 * 97 from rfl, Nat.totient_mul (by decide), t9, t97]
private lemma t874 : Nat.totient 874 = 396 := by rw [show 874 = 2 * 437 from rfl, Nat.totient_mul (by decide), t2, t437]
private lemma t875 : Nat.totient 875 = 600 := by rw [show 875 = 125 * 7 from rfl, Nat.totient_mul (by decide), t125, t7]
private lemma t876 : Nat.totient 876 = 288 := by rw [show 876 = 4 * 219 from rfl, Nat.totient_mul (by decide), t4, t219]
private lemma t882 : Nat.totient 882 = 252 := by rw [show 882 = 2 * 441 from rfl, Nat.totient_mul (by decide), t2, t441]
private lemma t884 : Nat.totient 884 = 384 := by rw [show 884 = 4 * 221 from rfl, Nat.totient_mul (by decide), t4, t221]
private lemma t888 : Nat.totient 888 = 288 := by rw [show 888 = 8 * 111 from rfl, Nat.totient_mul (by decide), t8, t111]
private lemma t891 : Nat.totient 891 = 540 := by rw [show 891 = 81 * 11 from rfl, Nat.totient_mul (by decide), t81, t11]
private lemma t892 : Nat.totient 892 = 444 := by rw [show 892 = 4 * 223 from rfl, Nat.totient_mul (by decide), t4, t223]
private lemma t897 : Nat.totient 897 = 528 := by rw [show 897 = 3 * 299 from rfl, Nat.totient_mul (by decide), t3, t299]
private lemma t900 : Nat.totient 900 = 240 := by rw [show 900 = 4 * 225 from rfl, Nat.totient_mul (by decide), t4, t225]
private lemma t903 : Nat.totient 903 = 504 := by rw [show 903 = 3 * 301 from rfl, Nat.totient_mul (by decide), t3, t301]
private lemma t906 : Nat.totient 906 = 300 := by rw [show 906 = 2 * 453 from rfl, Nat.totient_mul (by decide), t2, t453]
private lemma t910 : Nat.totient 910 = 288 := by rw [show 910 = 2 * 455 from rfl, Nat.totient_mul (by decide), t2, t455]
private lemma t912 : Nat.totient 912 = 288 := by rw [show 912 = 16 * 57 from rfl, Nat.totient_mul (by decide), t16, t57]
private lemma t914 : Nat.totient 914 = 456 := by rw [show 914 = 2 * 457 from rfl, Nat.totient_mul (by decide), t2, t457]
private lemma t915 : Nat.totient 915 = 480 := by rw [show 915 = 3 * 305 from rfl, Nat.totient_mul (by decide), t3, t305]
private lemma t916 : Nat.totient 916 = 456 := by rw [show 916 = 4 * 229 from rfl, Nat.totient_mul (by decide), t4, t229]
private lemma t918 : Nat.totient 918 = 288 := by rw [show 918 = 2 * 459 from rfl, Nat.totient_mul (by decide), t2, t459]
private lemma t924 : Nat.totient 924 = 240 := by rw [show 924 = 4 * 231 from rfl, Nat.totient_mul (by decide), t4, t231]
private lemma t926 : Nat.totient 926 = 462 := by rw [show 926 = 2 * 463 from rfl, Nat.totient_mul (by decide), t2, t463]
private lemma t936 : Nat.totient 936 = 288 := by rw [show 936 = 8 * 117 from rfl, Nat.totient_mul (by decide), t8, t117]
private lemma t938 : Nat.totient 938 = 396 := by rw [show 938 = 2 * 469 from rfl, Nat.totient_mul (by decide), t2, t469]
private lemma t945 : Nat.totient 945 = 432 := by rw [show 945 = 27 * 35 from rfl, Nat.totient_mul (by decide), t27, t35]
private lemma t946 : Nat.totient 946 = 420 := by rw [show 946 = 2 * 473 from rfl, Nat.totient_mul (by decide), t2, t473]
private lemma t950 : Nat.totient 950 = 360 := by rw [show 950 = 2 * 475 from rfl, Nat.totient_mul (by decide), t2, t475]
private lemma t962 : Nat.totient 962 = 432 := by rw [show 962 = 2 * 481 from rfl, Nat.totient_mul (by decide), t2, t481]
private lemma t964 : Nat.totient 964 = 480 := by rw [show 964 = 4 * 241 from rfl, Nat.totient_mul (by decide), t4, t241]
private lemma t969 : Nat.totient 969 = 576 := by rw [show 969 = 3 * 323 from rfl, Nat.totient_mul (by decide), t3, t323]
private lemma t975 : Nat.totient 975 = 480 := by rw [show 975 = 3 * 325 from rfl, Nat.totient_mul (by decide), t3, t325]
private lemma t988 : Nat.totient 988 = 432 := by rw [show 988 = 4 * 247 from rfl, Nat.totient_mul (by decide), t4, t247]

private lemma w117 : 0 < a 117 := mk_P (Nat.zero_lt_succ 38) (Nat.zero_lt_succ 77) rfl t39 t78 ⟨4, rfl⟩ rfl gp29
private lemma w118 : 0 < a 118 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 98) rfl t19 t99 ⟨10, rfl⟩ rfl gp29
private lemma w119 : 0 < a 119 := mk_P (Nat.zero_lt_succ 34) (Nat.zero_lt_succ 83) rfl t35 t84 ⟨4, rfl⟩ rfl gp29
private lemma w120 : 0 < a 120 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 108) rfl t11 t109 ⟨18, rfl⟩ rfl gp29
private lemma w121 : 0 < a 121 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 72) rfl t48 t73 ⟨12, rfl⟩ rfl gp29
private lemma w122 : 0 < a 122 := mk_P (Nat.zero_lt_succ 45) (Nat.zero_lt_succ 75) rfl t46 t76 ⟨6, rfl⟩ rfl gp29
private lemma w123 : 0 < a 123 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 96) rfl t26 t97 ⟨16, rfl⟩ rfl gp29
private lemma w124 : 0 < a 124 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 71) rfl t52 t72 ⟨4, rfl⟩ rfl gp29
private lemma w125 : 0 < a 125 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 96) rfl t28 t97 ⟨16, rfl⟩ rfl gp29
private lemma w126 : 0 < a 126 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 98) rfl t27 t99 ⟨10, rfl⟩ rfl gp29
private lemma w127 : 0 < a 127 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 94) rfl t32 t95 ⟨12, rfl⟩ rfl gp29
private lemma w128 : 0 < a 128 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 110) rfl t17 t111 ⟨12, rfl⟩ rfl gp29
private lemma w129 : 0 < a 129 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 103) rfl t25 t104 ⟨8, rfl⟩ rfl gp29
private lemma w130 : 0 < a 130 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 104) rfl t25 t105 ⟨8, rfl⟩ rfl gp29
private lemma w131 : 0 < a 131 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 108) rfl t22 t109 ⟨18, rfl⟩ rfl gp29
private lemma w132 : 0 < a 132 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 118) rfl t13 t119 ⟨16, rfl⟩ rfl gp29
private lemma w133 : 0 < a 133 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 96) rfl t36 t97 ⟨16, rfl⟩ rfl gp29
private lemma w134 : 0 < a 134 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 116) rfl t17 t117 ⟨12, rfl⟩ rfl gp29
private lemma w135 : 0 < a 135 := mk_P (Nat.zero_lt_succ 39) (Nat.zero_lt_succ 94) rfl t40 t95 ⟨12, rfl⟩ rfl gp29
private lemma w136 : 0 < a 136 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 83) rfl t52 t84 ⟨4, rfl⟩ rfl gp29
private lemma w137 : 0 < a 137 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 113) rfl t23 t114 ⟨6, rfl⟩ rfl gp29
private lemma w138 : 0 < a 138 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 104) rfl t33 t105 ⟨8, rfl⟩ rfl gp29
private lemma w139 : 0 < a 139 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 96) rfl t42 t97 ⟨16, rfl⟩ rfl gp29
private lemma w140 : 0 < a 140 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 118) rfl t21 t119 ⟨16, rfl⟩ rfl gp29
private lemma w141 : 0 < a 141 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 121) rfl t19 t122 ⟨10, rfl⟩ rfl gp29
private lemma w142 : 0 < a 142 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 89) rfl t52 t90 ⟨4, rfl⟩ rfl gp29
private lemma w143 : 0 < a 143 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 123) rfl t19 t124 ⟨10, rfl⟩ rfl gp29
private lemma w144 : 0 < a 144 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 132) rfl t11 t133 ⟨18, rfl⟩ rfl gp29
private lemma w145 : 0 < a 145 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 118) rfl t26 t119 ⟨16, rfl⟩ rfl gp29
private lemma w146 : 0 < a 146 := mk_P (Nat.zero_lt_succ 55) (Nat.zero_lt_succ 89) rfl t56 t90 ⟨4, rfl⟩ rfl gp29
private lemma w147 : 0 < a 147 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 118) rfl t28 t119 ⟨16, rfl⟩ rfl gp29
private lemma w148 : 0 < a 148 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 103) rfl t44 t104 ⟨8, rfl⟩ rfl gp29
private lemma w149 : 0 < a 149 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 125) rfl t23 t126 ⟨6, rfl⟩ rfl gp29
private lemma w150 : 0 < a 150 := mk_P (Nat.zero_lt_succ 71) (Nat.zero_lt_succ 77) rfl t72 t78 ⟨4, rfl⟩ rfl gp29
private lemma w151 : 0 < a 151 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 123) rfl t27 t124 ⟨10, rfl⟩ rfl gp29
private lemma w152 : 0 < a 152 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 134) rfl t17 t135 ⟨12, rfl⟩ rfl gp29
private lemma w153 : 0 < a 153 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 98) rfl t54 t99 ⟨10, rfl⟩ rfl gp29
private lemma w154 : 0 < a 154 := mk_P (Nat.zero_lt_succ 45) (Nat.zero_lt_succ 107) rfl t46 t108 ⟨6, rfl⟩ rfl gp29
private lemma w155 : 0 < a 155 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 132) rfl t22 t133 ⟨18, rfl⟩ rfl gp29
private lemma w156 : 0 < a 156 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 111) rfl t44 t112 ⟨8, rfl⟩ rfl gp29
private lemma w157 : 0 < a 157 := mk_P (Nat.zero_lt_succ 39) (Nat.zero_lt_succ 116) rfl t40 t117 ⟨12, rfl⟩ rfl gp29
private lemma w158 : 0 < a 158 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 142) rfl t15 t143 ⟨20, rfl⟩ rfl gp29
private lemma w159 : 0 < a 159 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 142) rfl t16 t143 ⟨20, rfl⟩ rfl gp29
private lemma w160 : 0 < a 160 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 156) rfl t3 t157 ⟨26, rfl⟩ rfl gp29
private lemma w161 : 0 < a 161 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 156) rfl t4 t157 ⟨26, rfl⟩ rfl gp29
private lemma w162 : 0 < a 162 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 123) rfl t38 t124 ⟨10, rfl⟩ rfl gp29
private lemma w163 : 0 < a 163 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 156) rfl t6 t157 ⟨26, rfl⟩ rfl gp29
private lemma w164 : 0 < a 164 := mk_P (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 162) rfl t1 t163 ⟨27, rfl⟩ rfl gp29
private lemma w165 : 0 < a 165 := mk_P (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 162) rfl t2 t163 ⟨27, rfl⟩ rfl gp29
private lemma w166 : 0 < a 166 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 152) rfl t13 t153 ⟨16, rfl⟩ rfl gp29
private lemma w167 : 0 < a 167 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 142) rfl t24 t143 ⟨20, rfl⟩ rfl gp29
private lemma w168 : 0 < a 168 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 160) rfl t7 t161 ⟨22, rfl⟩ rfl gp29
private lemma w169 : 0 < a 169 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 151) rfl t17 t152 ⟨12, rfl⟩ rfl gp29
private lemma w170 : 0 < a 170 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 160) rfl t9 t161 ⟨22, rfl⟩ rfl gp29
private lemma w171 : 0 < a 171 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 154) rfl t16 t155 ⟨20, rfl⟩ rfl gp29
private lemma w172 : 0 < a 172 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 168) rfl t3 t169 ⟨26, rfl⟩ rfl gp29
private lemma w173 : 0 < a 173 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 168) rfl t4 t169 ⟨26, rfl⟩ rfl gp29
private lemma w174 : 0 < a 174 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 152) rfl t21 t153 ⟨16, rfl⟩ rfl gp29
private lemma w175 : 0 < a 175 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 168) rfl t6 t169 ⟨26, rfl⟩ rfl gp29
private lemma w176 : 0 < a 176 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 121) rfl t54 t122 ⟨10, rfl⟩ rfl gp29
private lemma w177 : 0 < a 177 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 143) rfl t33 t144 ⟨8, rfl⟩ rfl gp29
private lemma w178 : 0 < a 178 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 145) rfl t32 t146 ⟨12, rfl⟩ rfl gp29
private lemma w179 : 0 < a 179 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 160) rfl t18 t161 ⟨22, rfl⟩ rfl gp29
private lemma w180 : 0 < a 180 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 147) rfl t32 t148 ⟨12, rfl⟩ rfl gp29
private lemma w181 : 0 < a 181 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 155) rfl t25 t156 ⟨8, rfl⟩ rfl gp29
private lemma w182 : 0 < a 182 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 170) rfl t11 t171 ⟨18, rfl⟩ rfl gp29
private lemma w183 : 0 < a 183 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 134) rfl t48 t135 ⟨12, rfl⟩ rfl gp29
private lemma w184 : 0 < a 184 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 151) rfl t32 t152 ⟨12, rfl⟩ rfl gp29
private lemma w185 : 0 < a 185 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 154) rfl t30 t155 ⟨20, rfl⟩ rfl gp29
private lemma w186 : 0 < a 186 := mk_P (Nat.zero_lt_succ 33) (Nat.zero_lt_succ 151) rfl t34 t152 ⟨12, rfl⟩ rfl gp29
private lemma w187 : 0 < a 187 := mk_P (Nat.zero_lt_succ 72) (Nat.zero_lt_succ 113) rfl t73 t114 ⟨6, rfl⟩ rfl gp79
private lemma w188 : 0 < a 188 := mk_P (Nat.zero_lt_succ 39) (Nat.zero_lt_succ 147) rfl t40 t148 ⟨12, rfl⟩ rfl gp29
private lemma w189 : 0 < a 189 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 155) rfl t33 t156 ⟨8, rfl⟩ rfl gp29
private lemma w190 : 0 < a 190 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 184) rfl t5 t185 ⟨24, rfl⟩ rfl gp29
private lemma w191 : 0 < a 191 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 174) rfl t16 t175 ⟨20, rfl⟩ rfl gp29
private lemma w192 : 0 < a 192 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 153) rfl t38 t154 ⟨10, rfl⟩ rfl gp29
private lemma w193 : 0 < a 193 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 184) rfl t8 t185 ⟨24, rfl⟩ rfl gp29
private lemma w194 : 0 < a 194 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 145) rfl t48 t146 ⟨12, rfl⟩ rfl gp29
private lemma w195 : 0 < a 195 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 184) rfl t10 t185 ⟨24, rfl⟩ rfl gp29
private lemma w196 : 0 < a 196 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 147) rfl t48 t148 ⟨12, rfl⟩ rfl gp29
private lemma w197 : 0 < a 197 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 184) rfl t12 t185 ⟨24, rfl⟩ rfl gp29
private lemma w198 : 0 < a 198 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 182) rfl t15 t183 ⟨20, rfl⟩ rfl gp29
private lemma w199 : 0 < a 199 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 182) rfl t16 t183 ⟨20, rfl⟩ rfl gp29
private lemma w200 : 0 < a 200 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 188) rfl t11 t189 ⟨18, rfl⟩ rfl gp29
private lemma w201 : 0 < a 201 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 167) rfl t33 t168 ⟨8, rfl⟩ rfl gp29
private lemma w202 : 0 < a 202 := mk_P (Nat.zero_lt_succ 58) (Nat.zero_lt_succ 142) rfl t59 t143 ⟨20, rfl⟩ rfl gp79
private lemma w203 : 0 < a 203 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 182) rfl t20 t183 ⟨20, rfl⟩ rfl gp29
private lemma w204 : 0 < a 204 := mk_P (Nat.zero_lt_succ 158) (Nat.zero_lt_succ 44) rfl t159 t45 ⟨4, rfl⟩ rfl gp109
private lemma w205 : 0 < a 205 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 185) rfl t19 t186 ⟨10, rfl⟩ rfl gp29
private lemma w206 : 0 < a 206 := mk_P (Nat.zero_lt_succ 49) (Nat.zero_lt_succ 155) rfl t50 t156 ⟨8, rfl⟩ rfl gp29
private lemma w207 : 0 < a 207 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 193) rfl t13 t194 ⟨16, rfl⟩ rfl gp29
private lemma w208 : 0 < a 208 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 200) rfl t7 t201 ⟨22, rfl⟩ rfl gp29
private lemma w209 : 0 < a 209 := mk_P (Nat.zero_lt_succ 94) (Nat.zero_lt_succ 113) rfl t95 t114 ⟨6, rfl⟩ rfl gp79
private lemma w210 : 0 < a 210 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 200) rfl t9 t201 ⟨22, rfl⟩ rfl gp29
private lemma w211 : 0 < a 211 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 188) rfl t22 t189 ⟨18, rfl⟩ rfl gp29
private lemma w212 : 0 < a 212 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 167) rfl t44 t168 ⟨8, rfl⟩ rfl gp29
private lemma w213 : 0 < a 213 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 185) rfl t27 t186 ⟨10, rfl⟩ rfl gp29
private lemma w214 : 0 < a 214 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 206) rfl t7 t207 ⟨22, rfl⟩ rfl gp29
private lemma w215 : 0 < a 215 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 200) rfl t14 t201 ⟨22, rfl⟩ rfl gp29
private lemma w216 : 0 < a 216 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 206) rfl t9 t207 ⟨22, rfl⟩ rfl gp29
private lemma w217 : 0 < a 217 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 197) rfl t19 t198 ⟨10, rfl⟩ rfl gp29
private lemma w218 : 0 < a 218 := mk_P (Nat.zero_lt_succ 49) (Nat.zero_lt_succ 167) rfl t50 t168 ⟨8, rfl⟩ rfl gp29
private lemma w219 : 0 < a 219 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 200) rfl t18 t201 ⟨22, rfl⟩ rfl gp29
private lemma w220 : 0 < a 220 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 193) rfl t26 t194 ⟨16, rfl⟩ rfl gp29
private lemma w221 : 0 < a 221 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 207) rfl t13 t208 ⟨16, rfl⟩ rfl gp29
private lemma w222 : 0 < a 222 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 193) rfl t28 t194 ⟨16, rfl⟩ rfl gp29
private lemma w223 : 0 < a 223 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 194) rfl t28 t195 ⟨16, rfl⟩ rfl gp29
private lemma w224 : 0 < a 224 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 218) rfl t5 t219 ⟨24, rfl⟩ rfl gp29
private lemma w225 : 0 < a 225 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 206) rfl t18 t207 ⟨22, rfl⟩ rfl gp29
private lemma w226 : 0 < a 226 := mk_P (Nat.zero_lt_succ 92) (Nat.zero_lt_succ 132) rfl t93 t133 ⟨18, rfl⟩ rfl gp79
private lemma w227 : 0 < a 227 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 218) rfl t8 t219 ⟨24, rfl⟩ rfl gp29
private lemma w228 : 0 < a 228 := mk_P (Nat.zero_lt_succ 151) (Nat.zero_lt_succ 75) rfl t152 t76 ⟨6, rfl⟩ rfl gp79
private lemma w229 : 0 < a 229 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 218) rfl t10 t219 ⟨24, rfl⟩ rfl gp29
private lemma w230 : 0 < a 230 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 193) rfl t36 t194 ⟨16, rfl⟩ rfl gp29
private lemma w231 : 0 < a 231 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 218) rfl t12 t219 ⟨24, rfl⟩ rfl gp29
private lemma w232 : 0 < a 232 := mk_P (Nat.zero_lt_succ 60) (Nat.zero_lt_succ 170) rfl t61 t171 ⟨18, rfl⟩ rfl gp79
private lemma w233 : 0 < a 233 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 215) rfl t17 t216 ⟨12, rfl⟩ rfl gp29
private lemma w234 : 0 < a 234 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 207) rfl t26 t208 ⟨16, rfl⟩ rfl gp29
private lemma w235 : 0 < a 235 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 209) rfl t25 t210 ⟨8, rfl⟩ rfl gp29
private lemma w236 : 0 < a 236 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 207) rfl t28 t208 ⟨16, rfl⟩ rfl gp29
private lemma w237 : 0 < a 237 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 223) rfl t13 t224 ⟨16, rfl⟩ rfl gp29
private lemma w238 : 0 < a 238 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 189) rfl t48 t190 ⟨12, rfl⟩ rfl gp29
private lemma w239 : 0 < a 239 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 221) rfl t17 t222 ⟨12, rfl⟩ rfl gp29
private lemma w240 : 0 < a 240 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 236) rfl t3 t237 ⟨26, rfl⟩ rfl gp29
private lemma w241 : 0 < a 241 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 236) rfl t4 t237 ⟨26, rfl⟩ rfl gp29
private lemma w242 : 0 < a 242 := mk_P (Nat.zero_lt_succ 59) (Nat.zero_lt_succ 181) rfl t60 t182 ⟨12, rfl⟩ rfl gp29
private lemma w243 : 0 < a 243 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 236) rfl t6 t237 ⟨26, rfl⟩ rfl gp29
private lemma w244 : 0 < a 244 := mk_P (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 242) rfl t1 t243 ⟨27, rfl⟩ rfl gp29
private lemma w245 : 0 < a 245 := mk_P (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 242) rfl t2 t243 ⟨27, rfl⟩ rfl gp29
private lemma w246 : 0 < a 246 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 230) rfl t15 t231 ⟨20, rfl⟩ rfl gp29
private lemma w247 : 0 < a 247 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 230) rfl t16 t231 ⟨20, rfl⟩ rfl gp29
private lemma w248 : 0 < a 248 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 215) rfl t32 t216 ⟨12, rfl⟩ rfl gp29
private lemma w249 : 0 < a 249 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 224) rfl t24 t225 ⟨20, rfl⟩ rfl gp29
private lemma w250 : 0 < a 250 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 223) rfl t26 t224 ⟨16, rfl⟩ rfl gp29
private lemma w251 : 0 < a 251 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 237) rfl t13 t238 ⟨16, rfl⟩ rfl gp29
private lemma w252 : 0 < a 252 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 223) rfl t28 t224 ⟨16, rfl⟩ rfl gp29
private lemma w253 : 0 < a 253 := mk_P (Nat.zero_lt_succ 189) (Nat.zero_lt_succ 62) rfl t190 t63 ⟨6, rfl⟩ rfl gp79
private lemma w254 : 0 < a 254 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 221) rfl t32 t222 ⟨12, rfl⟩ rfl gp29
private lemma w255 : 0 < a 255 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 230) rfl t24 t231 ⟨20, rfl⟩ rfl gp29
private lemma w256 : 0 < a 256 := mk_P (Nat.zero_lt_succ 33) (Nat.zero_lt_succ 221) rfl t34 t222 ⟨12, rfl⟩ rfl gp29
private lemma w257 : 0 < a 257 := mk_P (Nat.zero_lt_succ 66) (Nat.zero_lt_succ 189) rfl t67 t190 ⟨12, rfl⟩ rfl gp79
private lemma w258 : 0 < a 258 := mk_P (Nat.zero_lt_succ 181) (Nat.zero_lt_succ 75) rfl t182 t76 ⟨6, rfl⟩ rfl gp79
private lemma w259 : 0 < a 259 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 243) rfl t15 t244 ⟨20, rfl⟩ rfl gp29
private lemma w260 : 0 < a 260 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 243) rfl t16 t244 ⟨20, rfl⟩ rfl gp29
private lemma w261 : 0 < a 261 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 230) rfl t30 t231 ⟨20, rfl⟩ rfl gp29
private lemma w262 : 0 < a 262 := mk_P (Nat.zero_lt_succ 33) (Nat.zero_lt_succ 227) rfl t34 t228 ⟨12, rfl⟩ rfl gp29
private lemma w263 : 0 < a 263 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 247) rfl t15 t248 ⟨20, rfl⟩ rfl gp29
private lemma w264 : 0 < a 264 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 247) rfl t16 t248 ⟨20, rfl⟩ rfl gp29
private lemma w265 : 0 < a 265 := mk_P (Nat.zero_lt_succ 135) (Nat.zero_lt_succ 128) rfl t136 t129 ⟨14, rfl⟩ rfl gp79
private lemma w266 : 0 < a 266 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 237) rfl t28 t238 ⟨16, rfl⟩ rfl gp29
private lemma w267 : 0 < a 267 := mk_P (Nat.zero_lt_succ 114) (Nat.zero_lt_succ 151) rfl t115 t152 ⟨12, rfl⟩ rfl gp101
private lemma w268 : 0 < a 268 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 247) rfl t20 t248 ⟨20, rfl⟩ rfl gp29
private lemma w269 : 0 < a 269 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 251) rfl t17 t252 ⟨12, rfl⟩ rfl gp29
private lemma w270 : 0 < a 270 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 221) rfl t48 t222 ⟨12, rfl⟩ rfl gp29
private lemma w271 : 0 < a 271 := mk_P (Nat.zero_lt_succ 233) (Nat.zero_lt_succ 36) rfl t234 t37 ⟨6, rfl⟩ rfl gp79
private lemma w272 : 0 < a 272 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 247) rfl t24 t248 ⟨20, rfl⟩ rfl gp29
private lemma w273 : 0 < a 273 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 259) rfl t13 t260 ⟨16, rfl⟩ rfl gp29
private lemma w274 : 0 < a 274 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 243) rfl t30 t244 ⟨20, rfl⟩ rfl gp29
private lemma w275 : 0 < a 275 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 267) rfl t7 t268 ⟨22, rfl⟩ rfl gp29
private lemma w276 : 0 < a 276 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 227) rfl t48 t228 ⟨12, rfl⟩ rfl gp29
private lemma w277 : 0 < a 277 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 267) rfl t9 t268 ⟨22, rfl⟩ rfl gp29
private lemma w278 : 0 < a 278 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 272) rfl t5 t273 ⟨24, rfl⟩ rfl gp29
private lemma w279 : 0 < a 279 := mk_P (Nat.zero_lt_succ 60) (Nat.zero_lt_succ 217) rfl t61 t218 ⟨18, rfl⟩ rfl gp79
private lemma w280 : 0 < a 280 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 237) rfl t42 t238 ⟨16, rfl⟩ rfl gp29
private lemma w281 : 0 < a 281 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 272) rfl t8 t273 ⟨24, rfl⟩ rfl gp29
private lemma w282 : 0 < a 282 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 267) rfl t14 t268 ⟨22, rfl⟩ rfl gp29
private lemma w283 : 0 < a 283 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 272) rfl t10 t273 ⟨24, rfl⟩ rfl gp29
private lemma w284 : 0 < a 284 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 251) rfl t32 t252 ⟨12, rfl⟩ rfl gp29
private lemma w285 : 0 < a 285 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 272) rfl t12 t273 ⟨24, rfl⟩ rfl gp29
private lemma w286 : 0 < a 286 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 267) rfl t18 t268 ⟨22, rfl⟩ rfl gp29
private lemma w287 : 0 < a 287 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 269) rfl t17 t270 ⟨12, rfl⟩ rfl gp29
private lemma w288 : 0 < a 288 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 265) rfl t22 t266 ⟨18, rfl⟩ rfl gp29
private lemma w289 : 0 < a 289 := mk_P (Nat.zero_lt_succ 66) (Nat.zero_lt_succ 221) rfl t67 t222 ⟨12, rfl⟩ rfl gp79
private lemma w290 : 0 < a 290 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 284) rfl t5 t285 ⟨24, rfl⟩ rfl gp29
private lemma w291 : 0 < a 291 := mk_P (Nat.zero_lt_succ 227) (Nat.zero_lt_succ 62) rfl t228 t63 ⟨6, rfl⟩ rfl gp79
private lemma w292 : 0 < a 292 := mk_P (Nat.zero_lt_succ 39) (Nat.zero_lt_succ 251) rfl t40 t252 ⟨12, rfl⟩ rfl gp29
private lemma w293 : 0 < a 293 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 284) rfl t8 t285 ⟨24, rfl⟩ rfl gp29
private lemma w294 : 0 < a 294 := mk_P (Nat.zero_lt_succ 59) (Nat.zero_lt_succ 233) rfl t60 t234 ⟨12, rfl⟩ rfl gp29
private lemma w295 : 0 < a 295 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 284) rfl t10 t285 ⟨24, rfl⟩ rfl gp29
private lemma w296 : 0 < a 296 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 259) rfl t36 t260 ⟨16, rfl⟩ rfl gp29
private lemma w297 : 0 < a 297 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 291) rfl t5 t292 ⟨24, rfl⟩ rfl gp29
private lemma w298 : 0 < a 298 := mk_P (Nat.zero_lt_succ 141) (Nat.zero_lt_succ 155) rfl t142 t156 ⟨8, rfl⟩ rfl gp79
private lemma w299 : 0 < a 299 := mk_P (Nat.zero_lt_succ 169) (Nat.zero_lt_succ 128) rfl t170 t129 ⟨14, rfl⟩ rfl gp79
private lemma w300 : 0 < a 300 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 291) rfl t8 t292 ⟨24, rfl⟩ rfl gp29
private lemma w301 : 0 < a 301 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 295) rfl t5 t296 ⟨24, rfl⟩ rfl gp29
private lemma w302 : 0 < a 302 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 291) rfl t10 t292 ⟨24, rfl⟩ rfl gp29
private lemma w303 : 0 < a 303 := mk_P (Nat.zero_lt_succ 58) (Nat.zero_lt_succ 243) rfl t59 t244 ⟨20, rfl⟩ rfl gp79
private lemma w304 : 0 < a 304 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 295) rfl t8 t296 ⟨24, rfl⟩ rfl gp29
private lemma w305 : 0 < a 305 := mk_P (Nat.zero_lt_succ 88) (Nat.zero_lt_succ 215) rfl t89 t216 ⟨12, rfl⟩ rfl gp101
private lemma w306 : 0 < a 306 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 295) rfl t10 t296 ⟨24, rfl⟩ rfl gp29
private lemma w307 : 0 < a 307 := mk_P (Nat.zero_lt_succ 58) (Nat.zero_lt_succ 247) rfl t59 t248 ⟨20, rfl⟩ rfl gp79
private lemma w308 : 0 < a 308 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 295) rfl t12 t296 ⟨24, rfl⟩ rfl gp29
private lemma w309 : 0 < a 309 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 303) rfl t5 t304 ⟨24, rfl⟩ rfl gp29
private lemma w310 : 0 < a 310 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 285) rfl t24 t286 ⟨20, rfl⟩ rfl gp29
private lemma w311 : 0 < a 311 := mk_P (Nat.zero_lt_succ 81) (Nat.zero_lt_succ 228) rfl t82 t229 ⟨38, rfl⟩ rfl gp79
private lemma w312 : 0 < a 312 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 303) rfl t8 t304 ⟨24, rfl⟩ rfl gp29
private lemma w313 : 0 < a 313 := mk_P (Nat.zero_lt_succ 103) (Nat.zero_lt_succ 208) rfl t104 t209 ⟨30, rfl⟩ rfl gp79
private lemma w314 : 0 < a 314 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 303) rfl t10 t304 ⟨24, rfl⟩ rfl gp29
private lemma w315 : 0 < a 315 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 220) rfl t94 t221 ⟨32, rfl⟩ rfl gp79
private lemma w316 : 0 < a 316 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 303) rfl t12 t304 ⟨24, rfl⟩ rfl gp29
private lemma w317 : 0 < a 317 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 313) rfl t3 t314 ⟨26, rfl⟩ rfl gp29
private lemma w318 : 0 < a 318 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 313) rfl t4 t314 ⟨26, rfl⟩ rfl gp29
private lemma w319 : 0 < a 319 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 315) rfl t3 t316 ⟨26, rfl⟩ rfl gp29
private lemma w320 : 0 < a 320 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 315) rfl t4 t316 ⟨26, rfl⟩ rfl gp29
private lemma w321 : 0 < a 321 := mk_P (Nat.zero_lt_succ 103) (Nat.zero_lt_succ 216) rfl t104 t217 ⟨30, rfl⟩ rfl gp79
private lemma w322 : 0 < a 322 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 315) rfl t6 t316 ⟨26, rfl⟩ rfl gp29
private lemma w323 : 0 < a 323 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 314) rfl t8 t315 ⟨24, rfl⟩ rfl gp29
private lemma w324 : 0 < a 324 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 307) rfl t16 t308 ⟨20, rfl⟩ rfl gp29
private lemma w325 : 0 < a 325 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 314) rfl t10 t315 ⟨24, rfl⟩ rfl gp29
private lemma w326 : 0 < a 326 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 309) rfl t16 t310 ⟨20, rfl⟩ rfl gp29
private lemma w327 : 0 < a 327 := mk_P (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 325) rfl t1 t326 ⟨27, rfl⟩ rfl gp29
private lemma w328 : 0 < a 328 := mk_P (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 325) rfl t2 t326 ⟨27, rfl⟩ rfl gp29
private lemma w329 : 0 < a 329 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 321) rfl t7 t322 ⟨22, rfl⟩ rfl gp29
private lemma w330 : 0 < a 330 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 309) rfl t20 t310 ⟨20, rfl⟩ rfl gp29
private lemma w331 : 0 < a 331 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 321) rfl t9 t322 ⟨22, rfl⟩ rfl gp29
private lemma w332 : 0 < a 332 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 307) rfl t24 t308 ⟨20, rfl⟩ rfl gp29
private lemma w333 : 0 < a 333 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 311) rfl t21 t312 ⟨16, rfl⟩ rfl gp29
private lemma w334 : 0 < a 334 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 309) rfl t24 t310 ⟨20, rfl⟩ rfl gp29
private lemma w335 : 0 < a 335 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 323) rfl t11 t324 ⟨18, rfl⟩ rfl gp29
private lemma w336 : 0 < a 336 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 321) rfl t14 t322 ⟨22, rfl⟩ rfl gp29
private lemma w337 : 0 < a 337 := mk_P (Nat.zero_lt_succ 66) (Nat.zero_lt_succ 269) rfl t67 t270 ⟨12, rfl⟩ rfl gp79
private lemma w338 : 0 < a 338 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 311) rfl t26 t312 ⟨16, rfl⟩ rfl gp29
private lemma w339 : 0 < a 339 := mk_P (Nat.zero_lt_succ 109) (Nat.zero_lt_succ 228) rfl t110 t229 ⟨38, rfl⟩ rfl gp79
private lemma w340 : 0 < a 340 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 321) rfl t18 t322 ⟨22, rfl⟩ rfl gp29
private lemma w341 : 0 < a 341 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 337) rfl t3 t338 ⟨26, rfl⟩ rfl gp29
private lemma w342 : 0 < a 342 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 337) rfl t4 t338 ⟨26, rfl⟩ rfl gp29
private lemma w343 : 0 < a 343 := mk_P (Nat.zero_lt_succ 76) (Nat.zero_lt_succ 265) rfl t77 t266 ⟨18, rfl⟩ rfl gp79
private lemma w344 : 0 < a 344 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 337) rfl t6 t338 ⟨26, rfl⟩ rfl gp29
private lemma w345 : 0 < a 345 := mk_P (Nat.zero_lt_succ 58) (Nat.zero_lt_succ 285) rfl t59 t286 ⟨20, rfl⟩ rfl gp79
private lemma w346 : 0 < a 346 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 323) rfl t22 t324 ⟨18, rfl⟩ rfl gp29
private lemma w347 : 0 < a 347 := mk_P (Nat.zero_lt_succ 129) (Nat.zero_lt_succ 216) rfl t130 t217 ⟨30, rfl⟩ rfl gp79
private lemma w348 : 0 < a 348 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 311) rfl t36 t312 ⟨16, rfl⟩ rfl gp29
private lemma w349 : 0 < a 349 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 335) rfl t13 t336 ⟨16, rfl⟩ rfl gp29
private lemma w350 : 0 < a 350 := mk_P (Nat.zero_lt_succ 133) (Nat.zero_lt_succ 215) rfl t134 t216 ⟨12, rfl⟩ rfl gp79
private lemma w351 : 0 < a 351 := mk_P (Nat.zero_lt_succ 203) (Nat.zero_lt_succ 146) rfl t204 t147 ⟨14, rfl⟩ rfl gp79
private lemma w352 : 0 < a 352 := mk_P (Nat.zero_lt_succ 141) (Nat.zero_lt_succ 209) rfl t142 t210 ⟨8, rfl⟩ rfl gp79
private lemma w353 : 0 < a 353 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 341) rfl t11 t342 ⟨18, rfl⟩ rfl gp29
private lemma w354 : 0 < a 354 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 311) rfl t42 t312 ⟨16, rfl⟩ rfl gp29
private lemma w355 : 0 < a 355 := mk_P (Nat.zero_lt_succ 86) (Nat.zero_lt_succ 267) rfl t87 t268 ⟨22, rfl⟩ rfl gp79
private lemma w356 : 0 < a 356 := mk_P (Nat.zero_lt_succ 133) (Nat.zero_lt_succ 221) rfl t134 t222 ⟨12, rfl⟩ rfl gp79
private lemma w357 : 0 < a 357 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 335) rfl t21 t336 ⟨16, rfl⟩ rfl gp29
private lemma w358 : 0 < a 358 := mk_P (Nat.zero_lt_succ 56) (Nat.zero_lt_succ 300) rfl t57 t301 ⟨42, rfl⟩ rfl gp79
private lemma w359 : 0 < a 359 := mk_P (Nat.zero_lt_succ 92) (Nat.zero_lt_succ 265) rfl t93 t266 ⟨18, rfl⟩ rfl gp79
private lemma w360 : 0 < a 360 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 336) rfl t23 t337 ⟨56, rfl⟩ rfl gp79
private lemma w361 : 0 < a 361 := mk_P (Nat.zero_lt_succ 131) (Nat.zero_lt_succ 228) rfl t132 t229 ⟨38, rfl⟩ rfl gp79
private lemma w362 : 0 < a 362 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 335) rfl t26 t336 ⟨16, rfl⟩ rfl gp29
private lemma w363 : 0 < a 363 := mk_P (Nat.zero_lt_succ 121) (Nat.zero_lt_succ 240) rfl t122 t241 ⟨40, rfl⟩ rfl gp101
private lemma w364 : 0 < a 364 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 341) rfl t22 t342 ⟨18, rfl⟩ rfl gp29
private lemma w365 : 0 < a 365 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 349) rfl t15 t350 ⟨20, rfl⟩ rfl gp29
private lemma w366 : 0 < a 366 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 349) rfl t16 t350 ⟨20, rfl⟩ rfl gp29
private lemma w367 : 0 < a 367 := mk_P (Nat.zero_lt_succ 52) (Nat.zero_lt_succ 313) rfl t53 t314 ⟨26, rfl⟩ rfl gp79
private lemma w368 : 0 < a 368 := mk_P (Nat.zero_lt_succ 133) (Nat.zero_lt_succ 233) rfl t134 t234 ⟨12, rfl⟩ rfl gp79
private lemma w369 : 0 < a 369 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 363) rfl t5 t364 ⟨24, rfl⟩ rfl gp29
private lemma w370 : 0 < a 370 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 349) rfl t20 t350 ⟨20, rfl⟩ rfl gp29
private lemma w371 : 0 < a 371 := mk_P (Nat.zero_lt_succ 122) (Nat.zero_lt_succ 247) rfl t123 t248 ⟨20, rfl⟩ rfl gp101
private lemma w372 : 0 < a 372 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 363) rfl t8 t364 ⟨24, rfl⟩ rfl gp29
private lemma w373 : 0 < a 373 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 359) rfl t13 t360 ⟨16, rfl⟩ rfl gp29
private lemma w374 : 0 < a 374 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 363) rfl t10 t364 ⟨24, rfl⟩ rfl gp29
private lemma w375 : 0 < a 375 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 369) rfl t5 t370 ⟨24, rfl⟩ rfl gp29
private lemma w376 : 0 < a 376 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 363) rfl t12 t364 ⟨24, rfl⟩ rfl gp29
private lemma w377 : 0 < a 377 := mk_P (Nat.zero_lt_succ 75) (Nat.zero_lt_succ 300) rfl t76 t301 ⟨42, rfl⟩ rfl gp79
private lemma w378 : 0 < a 378 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 369) rfl t8 t370 ⟨24, rfl⟩ rfl gp29
private lemma w379 : 0 < a 379 := mk_P (Nat.zero_lt_succ 84) (Nat.zero_lt_succ 293) rfl t85 t294 ⟨14, rfl⟩ rfl gp79
private lemma w380 : 0 < a 380 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 369) rfl t10 t370 ⟨24, rfl⟩ rfl gp29
private lemma w381 : 0 < a 381 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 365) rfl t15 t366 ⟨20, rfl⟩ rfl gp29
private lemma w382 : 0 < a 382 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 369) rfl t12 t370 ⟨24, rfl⟩ rfl gp29
private lemma w383 : 0 < a 383 := mk_P (Nat.zero_lt_succ 45) (Nat.zero_lt_succ 336) rfl t46 t337 ⟨56, rfl⟩ rfl gp79
private lemma w384 : 0 < a 384 := mk_P (Nat.zero_lt_succ 104) (Nat.zero_lt_succ 278) rfl t105 t279 ⟨30, rfl⟩ rfl gp79
private lemma w385 : 0 < a 385 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 379) rfl t5 t380 ⟨24, rfl⟩ rfl gp29
private lemma w386 : 0 < a 386 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 365) rfl t20 t366 ⟨20, rfl⟩ rfl gp29
private lemma w387 : 0 < a 387 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 371) rfl t15 t372 ⟨20, rfl⟩ rfl gp29
private lemma w388 : 0 < a 388 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 379) rfl t8 t380 ⟨24, rfl⟩ rfl gp29
private lemma w389 : 0 < a 389 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 377) rfl t11 t378 ⟨18, rfl⟩ rfl gp29
private lemma w390 : 0 < a 390 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 379) rfl t10 t380 ⟨24, rfl⟩ rfl gp29
private lemma w391 : 0 < a 391 := mk_P (Nat.zero_lt_succ 52) (Nat.zero_lt_succ 337) rfl t53 t338 ⟨26, rfl⟩ rfl gp79
private lemma w392 : 0 < a 392 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 379) rfl t12 t380 ⟨24, rfl⟩ rfl gp29
private lemma w393 : 0 < a 393 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 348) rfl t44 t349 ⟨58, rfl⟩ rfl gp79
private lemma w394 : 0 < a 394 := mk_P (Nat.zero_lt_succ 42) (Nat.zero_lt_succ 350) rfl t43 t351 ⟨36, rfl⟩ rfl gp79
private lemma w395 : 0 < a 395 := mk_P (Nat.zero_lt_succ 135) (Nat.zero_lt_succ 258) rfl t136 t259 ⟨36, rfl⟩ rfl gp101
private lemma w396 : 0 < a 396 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 371) rfl t24 t372 ⟨20, rfl⟩ rfl gp29
private lemma w397 : 0 < a 397 := mk_P (Nat.zero_lt_succ 67) (Nat.zero_lt_succ 328) rfl t68 t329 ⟨46, rfl⟩ rfl gp79
private lemma w398 : 0 < a 398 := mk_P (Nat.zero_lt_succ 48) (Nat.zero_lt_succ 348) rfl t49 t349 ⟨58, rfl⟩ rfl gp101
private lemma w399 : 0 < a 399 := mk_P (Nat.zero_lt_succ 49) (Nat.zero_lt_succ 348) rfl t50 t349 ⟨58, rfl⟩ rfl gp79
private lemma w400 : 0 < a 400 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 377) rfl t22 t378 ⟨18, rfl⟩ rfl gp29
private lemma w401 : 0 < a 401 := mk_P (Nat.zero_lt_succ 76) (Nat.zero_lt_succ 323) rfl t77 t324 ⟨18, rfl⟩ rfl gp79
private lemma w402 : 0 < a 402 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 371) rfl t30 t372 ⟨20, rfl⟩ rfl gp29
private lemma w403 : 0 < a 403 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 389) rfl t13 t390 ⟨16, rfl⟩ rfl gp29
private lemma w404 : 0 < a 404 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 356) rfl t47 t357 ⟨32, rfl⟩ rfl gp79
private lemma w405 : 0 < a 405 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 372) rfl t32 t373 ⟨62, rfl⟩ rfl gp79
private lemma w406 : 0 < a 406 := mk_P (Nat.zero_lt_succ 68) (Nat.zero_lt_succ 336) rfl t69 t337 ⟨56, rfl⟩ rfl gp101
private lemma w407 : 0 < a 407 := mk_P (Nat.zero_lt_succ 33) (Nat.zero_lt_succ 372) rfl t34 t373 ⟨62, rfl⟩ rfl gp79
private lemma w408 : 0 < a 408 := mk_P (Nat.zero_lt_succ 163) (Nat.zero_lt_succ 243) rfl t164 t244 ⟨20, rfl⟩ rfl gp101
private lemma w409 : 0 < a 409 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 401) rfl t7 t402 ⟨22, rfl⟩ rfl gp29
private lemma w410 : 0 < a 410 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 396) rfl t13 t397 ⟨66, rfl⟩ rfl gp79
private lemma w411 : 0 < a 411 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 401) rfl t9 t402 ⟨22, rfl⟩ rfl gp29
private lemma w412 : 0 < a 412 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 395) rfl t16 t396 ⟨20, rfl⟩ rfl gp29
private lemma w413 : 0 < a 413 := mk_P (Nat.zero_lt_succ 39) (Nat.zero_lt_succ 372) rfl t40 t373 ⟨62, rfl⟩ rfl gp79
private lemma w414 : 0 < a 414 := mk_P (Nat.zero_lt_succ 335) (Nat.zero_lt_succ 77) rfl t336 t78 ⟨4, rfl⟩ rfl gp101
private lemma w415 : 0 < a 415 := mk_P (Nat.zero_lt_succ 65) (Nat.zero_lt_succ 348) rfl t66 t349 ⟨58, rfl⟩ rfl gp79
private lemma w416 : 0 < a 416 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 401) rfl t14 t402 ⟨22, rfl⟩ rfl gp29
private lemma w417 : 0 < a 417 := mk_P (Nat.zero_lt_succ 92) (Nat.zero_lt_succ 323) rfl t93 t324 ⟨18, rfl⟩ rfl gp79
private lemma w418 : 0 < a 418 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 389) rfl t28 t390 ⟨16, rfl⟩ rfl gp29
private lemma w419 : 0 < a 419 := mk_P (Nat.zero_lt_succ 76) (Nat.zero_lt_succ 341) rfl t77 t342 ⟨18, rfl⟩ rfl gp79
private lemma w420 : 0 < a 420 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 401) rfl t18 t402 ⟨22, rfl⟩ rfl gp29
private lemma w421 : 0 < a 421 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 413) rfl t7 t414 ⟨22, rfl⟩ rfl gp29
private lemma w422 : 0 < a 422 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 402) rfl t19 t403 ⟨60, rfl⟩ rfl gp79
private lemma w423 : 0 < a 423 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 413) rfl t9 t414 ⟨22, rfl⟩ rfl gp29
private lemma w424 : 0 < a 424 := mk_P (Nat.zero_lt_succ 36) (Nat.zero_lt_succ 386) rfl t37 t387 ⟨42, rfl⟩ rfl gp79
private lemma w425 : 0 < a 425 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 396) rfl t28 t397 ⟨66, rfl⟩ rfl gp79
private lemma w426 : 0 < a 426 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 395) rfl t30 t396 ⟨20, rfl⟩ rfl gp29
private lemma w427 : 0 < a 427 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 364) rfl t62 t365 ⟨48, rfl⟩ rfl gp79
private lemma w428 : 0 < a 428 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 413) rfl t14 t414 ⟨22, rfl⟩ rfl gp29
private lemma w429 : 0 < a 429 := mk_P (Nat.zero_lt_succ 91) (Nat.zero_lt_succ 336) rfl t92 t337 ⟨56, rfl⟩ rfl gp101
private lemma w430 : 0 < a 430 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 402) rfl t27 t403 ⟨60, rfl⟩ rfl gp79
private lemma w431 : 0 < a 431 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 408) rfl t22 t409 ⟨68, rfl⟩ rfl gp79
private lemma w432 : 0 < a 432 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 413) rfl t18 t414 ⟨22, rfl⟩ rfl gp29
private lemma w433 : 0 < a 433 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 419) rfl t13 t420 ⟨16, rfl⟩ rfl gp29
private lemma w434 : 0 < a 434 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 406) rfl t27 t407 ⟨60, rfl⟩ rfl gp79
private lemma w435 : 0 < a 435 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 387) rfl t47 t388 ⟨32, rfl⟩ rfl gp79
private lemma w436 : 0 < a 436 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 420) rfl t15 t421 ⟨70, rfl⟩ rfl gp79
private lemma w437 : 0 < a 437 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 431) rfl t5 t432 ⟨24, rfl⟩ rfl gp29
private lemma w438 : 0 < a 438 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 412) rfl t25 t413 ⟨58, rfl⟩ rfl gp79
private lemma w439 : 0 < a 439 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 396) rfl t42 t397 ⟨66, rfl⟩ rfl gp79
private lemma w440 : 0 < a 440 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 431) rfl t8 t432 ⟨24, rfl⟩ rfl gp29
private lemma w441 : 0 < a 441 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 419) rfl t21 t420 ⟨16, rfl⟩ rfl gp29
private lemma w442 : 0 < a 442 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 431) rfl t10 t432 ⟨24, rfl⟩ rfl gp29
private lemma w443 : 0 < a 443 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 437) rfl t5 t438 ⟨24, rfl⟩ rfl gp29
private lemma w444 : 0 < a 444 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 431) rfl t12 t432 ⟨24, rfl⟩ rfl gp29
private lemma w445 : 0 < a 445 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 420) rfl t24 t421 ⟨70, rfl⟩ rfl gp79
private lemma w446 : 0 < a 446 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 437) rfl t8 t438 ⟨24, rfl⟩ rfl gp29
private lemma w447 : 0 < a 447 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 432) rfl t14 t433 ⟨72, rfl⟩ rfl gp79
private lemma w448 : 0 < a 448 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 437) rfl t10 t438 ⟨24, rfl⟩ rfl gp29
private lemma w449 : 0 < a 449 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 443) rfl t5 t444 ⟨24, rfl⟩ rfl gp29
private lemma w450 : 0 < a 450 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 437) rfl t12 t438 ⟨24, rfl⟩ rfl gp29
private lemma w451 : 0 < a 451 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 432) rfl t18 t433 ⟨72, rfl⟩ rfl gp79
private lemma w452 : 0 < a 452 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 443) rfl t8 t444 ⟨24, rfl⟩ rfl gp29
private lemma w453 : 0 < a 453 := mk_P (Nat.zero_lt_succ 155) (Nat.zero_lt_succ 296) rfl t156 t297 ⟨30, rfl⟩ rfl gp79
private lemma w454 : 0 < a 454 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 443) rfl t10 t444 ⟨24, rfl⟩ rfl gp29
private lemma w455 : 0 < a 455 := mk_P (Nat.zero_lt_succ 58) (Nat.zero_lt_succ 395) rfl t59 t396 ⟨20, rfl⟩ rfl gp79
private lemma w456 : 0 < a 456 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 443) rfl t12 t444 ⟨24, rfl⟩ rfl gp29
private lemma w457 : 0 < a 457 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 412) rfl t44 t413 ⟨58, rfl⟩ rfl gp79
private lemma w458 : 0 < a 458 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 436) rfl t21 t437 ⟨66, rfl⟩ rfl gp79
private lemma w459 : 0 < a 459 := mk_P (Nat.zero_lt_succ 179) (Nat.zero_lt_succ 278) rfl t180 t279 ⟨30, rfl⟩ rfl gp79
private lemma w460 : 0 < a 460 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 456) rfl t3 t457 ⟨76, rfl⟩ rfl gp79
private lemma w461 : 0 < a 461 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 455) rfl t5 t456 ⟨24, rfl⟩ rfl gp29
private lemma w462 : 0 < a 462 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 419) rfl t42 t420 ⟨16, rfl⟩ rfl gp29
private lemma w463 : 0 < a 463 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 456) rfl t6 t457 ⟨76, rfl⟩ rfl gp79
private lemma w464 : 0 < a 464 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 455) rfl t8 t456 ⟨24, rfl⟩ rfl gp29
private lemma w465 : 0 < a 465 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 449) rfl t15 t450 ⟨20, rfl⟩ rfl gp29
private lemma w466 : 0 < a 466 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 455) rfl t10 t456 ⟨24, rfl⟩ rfl gp29
private lemma w467 : 0 < a 467 := mk_P (Nat.zero_lt_succ 104) (Nat.zero_lt_succ 361) rfl t105 t362 ⟨30, rfl⟩ rfl gp79
private lemma w468 : 0 < a 468 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 455) rfl t12 t456 ⟨24, rfl⟩ rfl gp29
private lemma w469 : 0 < a 469 := mk_P (Nat.zero_lt_succ 91) (Nat.zero_lt_succ 376) rfl t92 t377 ⟨56, rfl⟩ rfl gp101
private lemma w470 : 0 < a 470 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 449) rfl t20 t450 ⟨20, rfl⟩ rfl gp29
private lemma w471 : 0 < a 471 := mk_P (Nat.zero_lt_succ 92) (Nat.zero_lt_succ 377) rfl t93 t378 ⟨18, rfl⟩ rfl gp79
private lemma w472 : 0 < a 472 := mk_P (Nat.zero_lt_succ 163) (Nat.zero_lt_succ 307) rfl t164 t308 ⟨20, rfl⟩ rfl gp101
private lemma w473 : 0 < a 473 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 467) rfl t5 t468 ⟨24, rfl⟩ rfl gp29
private lemma w474 : 0 < a 474 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 449) rfl t24 t450 ⟨20, rfl⟩ rfl gp29
private lemma w475 : 0 < a 475 := mk_P (Nat.zero_lt_succ 103) (Nat.zero_lt_succ 370) rfl t104 t371 ⟨52, rfl⟩ rfl gp101
private lemma w476 : 0 < a 476 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 467) rfl t8 t468 ⟨24, rfl⟩ rfl gp29
private lemma w477 : 0 < a 477 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 473) rfl t3 t474 ⟨26, rfl⟩ rfl gp29
private lemma w478 : 0 < a 478 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 473) rfl t4 t474 ⟨26, rfl⟩ rfl gp29
private lemma w479 : 0 < a 479 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 436) rfl t42 t437 ⟨66, rfl⟩ rfl gp79
private lemma w480 : 0 < a 480 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 473) rfl t6 t474 ⟨26, rfl⟩ rfl gp29
private lemma w481 : 0 < a 481 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 426) rfl t54 t427 ⟨60, rfl⟩ rfl gp79
private lemma w482 : 0 < a 482 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 461) rfl t20 t462 ⟨20, rfl⟩ rfl gp29
private lemma w483 : 0 < a 483 := mk_P (Nat.zero_lt_succ 64) (Nat.zero_lt_succ 417) rfl t65 t418 ⟨30, rfl⟩ rfl gp79
private lemma w484 : 0 < a 484 := mk_P (Nat.zero_lt_succ 117) (Nat.zero_lt_succ 365) rfl t118 t366 ⟨20, rfl⟩ rfl gp79
private lemma w485 : 0 < a 485 := mk_P (Nat.zero_lt_succ 48) (Nat.zero_lt_succ 435) rfl t49 t436 ⟨36, rfl⟩ rfl gp79
private lemma w486 : 0 < a 486 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 461) rfl t24 t462 ⟨20, rfl⟩ rfl gp29
private lemma w487 : 0 < a 487 := mk_P (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 485) rfl t1 t486 ⟨27, rfl⟩ rfl gp29
private lemma w488 : 0 < a 488 := mk_P (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 485) rfl t2 t486 ⟨27, rfl⟩ rfl gp29
private lemma w489 : 0 < a 489 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 472) rfl t16 t473 ⟨70, rfl⟩ rfl gp79
private lemma w490 : 0 < a 490 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 480) rfl t9 t481 ⟨72, rfl⟩ rfl gp79
private lemma w491 : 0 < a 491 := mk_P (Nat.zero_lt_succ 67) (Nat.zero_lt_succ 422) rfl t68 t423 ⟨46, rfl⟩ rfl gp79
private lemma w492 : 0 < a 492 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 461) rfl t30 t462 ⟨20, rfl⟩ rfl gp29
private lemma w493 : 0 < a 493 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 472) rfl t20 t473 ⟨70, rfl⟩ rfl gp79
private lemma w494 : 0 < a 494 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 474) rfl t19 t475 ⟨60, rfl⟩ rfl gp79
private lemma w495 : 0 < a 495 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 480) rfl t14 t481 ⟨72, rfl⟩ rfl gp79
private lemma w496 : 0 < a 496 := mk_P (Nat.zero_lt_succ 153) (Nat.zero_lt_succ 341) rfl t154 t342 ⟨18, rfl⟩ rfl gp79
private lemma w497 : 0 < a 497 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 472) rfl t24 t473 ⟨70, rfl⟩ rfl gp79
private lemma w498 : 0 < a 498 := mk_P (Nat.zero_lt_succ 56) (Nat.zero_lt_succ 440) rfl t57 t441 ⟨42, rfl⟩ rfl gp79
private lemma w499 : 0 < a 499 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 480) rfl t18 t481 ⟨72, rfl⟩ rfl gp79
private lemma w500 : 0 < a 500 := mk_P (Nat.zero_lt_succ 121) (Nat.zero_lt_succ 377) rfl t122 t378 ⟨18, rfl⟩ rfl gp79
private lemma w501 : 0 < a 501 := mk_P (Nat.zero_lt_succ 86) (Nat.zero_lt_succ 413) rfl t87 t414 ⟨22, rfl⟩ rfl gp79
private lemma w502 : 0 < a 502 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 474) rfl t27 t475 ⟨60, rfl⟩ rfl gp79
private lemma w503 : 0 < a 503 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 472) rfl t30 t473 ⟨70, rfl⟩ rfl gp79
private lemma w504 : 0 < a 504 := mk_P (Nat.zero_lt_succ 62) (Nat.zero_lt_succ 440) rfl t63 t441 ⟨42, rfl⟩ rfl gp79
private lemma w505 : 0 < a 505 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 468) rfl t36 t469 ⟨66, rfl⟩ rfl gp79
private lemma w506 : 0 < a 506 := mk_P (Nat.zero_lt_succ 143) (Nat.zero_lt_succ 361) rfl t144 t362 ⟨30, rfl⟩ rfl gp79
private lemma w507 : 0 < a 507 := mk_P (Nat.zero_lt_succ 125) (Nat.zero_lt_succ 380) rfl t126 t381 ⟨42, rfl⟩ rfl gp79
private lemma w508 : 0 < a 508 := mk_P (Nat.zero_lt_succ 52) (Nat.zero_lt_succ 454) rfl t53 t455 ⟨48, rfl⟩ rfl gp101
private lemma w509 : 0 < a 509 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 503) rfl t5 t504 ⟨24, rfl⟩ rfl gp29
private lemma w510 : 0 < a 510 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 415) rfl t94 t416 ⟨32, rfl⟩ rfl gp79
private lemma w511 : 0 < a 511 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 468) rfl t42 t469 ⟨66, rfl⟩ rfl gp79
private lemma w512 : 0 < a 512 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 503) rfl t8 t504 ⟨24, rfl⟩ rfl gp29
private lemma w513 : 0 < a 513 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 496) rfl t16 t497 ⟨70, rfl⟩ rfl gp79
private lemma w514 : 0 < a 514 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 503) rfl t10 t504 ⟨24, rfl⟩ rfl gp29
private lemma w515 : 0 < a 515 := mk_P (Nat.zero_lt_succ 73) (Nat.zero_lt_succ 440) rfl t74 t441 ⟨42, rfl⟩ rfl gp79
private lemma w516 : 0 < a 516 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 503) rfl t12 t504 ⟨24, rfl⟩ rfl gp29
private lemma w517 : 0 < a 517 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 496) rfl t20 t497 ⟨70, rfl⟩ rfl gp79
private lemma w518 : 0 < a 518 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 510) rfl t7 t511 ⟨72, rfl⟩ rfl gp79
private lemma w519 : 0 < a 519 := mk_P (Nat.zero_lt_succ 80) (Nat.zero_lt_succ 437) rfl t81 t438 ⟨24, rfl⟩ rfl gp79
private lemma w520 : 0 < a 520 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 510) rfl t9 t511 ⟨72, rfl⟩ rfl gp79
private lemma w521 : 0 < a 521 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 496) rfl t24 t497 ⟨70, rfl⟩ rfl gp79
private lemma w522 : 0 < a 522 := mk_P (Nat.zero_lt_succ 85) (Nat.zero_lt_succ 435) rfl t86 t436 ⟨36, rfl⟩ rfl gp79
private lemma w523 : 0 < a 523 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 475) rfl t47 t476 ⟨32, rfl⟩ rfl gp79
private lemma w524 : 0 < a 524 := mk_P (Nat.zero_lt_succ 34) (Nat.zero_lt_succ 488) rfl t35 t489 ⟨54, rfl⟩ rfl gp79
private lemma w525 : 0 < a 525 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 510) rfl t14 t511 ⟨72, rfl⟩ rfl gp79
private lemma w526 : 0 < a 526 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 514) rfl t11 t515 ⟨68, rfl⟩ rfl gp79
private lemma w527 : 0 < a 527 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 496) rfl t30 t497 ⟨70, rfl⟩ rfl gp79
private lemma w528 : 0 < a 528 := mk_P (Nat.zero_lt_succ 38) (Nat.zero_lt_succ 488) rfl t39 t489 ⟨54, rfl⟩ rfl gp79
private lemma w529 : 0 < a 529 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 510) rfl t18 t511 ⟨72, rfl⟩ rfl gp79
private lemma w530 : 0 < a 530 := mk_P (Nat.zero_lt_succ 111) (Nat.zero_lt_succ 417) rfl t112 t418 ⟨30, rfl⟩ rfl gp79
private lemma w531 : 0 < a 531 := mk_P (Nat.zero_lt_succ 164) (Nat.zero_lt_succ 365) rfl t165 t366 ⟨20, rfl⟩ rfl gp101
private lemma w532 : 0 < a 532 := mk_P (Nat.zero_lt_succ 153) (Nat.zero_lt_succ 377) rfl t154 t378 ⟨18, rfl⟩ rfl gp79
private lemma w533 : 0 < a 533 := mk_P (Nat.zero_lt_succ 74) (Nat.zero_lt_succ 457) rfl t75 t458 ⟨38, rfl⟩ rfl gp79
private lemma w534 : 0 < a 534 := mk_P (Nat.zero_lt_succ 44) (Nat.zero_lt_succ 488) rfl t45 t489 ⟨54, rfl⟩ rfl gp79
private lemma w535 : 0 < a 535 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 472) rfl t62 t473 ⟨70, rfl⟩ rfl gp101
private lemma w536 : 0 < a 536 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 441) rfl t94 t442 ⟨32, rfl⟩ rfl gp79
private lemma w537 : 0 < a 537 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 514) rfl t22 t515 ⟨68, rfl⟩ rfl gp79
private lemma w538 : 0 < a 538 := mk_P (Nat.zero_lt_succ 103) (Nat.zero_lt_succ 433) rfl t104 t434 ⟨30, rfl⟩ rfl gp79
private lemma w539 : 0 < a 539 := mk_P (Nat.zero_lt_succ 104) (Nat.zero_lt_succ 433) rfl t105 t434 ⟨30, rfl⟩ rfl gp79
private lemma w540 : 0 < a 540 := mk_P (Nat.zero_lt_succ 81) (Nat.zero_lt_succ 457) rfl t82 t458 ⟨38, rfl⟩ rfl gp79
private lemma w541 : 0 < a 541 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 488) rfl t52 t489 ⟨54, rfl⟩ rfl gp79
private lemma w542 : 0 < a 542 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 447) rfl t94 t448 ⟨32, rfl⟩ rfl gp79
private lemma w543 : 0 < a 543 := mk_P (Nat.zero_lt_succ 48) (Nat.zero_lt_succ 493) rfl t49 t494 ⟨36, rfl⟩ rfl gp79
private lemma w544 : 0 < a 544 := mk_P (Nat.zero_lt_succ 151) (Nat.zero_lt_succ 391) rfl t152 t392 ⟨28, rfl⟩ rfl gp101
private lemma w545 : 0 < a 545 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 539) rfl t5 t540 ⟨24, rfl⟩ rfl gp29
private lemma w546 : 0 < a 546 := mk_P (Nat.zero_lt_succ 87) (Nat.zero_lt_succ 457) rfl t88 t458 ⟨38, rfl⟩ rfl gp79
private lemma w547 : 0 < a 547 := mk_P (Nat.zero_lt_succ 89) (Nat.zero_lt_succ 456) rfl t90 t457 ⟨76, rfl⟩ rfl gp101
private lemma w548 : 0 < a 548 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 539) rfl t8 t540 ⟨24, rfl⟩ rfl gp29
private lemma w549 : 0 < a 549 := mk_P (Nat.zero_lt_succ 80) (Nat.zero_lt_succ 467) rfl t81 t468 ⟨24, rfl⟩ rfl gp79
private lemma w550 : 0 < a 550 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 539) rfl t10 t540 ⟨24, rfl⟩ rfl gp29
private lemma w551 : 0 < a 551 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 545) rfl t5 t546 ⟨24, rfl⟩ rfl gp29
private lemma w552 : 0 < a 552 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 539) rfl t12 t540 ⟨24, rfl⟩ rfl gp29
private lemma w553 : 0 < a 553 := mk_P (Nat.zero_lt_succ 123) (Nat.zero_lt_succ 428) rfl t124 t429 ⟨40, rfl⟩ rfl gp101
private lemma w554 : 0 < a 554 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 545) rfl t8 t546 ⟨24, rfl⟩ rfl gp29
private lemma w555 : 0 < a 555 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 538) rfl t16 t539 ⟨70, rfl⟩ rfl gp79
private lemma w556 : 0 < a 556 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 545) rfl t10 t546 ⟨24, rfl⟩ rfl gp29
private lemma w557 : 0 < a 557 := mk_P (Nat.zero_lt_succ 60) (Nat.zero_lt_succ 495) rfl t61 t496 ⟨40, rfl⟩ rfl gp101
private lemma w558 : 0 < a 558 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 545) rfl t12 t546 ⟨24, rfl⟩ rfl gp29
private lemma w559 : 0 < a 559 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 544) rfl t14 t545 ⟨72, rfl⟩ rfl gp79
private lemma w560 : 0 < a 560 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 526) rfl t33 t527 ⟨80, rfl⟩ rfl gp101
private lemma w561 : 0 < a 561 := mk_P (Nat.zero_lt_succ 42) (Nat.zero_lt_succ 517) rfl t43 t518 ⟨36, rfl⟩ rfl gp79
private lemma w562 : 0 < a 562 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 542) rfl t19 t543 ⟨60, rfl⟩ rfl gp79
private lemma w563 : 0 < a 563 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 544) rfl t18 t545 ⟨72, rfl⟩ rfl gp79
private lemma w564 : 0 < a 564 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 530) rfl t33 t531 ⟨58, rfl⟩ rfl gp79
private lemma w565 : 0 < a 565 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 512) rfl t52 t513 ⟨54, rfl⟩ rfl gp79
private lemma w566 : 0 < a 566 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 532) rfl t33 t533 ⟨80, rfl⟩ rfl gp101
private lemma w567 : 0 < a 567 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 519) rfl t47 t520 ⟨32, rfl⟩ rfl gp79
private lemma w568 : 0 < a 568 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 548) rfl t19 t549 ⟨60, rfl⟩ rfl gp79
private lemma w569 : 0 < a 569 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 538) rfl t30 t539 ⟨70, rfl⟩ rfl gp79
private lemma w570 : 0 < a 570 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 542) rfl t27 t543 ⟨60, rfl⟩ rfl gp79
private lemma w571 : 0 < a 571 := mk_P (Nat.zero_lt_succ 62) (Nat.zero_lt_succ 507) rfl t63 t508 ⟨42, rfl⟩ rfl gp79
private lemma w572 : 0 < a 572 := mk_P (Nat.zero_lt_succ 209) (Nat.zero_lt_succ 361) rfl t210 t362 ⟨30, rfl⟩ rfl gp79
private lemma w573 : 0 < a 573 := mk_P (Nat.zero_lt_succ 83) (Nat.zero_lt_succ 488) rfl t84 t489 ⟨54, rfl⟩ rfl gp79
private lemma w574 : 0 < a 574 := mk_P (Nat.zero_lt_succ 139) (Nat.zero_lt_succ 433) rfl t140 t434 ⟨30, rfl⟩ rfl gp79
private lemma w575 : 0 < a 575 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 569) rfl t5 t570 ⟨24, rfl⟩ rfl gp29
private lemma w576 : 0 < a 576 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 548) rfl t27 t549 ⟨60, rfl⟩ rfl gp79
private lemma w577 : 0 < a 577 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 532) rfl t44 t533 ⟨80, rfl⟩ rfl gp101
private lemma w578 : 0 < a 578 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 569) rfl t8 t570 ⟨24, rfl⟩ rfl gp29
private lemma w579 : 0 < a 579 := mk_P (Nat.zero_lt_succ 89) (Nat.zero_lt_succ 488) rfl t90 t489 ⟨54, rfl⟩ rfl gp79
private lemma w580 : 0 < a 580 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 569) rfl t10 t570 ⟨24, rfl⟩ rfl gp29
private lemma w581 : 0 < a 581 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 542) rfl t38 t543 ⟨60, rfl⟩ rfl gp79
private lemma w582 : 0 < a 582 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 569) rfl t12 t570 ⟨24, rfl⟩ rfl gp29
private lemma w583 : 0 < a 583 := mk_P (Nat.zero_lt_succ 69) (Nat.zero_lt_succ 512) rfl t70 t513 ⟨54, rfl⟩ rfl gp79
private lemma w584 : 0 < a 584 := mk_P (Nat.zero_lt_succ 75) (Nat.zero_lt_succ 507) rfl t76 t508 ⟨42, rfl⟩ rfl gp79
private lemma w585 : 0 < a 585 := mk_P (Nat.zero_lt_succ 71) (Nat.zero_lt_succ 512) rfl t72 t513 ⟨54, rfl⟩ rfl gp79
private lemma w586 : 0 < a 586 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 554) rfl t31 t555 ⟨48, rfl⟩ rfl gp79
private lemma w587 : 0 < a 587 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 548) rfl t38 t549 ⟨60, rfl⟩ rfl gp79
private lemma w588 : 0 < a 588 := mk_P (Nat.zero_lt_succ 173) (Nat.zero_lt_succ 413) rfl t174 t414 ⟨22, rfl⟩ rfl gp79
private lemma w589 : 0 < a 589 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 576) rfl t12 t577 ⟨96, rfl⟩ rfl gp101
private lemma w590 : 0 < a 590 := mk_P (Nat.zero_lt_succ 131) (Nat.zero_lt_succ 457) rfl t132 t458 ⟨38, rfl⟩ rfl gp79
private lemma w591 : 0 < a 591 := mk_P (Nat.zero_lt_succ 77) (Nat.zero_lt_succ 512) rfl t78 t513 ⟨54, rfl⟩ rfl gp79
private lemma w592 : 0 < a 592 := mk_P (Nat.zero_lt_succ 97) (Nat.zero_lt_succ 493) rfl t98 t494 ⟨36, rfl⟩ rfl gp79
private lemma w593 : 0 < a 593 := mk_P (Nat.zero_lt_succ 33) (Nat.zero_lt_succ 558) rfl t34 t559 ⟨84, rfl⟩ rfl gp101
private lemma w594 : 0 < a 594 := mk_P (Nat.zero_lt_succ 161) (Nat.zero_lt_succ 431) rfl t162 t432 ⟨24, rfl⟩ rfl gp79
private lemma w595 : 0 < a 595 := mk_P (Nat.zero_lt_succ 72) (Nat.zero_lt_succ 521) rfl t73 t522 ⟨28, rfl⟩ rfl gp101
private lemma w596 : 0 < a 596 := mk_P (Nat.zero_lt_succ 159) (Nat.zero_lt_succ 435) rfl t160 t436 ⟨36, rfl⟩ rfl gp101
private lemma w597 : 0 < a 597 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 542) rfl t54 t543 ⟨60, rfl⟩ rfl gp79
private lemma w598 : 0 < a 598 := mk_P (Nat.zero_lt_succ 179) (Nat.zero_lt_succ 417) rfl t180 t418 ⟨30, rfl⟩ rfl gp79
private lemma w599 : 0 < a 599 := mk_P (Nat.zero_lt_succ 39) (Nat.zero_lt_succ 558) rfl t40 t559 ⟨84, rfl⟩ rfl gp101
private lemma w600 : 0 < a 600 := mk_P (Nat.zero_lt_succ 161) (Nat.zero_lt_succ 437) rfl t162 t438 ⟨24, rfl⟩ rfl gp79
private lemma w601 : 0 < a 601 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 538) rfl t62 t539 ⟨70, rfl⟩ rfl gp101
private lemma w602 : 0 < a 602 := mk_P (Nat.zero_lt_succ 34) (Nat.zero_lt_succ 566) rfl t35 t567 ⟨54, rfl⟩ rfl gp79
private lemma w603 : 0 < a 603 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 548) rfl t54 t549 ⟨60, rfl⟩ rfl gp79
private lemma w604 : 0 < a 604 := mk_P (Nat.zero_lt_succ 85) (Nat.zero_lt_succ 517) rfl t86 t518 ⟨36, rfl⟩ rfl gp79
private lemma w605 : 0 < a 605 := mk_P (Nat.zero_lt_succ 50) (Nat.zero_lt_succ 553) rfl t51 t554 ⟨46, rfl⟩ rfl gp79
private lemma w606 : 0 < a 606 := mk_P (Nat.zero_lt_succ 38) (Nat.zero_lt_succ 566) rfl t39 t567 ⟨54, rfl⟩ rfl gp79
private lemma w607 : 0 < a 607 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 559) rfl t47 t560 ⟨32, rfl⟩ rfl gp79
private lemma w608 : 0 < a 608 := mk_P (Nat.zero_lt_succ 149) (Nat.zero_lt_succ 457) rfl t150 t458 ⟨38, rfl⟩ rfl gp79
private lemma w609 : 0 < a 609 := mk_P (Nat.zero_lt_succ 203) (Nat.zero_lt_succ 404) rfl t204 t405 ⟨36, rfl⟩ rfl gp101
private lemma w610 : 0 < a 610 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 596) rfl t13 t597 ⟨66, rfl⟩ rfl gp79
private lemma w611 : 0 < a 611 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 588) rfl t22 t589 ⟨90, rfl⟩ rfl gp101
private lemma w612 : 0 < a 612 := mk_P (Nat.zero_lt_succ 44) (Nat.zero_lt_succ 566) rfl t45 t567 ⟨54, rfl⟩ rfl gp79
private lemma w613 : 0 < a 613 := mk_P (Nat.zero_lt_succ 90) (Nat.zero_lt_succ 521) rfl t91 t522 ⟨28, rfl⟩ rfl gp101
private lemma w614 : 0 < a 614 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 519) rfl t94 t520 ⟨32, rfl⟩ rfl gp79
private lemma w615 : 0 < a 615 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 583) rfl t31 t584 ⟨48, rfl⟩ rfl gp79
private lemma w616 : 0 < a 616 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 602) rfl t13 t603 ⟨66, rfl⟩ rfl gp79
private lemma w617 : 0 < a 617 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 554) rfl t62 t555 ⟨48, rfl⟩ rfl gp79
private lemma w618 : 0 < a 618 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 596) rfl t21 t597 ⟨66, rfl⟩ rfl gp79
private lemma w619 : 0 < a 619 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 566) rfl t52 t567 ⟨54, rfl⟩ rfl gp79
private lemma w620 : 0 < a 620 := mk_P (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 555) rfl t64 t556 ⟨46, rfl⟩ rfl gp79
private lemma w621 : 0 < a 621 := mk_P (Nat.zero_lt_succ 80) (Nat.zero_lt_succ 539) rfl t81 t540 ⟨24, rfl⟩ rfl gp79
private lemma w622 : 0 < a 622 := mk_P (Nat.zero_lt_succ 67) (Nat.zero_lt_succ 553) rfl t68 t554 ⟨46, rfl⟩ rfl gp79
private lemma w623 : 0 < a 623 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 596) rfl t26 t597 ⟨66, rfl⟩ rfl gp79
private lemma w624 : 0 < a 624 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 602) rfl t21 t603 ⟨66, rfl⟩ rfl gp79
private lemma w625 : 0 < a 625 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 596) rfl t28 t597 ⟨66, rfl⟩ rfl gp79
private lemma w626 : 0 < a 626 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 610) rfl t15 t611 ⟨92, rfl⟩ rfl gp101
private lemma w627 : 0 < a 627 := mk_P (Nat.zero_lt_succ 80) (Nat.zero_lt_succ 545) rfl t81 t546 ⟨24, rfl⟩ rfl gp79
private lemma w628 : 0 < a 628 := mk_P (Nat.zero_lt_succ 209) (Nat.zero_lt_succ 417) rfl t210 t418 ⟨30, rfl⟩ rfl gp79
private lemma w629 : 0 < a 629 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 602) rfl t26 t603 ⟨66, rfl⟩ rfl gp79
private lemma w630 : 0 < a 630 := mk_P (Nat.zero_lt_succ 97) (Nat.zero_lt_succ 531) rfl t98 t532 ⟨36, rfl⟩ rfl gp79
private lemma w631 : 0 < a 631 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 602) rfl t28 t603 ⟨66, rfl⟩ rfl gp79
private lemma w632 : 0 < a 632 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 608) rfl t23 t609 ⟨56, rfl⟩ rfl gp79
private lemma w633 : 0 < a 633 := mk_P (Nat.zero_lt_succ 28) (Nat.zero_lt_succ 603) rfl t29 t604 ⟨50, rfl⟩ rfl gp79
private lemma w634 : 0 < a 634 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 620) rfl t13 t621 ⟨66, rfl⟩ rfl gp79
private lemma w635 : 0 < a 635 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 629) rfl t5 t630 ⟨24, rfl⟩ rfl gp29
private lemma w636 : 0 < a 636 := mk_P (Nat.zero_lt_succ 79) (Nat.zero_lt_succ 555) rfl t80 t556 ⟨46, rfl⟩ rfl gp79
private lemma w637 : 0 < a 637 := mk_P (Nat.zero_lt_succ 69) (Nat.zero_lt_succ 566) rfl t70 t567 ⟨54, rfl⟩ rfl gp79
private lemma w638 : 0 < a 638 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 629) rfl t8 t630 ⟨24, rfl⟩ rfl gp29
private lemma w639 : 0 < a 639 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 607) rfl t31 t608 ⟨48, rfl⟩ rfl gp79
private lemma w640 : 0 < a 640 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 629) rfl t10 t630 ⟨24, rfl⟩ rfl gp29
private lemma w641 : 0 < a 641 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 628) rfl t12 t629 ⟨96, rfl⟩ rfl gp101
private lemma w642 : 0 < a 642 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 629) rfl t12 t630 ⟨24, rfl⟩ rfl gp29
private lemma w643 : 0 < a 643 := mk_P (Nat.zero_lt_succ 99) (Nat.zero_lt_succ 542) rfl t100 t543 ⟨60, rfl⟩ rfl gp101
private lemma w644 : 0 < a 644 := mk_P (Nat.zero_lt_succ 209) (Nat.zero_lt_succ 433) rfl t210 t434 ⟨30, rfl⟩ rfl gp79
private lemma w645 : 0 < a 645 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 602) rfl t42 t603 ⟨66, rfl⟩ rfl gp79
private lemma w646 : 0 < a 646 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 626) rfl t19 t627 ⟨60, rfl⟩ rfl gp79
private lemma w647 : 0 < a 647 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 620) rfl t26 t621 ⟨66, rfl⟩ rfl gp79
private lemma w648 : 0 < a 648 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 632) rfl t15 t633 ⟨70, rfl⟩ rfl gp79
private lemma w649 : 0 < a 649 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 632) rfl t16 t633 ⟨70, rfl⟩ rfl gp79
private lemma w650 : 0 < a 650 := mk_P (Nat.zero_lt_succ 95) (Nat.zero_lt_succ 553) rfl t96 t554 ⟨46, rfl⟩ rfl gp79
private lemma w651 : 0 < a 651 := mk_P (Nat.zero_lt_succ 80) (Nat.zero_lt_succ 569) rfl t81 t570 ⟨24, rfl⟩ rfl gp79
private lemma w652 : 0 < a 652 := mk_P (Nat.zero_lt_succ 95) (Nat.zero_lt_succ 555) rfl t96 t556 ⟨46, rfl⟩ rfl gp79
private lemma w653 : 0 < a 653 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 632) rfl t20 t633 ⟨70, rfl⟩ rfl gp79
private lemma w654 : 0 < a 654 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 638) rfl t15 t639 ⟨70, rfl⟩ rfl gp79
private lemma w655 : 0 < a 655 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 638) rfl t16 t639 ⟨70, rfl⟩ rfl gp79
private lemma w656 : 0 < a 656 := mk_P (Nat.zero_lt_succ 101) (Nat.zero_lt_succ 553) rfl t102 t554 ⟨46, rfl⟩ rfl gp79
private lemma w657 : 0 < a 657 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 632) rfl t24 t633 ⟨70, rfl⟩ rfl gp79
private lemma w658 : 0 < a 658 := mk_P (Nat.zero_lt_succ 101) (Nat.zero_lt_succ 555) rfl t102 t556 ⟨46, rfl⟩ rfl gp79
private lemma w659 : 0 < a 659 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 638) rfl t20 t639 ⟨70, rfl⟩ rfl gp79
private lemma w660 : 0 < a 660 := mk_P (Nat.zero_lt_succ 127) (Nat.zero_lt_succ 531) rfl t128 t532 ⟨36, rfl⟩ rfl gp101
private lemma w661 : 0 < a 661 := mk_P (Nat.zero_lt_succ 52) (Nat.zero_lt_succ 607) rfl t53 t608 ⟨48, rfl⟩ rfl gp101
private lemma w662 : 0 < a 662 := mk_P (Nat.zero_lt_succ 57) (Nat.zero_lt_succ 603) rfl t58 t604 ⟨50, rfl⟩ rfl gp79
private lemma w663 : 0 < a 663 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 638) rfl t24 t639 ⟨70, rfl⟩ rfl gp79
private lemma w664 : 0 < a 664 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 656) rfl t7 t657 ⟨72, rfl⟩ rfl gp79
private lemma w665 : 0 < a 665 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 626) rfl t38 t627 ⟨60, rfl⟩ rfl gp79
private lemma w666 : 0 < a 666 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 656) rfl t9 t657 ⟨72, rfl⟩ rfl gp79
private lemma w667 : 0 < a 667 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 634) rfl t32 t635 ⟨84, rfl⟩ rfl gp101
private lemma w668 : 0 < a 668 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 644) rfl t23 t645 ⟨56, rfl⟩ rfl gp79
private lemma w669 : 0 < a 669 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 638) rfl t30 t639 ⟨70, rfl⟩ rfl gp79
private lemma w670 : 0 < a 670 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 650) rfl t19 t651 ⟨60, rfl⟩ rfl gp79
private lemma w671 : 0 < a 671 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 656) rfl t14 t657 ⟨72, rfl⟩ rfl gp79
private lemma w672 : 0 < a 672 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 664) rfl t7 t665 ⟨72, rfl⟩ rfl gp79
private lemma w673 : 0 < a 673 := mk_P (Nat.zero_lt_succ 98) (Nat.zero_lt_succ 573) rfl t99 t574 ⟨40, rfl⟩ rfl gp101
private lemma w674 : 0 < a 674 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 668) rfl t5 t669 ⟨74, rfl⟩ rfl gp79
private lemma w675 : 0 < a 675 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 656) rfl t18 t657 ⟨72, rfl⟩ rfl gp79
private lemma w676 : 0 < a 676 := mk_P (Nat.zero_lt_succ 73) (Nat.zero_lt_succ 601) rfl t74 t602 ⟨42, rfl⟩ rfl gp79
private lemma w677 : 0 < a 677 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 668) rfl t8 t669 ⟨74, rfl⟩ rfl gp79
private lemma w678 : 0 < a 678 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 650) rfl t27 t651 ⟨60, rfl⟩ rfl gp79
private lemma w679 : 0 < a 679 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 668) rfl t10 t669 ⟨74, rfl⟩ rfl gp79
private lemma w680 : 0 < a 680 := mk_P (Nat.zero_lt_succ 189) (Nat.zero_lt_succ 489) rfl t190 t490 ⟨28, rfl⟩ rfl gp101
private lemma w681 : 0 < a 681 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 668) rfl t12 t669 ⟨74, rfl⟩ rfl gp79
private lemma w682 : 0 < a 682 := mk_P (Nat.zero_lt_succ 54) (Nat.zero_lt_succ 626) rfl t55 t627 ⟨60, rfl⟩ rfl gp101
private lemma w683 : 0 < a 683 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 664) rfl t18 t665 ⟨72, rfl⟩ rfl gp79
private lemma w684 : 0 < a 684 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 678) rfl t5 t679 ⟨96, rfl⟩ rfl gp101
private lemma w685 : 0 < a 685 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 636) rfl t48 t637 ⟨84, rfl⟩ rfl gp101
private lemma w686 : 0 < a 686 := mk_P (Nat.zero_lt_succ 28) (Nat.zero_lt_succ 656) rfl t29 t657 ⟨72, rfl⟩ rfl gp101
private lemma w687 : 0 < a 687 := mk_P (Nat.zero_lt_succ 34) (Nat.zero_lt_succ 651) rfl t35 t652 ⟨54, rfl⟩ rfl gp79
private lemma w688 : 0 < a 688 := mk_P (Nat.zero_lt_succ 129) (Nat.zero_lt_succ 557) rfl t130 t558 ⟨30, rfl⟩ rfl gp79
private lemma w689 : 0 < a 689 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 650) rfl t38 t651 ⟨60, rfl⟩ rfl gp79
private lemma w690 : 0 < a 690 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 686) rfl t3 t687 ⟨76, rfl⟩ rfl gp79
private lemma w691 : 0 < a 691 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 686) rfl t4 t687 ⟨76, rfl⟩ rfl gp79
private lemma w692 : 0 < a 692 := mk_P (Nat.zero_lt_succ 40) (Nat.zero_lt_succ 650) rfl t41 t651 ⟨60, rfl⟩ rfl gp101
private lemma w693 : 0 < a 693 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 686) rfl t6 t687 ⟨76, rfl⟩ rfl gp79
private lemma w694 : 0 < a 694 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 674) rfl t19 t675 ⟨60, rfl⟩ rfl gp79
private lemma w695 : 0 < a 695 := mk_P (Nat.zero_lt_succ 59) (Nat.zero_lt_succ 634) rfl t60 t635 ⟨84, rfl⟩ rfl gp101
private lemma w696 : 0 < a 696 := mk_P (Nat.zero_lt_succ 121) (Nat.zero_lt_succ 573) rfl t122 t574 ⟨40, rfl⟩ rfl gp101
private lemma w697 : 0 < a 697 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 673) rfl t23 t674 ⟨56, rfl⟩ rfl gp79
private lemma w698 : 0 < a 698 := mk_P (Nat.zero_lt_succ 103) (Nat.zero_lt_succ 593) rfl t104 t594 ⟨30, rfl⟩ rfl gp79
private lemma w699 : 0 < a 699 := mk_P (Nat.zero_lt_succ 104) (Nat.zero_lt_succ 593) rfl t105 t594 ⟨30, rfl⟩ rfl gp79
private lemma w700 : 0 < a 700 := mk_P (Nat.zero_lt_succ 36) (Nat.zero_lt_succ 662) rfl t37 t663 ⟨64, rfl⟩ rfl gp101
private lemma w701 : 0 < a 701 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 638) rfl t62 t639 ⟨70, rfl⟩ rfl gp101
private lemma w702 : 0 < a 702 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 674) rfl t27 t675 ⟨60, rfl⟩ rfl gp79
private lemma w703 : 0 < a 703 := mk_P (Nat.zero_lt_succ 48) (Nat.zero_lt_succ 653) rfl t49 t654 ⟨36, rfl⟩ rfl gp79
private lemma w704 : 0 < a 704 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 651) rfl t52 t652 ⟨54, rfl⟩ rfl gp79
private lemma w705 : 0 < a 705 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 650) rfl t54 t651 ⟨60, rfl⟩ rfl gp79
private lemma w706 : 0 < a 706 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 611) rfl t94 t612 ⟨32, rfl⟩ rfl gp79
private lemma w707 : 0 < a 707 := mk_P (Nat.zero_lt_succ 67) (Nat.zero_lt_succ 638) rfl t68 t639 ⟨70, rfl⟩ rfl gp103
private lemma w708 : 0 < a 708 := mk_P (Nat.zero_lt_succ 55) (Nat.zero_lt_succ 651) rfl t56 t652 ⟨54, rfl⟩ rfl gp79
private lemma w709 : 0 < a 709 := mk_P (Nat.zero_lt_succ 42) (Nat.zero_lt_succ 665) rfl t43 t666 ⟨36, rfl⟩ rfl gp79
private lemma w710 : 0 < a 710 := mk_P (Nat.zero_lt_succ 91) (Nat.zero_lt_succ 617) rfl t92 t618 ⟨34, rfl⟩ rfl gp79
private lemma w711 : 0 < a 711 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 687) rfl t23 t688 ⟨56, rfl⟩ rfl gp79
private lemma w712 : 0 < a 712 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 692) rfl t19 t693 ⟨60, rfl⟩ rfl gp79
private lemma w713 : 0 < a 713 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 674) rfl t38 t675 ⟨60, rfl⟩ rfl gp79
private lemma w714 : 0 < a 714 := mk_P (Nat.zero_lt_succ 155) (Nat.zero_lt_succ 557) rfl t156 t558 ⟨30, rfl⟩ rfl gp79
private lemma w715 : 0 < a 715 := mk_P (Nat.zero_lt_succ 48) (Nat.zero_lt_succ 665) rfl t49 t666 ⟨36, rfl⟩ rfl gp79
private lemma w716 : 0 < a 716 := mk_P (Nat.zero_lt_succ 113) (Nat.zero_lt_succ 601) rfl t114 t602 ⟨42, rfl⟩ rfl gp79
private lemma w717 : 0 < a 717 := mk_P (Nat.zero_lt_succ 209) (Nat.zero_lt_succ 506) rfl t210 t507 ⟨52, rfl⟩ rfl gp101
private lemma w718 : 0 < a 718 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 623) rfl t94 t624 ⟨32, rfl⟩ rfl gp79
private lemma w719 : 0 < a 719 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 671) rfl t47 t672 ⟨32, rfl⟩ rfl gp79
private lemma w720 : 0 < a 720 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 692) rfl t27 t693 ⟨60, rfl⟩ rfl gp79
private lemma w721 : 0 < a 721 := mk_P (Nat.zero_lt_succ 125) (Nat.zero_lt_succ 594) rfl t126 t595 ⟨64, rfl⟩ rfl gp101
private lemma w722 : 0 < a 722 := mk_P (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 657) rfl t64 t658 ⟨46, rfl⟩ rfl gp79
private lemma w723 : 0 < a 723 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 697) rfl t25 t698 ⟨58, rfl⟩ rfl gp79
private lemma w724 : 0 < a 724 := mk_P (Nat.zero_lt_succ 71) (Nat.zero_lt_succ 651) rfl t72 t652 ⟨54, rfl⟩ rfl gp79
private lemma w725 : 0 < a 725 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 694) rfl t30 t695 ⟨92, rfl⟩ rfl gp101
private lemma w726 : 0 < a 726 := mk_P (Nat.zero_lt_succ 67) (Nat.zero_lt_succ 657) rfl t68 t658 ⟨46, rfl⟩ rfl gp79
private lemma w727 : 0 < a 727 := mk_P (Nat.zero_lt_succ 42) (Nat.zero_lt_succ 683) rfl t43 t684 ⟨36, rfl⟩ rfl gp79
private lemma w728 : 0 < a 728 := mk_P (Nat.zero_lt_succ 125) (Nat.zero_lt_succ 601) rfl t126 t602 ⟨42, rfl⟩ rfl gp79
private lemma w729 : 0 < a 729 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 674) rfl t54 t675 ⟨60, rfl⟩ rfl gp79
private lemma w730 : 0 < a 730 := mk_P (Nat.zero_lt_succ 77) (Nat.zero_lt_succ 651) rfl t78 t652 ⟨54, rfl⟩ rfl gp79
private lemma w731 : 0 < a 731 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 697) rfl t33 t698 ⟨58, rfl⟩ rfl gp79
private lemma w732 : 0 < a 732 := mk_P (Nat.zero_lt_succ 161) (Nat.zero_lt_succ 569) rfl t162 t570 ⟨24, rfl⟩ rfl gp79
private lemma w733 : 0 < a 733 := mk_P (Nat.zero_lt_succ 48) (Nat.zero_lt_succ 683) rfl t49 t684 ⟨36, rfl⟩ rfl gp79
private lemma w734 : 0 < a 734 := mk_P (Nat.zero_lt_succ 45) (Nat.zero_lt_succ 687) rfl t46 t688 ⟨56, rfl⟩ rfl gp79
private lemma w735 : 0 < a 735 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 687) rfl t47 t688 ⟨56, rfl⟩ rfl gp103
private lemma w736 : 0 < a 736 := mk_P (Nat.zero_lt_succ 83) (Nat.zero_lt_succ 651) rfl t84 t652 ⟨54, rfl⟩ rfl gp79
private lemma w737 : 0 < a 737 := mk_P (Nat.zero_lt_succ 73) (Nat.zero_lt_succ 662) rfl t74 t663 ⟨64, rfl⟩ rfl gp101
private lemma w738 : 0 < a 738 := mk_P (Nat.zero_lt_succ 79) (Nat.zero_lt_succ 657) rfl t80 t658 ⟨46, rfl⟩ rfl gp79
private lemma w739 : 0 < a 739 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 686) rfl t52 t687 ⟨76, rfl⟩ rfl gp101
private lemma w740 : 0 < a 740 := mk_P (Nat.zero_lt_succ 57) (Nat.zero_lt_succ 681) rfl t58 t682 ⟨50, rfl⟩ rfl gp79
private lemma w741 : 0 < a 741 := mk_P (Nat.zero_lt_succ 42) (Nat.zero_lt_succ 697) rfl t43 t698 ⟨58, rfl⟩ rfl gp101
private lemma w742 : 0 < a 742 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 697) rfl t44 t698 ⟨58, rfl⟩ rfl gp79
private lemma w743 : 0 < a 743 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 723) rfl t19 t724 ⟨60, rfl⟩ rfl gp79
private lemma w744 : 0 < a 744 := mk_P (Nat.zero_lt_succ 111) (Nat.zero_lt_succ 631) rfl t112 t632 ⟨52, rfl⟩ rfl gp101
private lemma w745 : 0 < a 745 := mk_P (Nat.zero_lt_succ 42) (Nat.zero_lt_succ 701) rfl t43 t702 ⟨36, rfl⟩ rfl gp79
private lemma w746 : 0 < a 746 := mk_P (Nat.zero_lt_succ 97) (Nat.zero_lt_succ 647) rfl t98 t648 ⟨36, rfl⟩ rfl gp79
private lemma w747 : 0 < a 747 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 692) rfl t54 t693 ⟨60, rfl⟩ rfl gp79
private lemma w748 : 0 < a 748 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 740) rfl t7 t741 ⟨72, rfl⟩ rfl gp79
private lemma w749 : 0 < a 749 := mk_P (Nat.zero_lt_succ 98) (Nat.zero_lt_succ 649) rfl t99 t650 ⟨40, rfl⟩ rfl gp101
private lemma w750 : 0 < a 750 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 740) rfl t9 t741 ⟨72, rfl⟩ rfl gp79
private lemma w751 : 0 < a 751 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 723) rfl t27 t724 ⟨60, rfl⟩ rfl gp79
private lemma w752 : 0 < a 752 := mk_P (Nat.zero_lt_succ 85) (Nat.zero_lt_succ 665) rfl t86 t666 ⟨36, rfl⟩ rfl gp79
private lemma w753 : 0 < a 753 := mk_P (Nat.zero_lt_succ 119) (Nat.zero_lt_succ 632) rfl t120 t633 ⟨70, rfl⟩ rfl gp103
private lemma w754 : 0 < a 754 := mk_P (Nat.zero_lt_succ 95) (Nat.zero_lt_succ 657) rfl t96 t658 ⟨46, rfl⟩ rfl gp79
private lemma w755 : 0 < a 755 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 740) rfl t14 t741 ⟨72, rfl⟩ rfl gp79
private lemma w756 : 0 < a 756 := mk_P (Nat.zero_lt_succ 137) (Nat.zero_lt_succ 617) rfl t138 t618 ⟨34, rfl⟩ rfl gp79
private lemma w757 : 0 < a 757 := mk_P (Nat.zero_lt_succ 45) (Nat.zero_lt_succ 710) rfl t46 t711 ⟨78, rfl⟩ rfl gp101
private lemma w758 : 0 < a 758 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 734) rfl t23 t735 ⟨56, rfl⟩ rfl gp79
private lemma w759 : 0 < a 759 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 740) rfl t18 t741 ⟨72, rfl⟩ rfl gp79
private lemma w760 : 0 < a 760 := mk_P (Nat.zero_lt_succ 101) (Nat.zero_lt_succ 657) rfl t102 t658 ⟨46, rfl⟩ rfl gp79
private lemma w761 : 0 < a 761 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 729) rfl t31 t730 ⟨48, rfl⟩ rfl gp79
private lemma w762 : 0 < a 762 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 723) rfl t38 t724 ⟨60, rfl⟩ rfl gp79
private lemma w763 : 0 < a 763 := mk_P (Nat.zero_lt_succ 16) (Nat.zero_lt_succ 745) rfl t17 t746 ⟨62, rfl⟩ rfl gp79
private lemma w764 : 0 < a 764 := mk_P (Nat.zero_lt_succ 65) (Nat.zero_lt_succ 697) rfl t66 t698 ⟨58, rfl⟩ rfl gp79
private lemma w765 : 0 < a 765 := mk_P (Nat.zero_lt_succ 40) (Nat.zero_lt_succ 723) rfl t41 t724 ⟨60, rfl⟩ rfl gp101
private lemma w766 : 0 < a 766 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 671) rfl t94 t672 ⟨32, rfl⟩ rfl gp79
private lemma w767 : 0 < a 767 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 719) rfl t47 t720 ⟨32, rfl⟩ rfl gp79
private lemma w768 : 0 < a 768 := mk_P (Nat.zero_lt_succ 209) (Nat.zero_lt_succ 557) rfl t210 t558 ⟨30, rfl⟩ rfl gp79
private lemma w769 : 0 < a 769 := mk_P (Nat.zero_lt_succ 84) (Nat.zero_lt_succ 683) rfl t85 t684 ⟨36, rfl⟩ rfl gp101
private lemma w770 : 0 < a 770 := mk_P (Nat.zero_lt_succ 85) (Nat.zero_lt_succ 683) rfl t86 t684 ⟨36, rfl⟩ rfl gp79
private lemma w771 : 0 < a 771 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 739) rfl t31 t740 ⟨48, rfl⟩ rfl gp79
private lemma w772 : 0 < a 772 := mk_P (Nat.zero_lt_succ 121) (Nat.zero_lt_succ 649) rfl t122 t650 ⟨40, rfl⟩ rfl gp101
private lemma w773 : 0 < a 773 := mk_P (Nat.zero_lt_succ 49) (Nat.zero_lt_succ 722) rfl t50 t723 ⟨80, rfl⟩ rfl gp101
private lemma w774 : 0 < a 774 := mk_P (Nat.zero_lt_succ 179) (Nat.zero_lt_succ 593) rfl t180 t594 ⟨30, rfl⟩ rfl gp79
private lemma w775 : 0 < a 775 := mk_P (Nat.zero_lt_succ 81) (Nat.zero_lt_succ 692) rfl t82 t693 ⟨60, rfl⟩ rfl gp101
private lemma w776 : 0 < a 776 := mk_P (Nat.zero_lt_succ 127) (Nat.zero_lt_succ 647) rfl t128 t648 ⟨36, rfl⟩ rfl gp101
private lemma w777 : 0 < a 777 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 753) rfl t23 t754 ⟨56, rfl⟩ rfl gp79
private lemma w778 : 0 < a 778 := mk_P (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 745) rfl t32 t746 ⟨62, rfl⟩ rfl gp79
private lemma w779 : 0 < a 779 := mk_P (Nat.zero_lt_succ 54) (Nat.zero_lt_succ 723) rfl t55 t724 ⟨60, rfl⟩ rfl gp101
private lemma w780 : 0 < a 780 := mk_P (Nat.zero_lt_succ 33) (Nat.zero_lt_succ 745) rfl t34 t746 ⟨62, rfl⟩ rfl gp79
private lemma w781 : 0 < a 781 := mk_P (Nat.zero_lt_succ 45) (Nat.zero_lt_succ 734) rfl t46 t735 ⟨56, rfl⟩ rfl gp79
private lemma w782 : 0 < a 782 := mk_P (Nat.zero_lt_succ 97) (Nat.zero_lt_succ 683) rfl t98 t684 ⟨36, rfl⟩ rfl gp79
private lemma w783 : 0 < a 783 := mk_P (Nat.zero_lt_succ 52) (Nat.zero_lt_succ 729) rfl t53 t730 ⟨48, rfl⟩ rfl gp101
private lemma w784 : 0 < a 784 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 776) rfl t7 t777 ⟨72, rfl⟩ rfl gp79
private lemma w785 : 0 < a 785 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 746) rfl t38 t747 ⟨82, rfl⟩ rfl gp101
private lemma w786 : 0 < a 786 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 776) rfl t9 t777 ⟨72, rfl⟩ rfl gp79
private lemma w787 : 0 < a 787 := mk_P (Nat.zero_lt_succ 84) (Nat.zero_lt_succ 701) rfl t85 t702 ⟨36, rfl⟩ rfl gp101
private lemma w788 : 0 < a 788 := mk_P (Nat.zero_lt_succ 85) (Nat.zero_lt_succ 701) rfl t86 t702 ⟨36, rfl⟩ rfl gp79
private lemma w789 : 0 < a 789 := mk_P (Nat.zero_lt_succ 65) (Nat.zero_lt_succ 722) rfl t66 t723 ⟨80, rfl⟩ rfl gp101
private lemma w790 : 0 < a 790 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 727) rfl t62 t728 ⟨48, rfl⟩ rfl gp79
private lemma w791 : 0 < a 791 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 776) rfl t14 t777 ⟨72, rfl⟩ rfl gp79
private lemma w792 : 0 < a 792 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 729) rfl t62 t730 ⟨48, rfl⟩ rfl gp79
private lemma w793 : 0 < a 793 := mk_P (Nat.zero_lt_succ 52) (Nat.zero_lt_succ 739) rfl t53 t740 ⟨48, rfl⟩ rfl gp101
private lemma w794 : 0 < a 794 := mk_P (Nat.zero_lt_succ 47) (Nat.zero_lt_succ 745) rfl t48 t746 ⟨62, rfl⟩ rfl gp79
private lemma w795 : 0 < a 795 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 776) rfl t18 t777 ⟨72, rfl⟩ rfl gp79
private lemma w796 : 0 < a 796 := mk_P (Nat.zero_lt_succ 97) (Nat.zero_lt_succ 697) rfl t98 t698 ⟨58, rfl⟩ rfl gp101
private lemma w797 : 0 < a 797 := mk_P (Nat.zero_lt_succ 49) (Nat.zero_lt_succ 746) rfl t50 t747 ⟨82, rfl⟩ rfl gp103
private lemma w798 : 0 < a 798 := mk_P (Nat.zero_lt_succ 56) (Nat.zero_lt_succ 740) rfl t57 t741 ⟨72, rfl⟩ rfl gp109
private lemma w799 : 0 < a 799 := mk_P (Nat.zero_lt_succ 36) (Nat.zero_lt_succ 761) rfl t37 t762 ⟨42, rfl⟩ rfl gp79
private lemma w800 : 0 < a 800 := mk_P (Nat.zero_lt_succ 45) (Nat.zero_lt_succ 753) rfl t46 t754 ⟨56, rfl⟩ rfl gp79
private lemma w801 : 0 < a 801 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 746) rfl t54 t747 ⟨82, rfl⟩ rfl gp101
private lemma w802 : 0 < a 802 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 739) rfl t62 t740 ⟨48, rfl⟩ rfl gp79
private lemma w803 : 0 < a 803 := mk_P (Nat.zero_lt_succ 109) (Nat.zero_lt_succ 692) rfl t110 t693 ⟨60, rfl⟩ rfl gp101
private lemma w804 : 0 < a 804 := mk_P (Nat.zero_lt_succ 209) (Nat.zero_lt_succ 593) rfl t210 t594 ⟨30, rfl⟩ rfl gp79
private lemma w805 : 0 < a 805 := mk_P (Nat.zero_lt_succ 48) (Nat.zero_lt_succ 755) rfl t49 t756 ⟨36, rfl⟩ rfl gp79
private lemma w806 : 0 < a 806 := mk_P (Nat.zero_lt_succ 59) (Nat.zero_lt_succ 745) rfl t60 t746 ⟨62, rfl⟩ rfl gp79
private lemma w807 : 0 < a 807 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 793) rfl t13 t794 ⟨66, rfl⟩ rfl gp79
private lemma w808 : 0 < a 808 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 713) rfl t94 t714 ⟨32, rfl⟩ rfl gp79
private lemma w809 : 0 < a 809 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 795) rfl t13 t796 ⟨66, rfl⟩ rfl gp79
private lemma w810 : 0 < a 810 := mk_P (Nat.zero_lt_succ 221) (Nat.zero_lt_succ 587) rfl t222 t588 ⟨28, rfl⟩ rfl gp101
private lemma w811 : 0 < a 811 := mk_P (Nat.zero_lt_succ 36) (Nat.zero_lt_succ 773) rfl t37 t774 ⟨42, rfl⟩ rfl gp79
private lemma w812 : 0 < a 812 := mk_P (Nat.zero_lt_succ 87) (Nat.zero_lt_succ 723) rfl t88 t724 ⟨60, rfl⟩ rfl gp101
private lemma w813 : 0 < a 813 := mk_P (Nat.zero_lt_succ 36) (Nat.zero_lt_succ 775) rfl t37 t776 ⟨64, rfl⟩ rfl gp101
private lemma w814 : 0 < a 814 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 719) rfl t94 t720 ⟨32, rfl⟩ rfl gp79
private lemma w815 : 0 < a 815 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 793) rfl t21 t794 ⟨66, rfl⟩ rfl gp79
private lemma w816 : 0 < a 816 := mk_P (Nat.zero_lt_succ 139) (Nat.zero_lt_succ 675) rfl t140 t676 ⟨52, rfl⟩ rfl gp101
private lemma w817 : 0 < a 817 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 795) rfl t21 t796 ⟨66, rfl⟩ rfl gp79
private lemma w818 : 0 < a 818 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 804) rfl t13 t805 ⟨88, rfl⟩ rfl gp101
private lemma w819 : 0 < a 819 := mk_P (Nat.zero_lt_succ 56) (Nat.zero_lt_succ 761) rfl t57 t762 ⟨42, rfl⟩ rfl gp79
private lemma w820 : 0 < a 820 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 793) rfl t26 t794 ⟨66, rfl⟩ rfl gp79
private lemma w821 : 0 < a 821 := mk_P (Nat.zero_lt_succ 58) (Nat.zero_lt_succ 761) rfl t59 t762 ⟨42, rfl⟩ rfl gp101
private lemma w822 : 0 < a 822 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 795) rfl t26 t796 ⟨66, rfl⟩ rfl gp79
private lemma w823 : 0 < a 823 := mk_P (Nat.zero_lt_succ 39) (Nat.zero_lt_succ 782) rfl t40 t783 ⟨84, rfl⟩ rfl gp101
private lemma w824 : 0 < a 824 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 795) rfl t28 t796 ⟨66, rfl⟩ rfl gp79
private lemma w825 : 0 < a 825 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 805) rfl t19 t806 ⟨60, rfl⟩ rfl gp79
private lemma w826 : 0 < a 826 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 818) rfl t7 t819 ⟨72, rfl⟩ rfl gp79
private lemma w827 : 0 < a 827 := mk_P (Nat.zero_lt_succ 46) (Nat.zero_lt_succ 779) rfl t47 t780 ⟨32, rfl⟩ rfl gp79
private lemma w828 : 0 < a 828 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 818) rfl t9 t819 ⟨72, rfl⟩ rfl gp79
private lemma w829 : 0 < a 829 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 817) rfl t11 t818 ⟨68, rfl⟩ rfl gp79
private lemma w830 : 0 < a 830 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 793) rfl t36 t794 ⟨66, rfl⟩ rfl gp79
private lemma w831 : 0 < a 831 := mk_P (Nat.zero_lt_succ 56) (Nat.zero_lt_succ 773) rfl t57 t774 ⟨42, rfl⟩ rfl gp79
private lemma w832 : 0 < a 832 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 795) rfl t36 t796 ⟨66, rfl⟩ rfl gp79
private lemma w833 : 0 < a 833 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 818) rfl t14 t819 ⟨72, rfl⟩ rfl gp79
private lemma w834 : 0 < a 834 := mk_P (Nat.zero_lt_succ 105) (Nat.zero_lt_succ 727) rfl t106 t728 ⟨48, rfl⟩ rfl gp101
private lemma w835 : 0 < a 835 := mk_P (Nat.zero_lt_succ 10) (Nat.zero_lt_succ 823) rfl t11 t824 ⟨68, rfl⟩ rfl gp79
private lemma w836 : 0 < a 836 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 793) rfl t42 t794 ⟨66, rfl⟩ rfl gp79
private lemma w837 : 0 < a 837 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 818) rfl t18 t819 ⟨72, rfl⟩ rfl gp79
private lemma w838 : 0 < a 838 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 795) rfl t42 t796 ⟨66, rfl⟩ rfl gp79
private lemma w839 : 0 < a 839 := mk_P (Nat.zero_lt_succ 62) (Nat.zero_lt_succ 775) rfl t63 t776 ⟨64, rfl⟩ rfl gp101
private lemma w840 : 0 < a 840 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 817) rfl t22 t818 ⟨68, rfl⟩ rfl gp79
private lemma w841 : 0 < a 841 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 813) rfl t27 t814 ⟨60, rfl⟩ rfl gp79
private lemma w842 : 0 < a 842 := mk_P (Nat.zero_lt_succ 85) (Nat.zero_lt_succ 755) rfl t86 t756 ⟨36, rfl⟩ rfl gp79
private lemma w843 : 0 < a 843 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 800) rfl t42 t801 ⟨88, rfl⟩ rfl gp101
private lemma w844 : 0 < a 844 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 805) rfl t38 t806 ⟨60, rfl⟩ rfl gp79
private lemma w845 : 0 < a 845 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 800) rfl t44 t801 ⟨88, rfl⟩ rfl gp109
private lemma w846 : 0 < a 846 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 823) rfl t22 t824 ⟨68, rfl⟩ rfl gp79
private lemma w847 : 0 < a 847 := mk_P (Nat.zero_lt_succ 48) (Nat.zero_lt_succ 797) rfl t49 t798 ⟨36, rfl⟩ rfl gp79
private lemma w848 : 0 < a 848 := mk_P (Nat.zero_lt_succ 73) (Nat.zero_lt_succ 773) rfl t74 t774 ⟨42, rfl⟩ rfl gp79
private lemma w849 : 0 < a 849 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 812) rfl t36 t813 ⟨90, rfl⟩ rfl gp103
private lemma w850 : 0 < a 850 := mk_P (Nat.zero_lt_succ 75) (Nat.zero_lt_succ 773) rfl t76 t774 ⟨42, rfl⟩ rfl gp79
private lemma w851 : 0 < a 851 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 825) rfl t25 t826 ⟨58, rfl⟩ rfl gp79
private lemma w852 : 0 < a 852 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 813) rfl t38 t814 ⟨60, rfl⟩ rfl gp79
private lemma w853 : 0 < a 853 := mk_P (Nat.zero_lt_succ 42) (Nat.zero_lt_succ 809) rfl t43 t810 ⟨36, rfl⟩ rfl gp79
private lemma w854 : 0 < a 854 := mk_P (Nat.zero_lt_succ 97) (Nat.zero_lt_succ 755) rfl t98 t756 ⟨36, rfl⟩ rfl gp79
private lemma w855 : 0 < a 855 := mk_P (Nat.zero_lt_succ 18) (Nat.zero_lt_succ 835) rfl t19 t836 ⟨60, rfl⟩ rfl gp79
private lemma w856 : 0 < a 856 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 848) rfl t7 t849 ⟨94, rfl⟩ rfl gp101
private lemma w857 : 0 < a 857 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 841) rfl t15 t842 ⟨70, rfl⟩ rfl gp79
private lemma w858 : 0 < a 858 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 841) rfl t16 t842 ⟨70, rfl⟩ rfl gp79
private lemma w859 : 0 < a 859 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 843) rfl t15 t844 ⟨70, rfl⟩ rfl gp79
private lemma w860 : 0 < a 860 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 843) rfl t16 t844 ⟨70, rfl⟩ rfl gp79
private lemma w861 : 0 < a 861 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 830) rfl t30 t831 ⟨92, rfl⟩ rfl gp101
private lemma w862 : 0 < a 862 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 854) rfl t7 t855 ⟨72, rfl⟩ rfl gp79
private lemma w863 : 0 < a 863 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 835) rfl t27 t836 ⟨60, rfl⟩ rfl gp79
private lemma w864 : 0 < a 864 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 854) rfl t9 t855 ⟨72, rfl⟩ rfl gp79
private lemma w865 : 0 < a 865 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 848) rfl t16 t849 ⟨94, rfl⟩ rfl gp103
private lemma w866 : 0 < a 866 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 841) rfl t24 t842 ⟨70, rfl⟩ rfl gp79
private lemma w867 : 0 < a 867 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 848) rfl t18 t849 ⟨94, rfl⟩ rfl gp101
private lemma w868 : 0 < a 868 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 843) rfl t24 t844 ⟨70, rfl⟩ rfl gp79
private lemma w869 : 0 < a 869 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 854) rfl t14 t855 ⟨72, rfl⟩ rfl gp79
private lemma w870 : 0 < a 870 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 825) rfl t44 t826 ⟨58, rfl⟩ rfl gp79
private lemma w871 : 0 < a 871 := mk_P (Nat.zero_lt_succ 39) (Nat.zero_lt_succ 830) rfl t40 t831 ⟨92, rfl⟩ rfl gp109
private lemma w872 : 0 < a 872 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 841) rfl t30 t842 ⟨70, rfl⟩ rfl gp79
private lemma w873 : 0 < a 873 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 865) rfl t7 t866 ⟨72, rfl⟩ rfl gp79
private lemma w874 : 0 < a 874 := mk_P (Nat.zero_lt_succ 29) (Nat.zero_lt_succ 843) rfl t30 t844 ⟨70, rfl⟩ rfl gp79
private lemma w875 : 0 < a 875 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 865) rfl t9 t866 ⟨72, rfl⟩ rfl gp79
private lemma w876 : 0 < a 876 := mk_P (Nat.zero_lt_succ 49) (Nat.zero_lt_succ 825) rfl t50 t826 ⟨58, rfl⟩ rfl gp79
private lemma w877 : 0 < a 877 := mk_P (Nat.zero_lt_succ 40) (Nat.zero_lt_succ 835) rfl t41 t836 ⟨60, rfl⟩ rfl gp101
private lemma w878 : 0 < a 878 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 872) rfl t5 t873 ⟨96, rfl⟩ rfl gp101
private lemma w879 : 0 < a 879 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 871) rfl t7 t872 ⟨72, rfl⟩ rfl gp79
private lemma w880 : 0 < a 880 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 865) rfl t14 t866 ⟨72, rfl⟩ rfl gp79
private lemma w881 : 0 < a 881 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 871) rfl t9 t872 ⟨72, rfl⟩ rfl gp79
private lemma w882 : 0 < a 882 := mk_P (Nat.zero_lt_succ 107) (Nat.zero_lt_succ 773) rfl t108 t774 ⟨42, rfl⟩ rfl gp79
private lemma w883 : 0 < a 883 := mk_P (Nat.zero_lt_succ 22) (Nat.zero_lt_succ 859) rfl t23 t860 ⟨56, rfl⟩ rfl gp79
private lemma w884 : 0 < a 884 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 865) rfl t18 t866 ⟨72, rfl⟩ rfl gp79
private lemma w885 : 0 < a 885 := mk_P (Nat.zero_lt_succ 50) (Nat.zero_lt_succ 833) rfl t51 t834 ⟨46, rfl⟩ rfl gp79
private lemma w886 : 0 < a 886 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 871) rfl t14 t872 ⟨72, rfl⟩ rfl gp79
private lemma w887 : 0 < a 887 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 873) rfl t13 t874 ⟨66, rfl⟩ rfl gp79
private lemma w888 : 0 < a 888 := mk_P (Nat.zero_lt_succ 113) (Nat.zero_lt_succ 773) rfl t114 t774 ⟨42, rfl⟩ rfl gp79
private lemma w889 : 0 < a 889 := mk_P (Nat.zero_lt_succ 56) (Nat.zero_lt_succ 831) rfl t57 t832 ⟨64, rfl⟩ rfl gp101
private lemma w890 : 0 < a 890 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 871) rfl t18 t872 ⟨72, rfl⟩ rfl gp79
private lemma w891 : 0 < a 891 := mk_P (Nat.zero_lt_succ 54) (Nat.zero_lt_succ 835) rfl t55 t836 ⟨60, rfl⟩ rfl gp101
private lemma w892 : 0 < a 892 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 853) rfl t38 t854 ⟨60, rfl⟩ rfl gp79
private lemma w893 : 0 < a 893 := mk_P (Nat.zero_lt_succ 50) (Nat.zero_lt_succ 841) rfl t51 t842 ⟨70, rfl⟩ rfl gp103
private lemma w894 : 0 < a 894 := mk_P (Nat.zero_lt_succ 32) (Nat.zero_lt_succ 860) rfl t33 t861 ⟨80, rfl⟩ rfl gp101
private lemma w895 : 0 < a 895 := mk_P (Nat.zero_lt_succ 20) (Nat.zero_lt_succ 873) rfl t21 t874 ⟨66, rfl⟩ rfl gp79
private lemma w896 : 0 < a 896 := mk_P (Nat.zero_lt_succ 85) (Nat.zero_lt_succ 809) rfl t86 t810 ⟨36, rfl⟩ rfl gp79
private lemma w897 : 0 < a 897 := mk_P (Nat.zero_lt_succ 4) (Nat.zero_lt_succ 891) rfl t5 t892 ⟨74, rfl⟩ rfl gp79
private lemma w898 : 0 < a 898 := mk_P (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 833) rfl t64 t834 ⟨46, rfl⟩ rfl gp79
private lemma w899 : 0 < a 899 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 874) rfl t24 t875 ⟨100, rfl⟩ rfl gp109
private lemma w900 : 0 < a 900 := mk_P (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 891) rfl t8 t892 ⟨74, rfl⟩ rfl gp79
private lemma w901 : 0 < a 901 := mk_P (Nat.zero_lt_succ 28) (Nat.zero_lt_succ 871) rfl t29 t872 ⟨72, rfl⟩ rfl gp101
private lemma w902 : 0 < a 902 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 891) rfl t10 t892 ⟨74, rfl⟩ rfl gp79
private lemma w903 : 0 < a 903 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 871) rfl t31 t872 ⟨72, rfl⟩ rfl gp103
private lemma w904 : 0 < a 904 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 891) rfl t12 t892 ⟨74, rfl⟩ rfl gp79
private lemma w905 : 0 < a 905 := mk_P (Nat.zero_lt_succ 43) (Nat.zero_lt_succ 860) rfl t44 t861 ⟨80, rfl⟩ rfl gp101
private lemma w906 : 0 < a 906 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 867) rfl t38 t868 ⟨60, rfl⟩ rfl gp79
private lemma w907 : 0 < a 907 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 875) rfl t31 t876 ⟨48, rfl⟩ rfl gp79
private lemma w908 : 0 < a 908 := mk_P (Nat.zero_lt_succ 53) (Nat.zero_lt_succ 853) rfl t54 t854 ⟨60, rfl⟩ rfl gp79
private lemma w909 : 0 < a 909 := mk_P (Nat.zero_lt_succ 40) (Nat.zero_lt_succ 867) rfl t41 t868 ⟨60, rfl⟩ rfl gp101
private lemma w910 : 0 < a 910 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 873) rfl t36 t874 ⟨66, rfl⟩ rfl gp79
private lemma w911 : 0 < a 911 := mk_P (Nat.zero_lt_succ 49) (Nat.zero_lt_succ 860) rfl t50 t861 ⟨80, rfl⟩ rfl gp101
private lemma w912 : 0 < a 912 := mk_P (Nat.zero_lt_succ 85) (Nat.zero_lt_succ 825) rfl t86 t826 ⟨58, rfl⟩ rfl gp101
private lemma w913 : 0 < a 913 := mk_P (Nat.zero_lt_succ 21) (Nat.zero_lt_succ 890) rfl t22 t891 ⟨90, rfl⟩ rfl gp101
private lemma w914 : 0 < a 914 := mk_P (Nat.zero_lt_succ 67) (Nat.zero_lt_succ 845) rfl t68 t846 ⟨46, rfl⟩ rfl gp79
private lemma w915 : 0 < a 915 := mk_P (Nat.zero_lt_succ 80) (Nat.zero_lt_succ 833) rfl t81 t834 ⟨46, rfl⟩ rfl gp101
private lemma w916 : 0 < a 916 := mk_P (Nat.zero_lt_succ 41) (Nat.zero_lt_succ 873) rfl t42 t874 ⟨66, rfl⟩ rfl gp79
private lemma w917 : 0 < a 917 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 913) rfl t3 t914 ⟨76, rfl⟩ rfl gp79
private lemma w918 : 0 < a 918 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 913) rfl t4 t914 ⟨76, rfl⟩ rfl gp79
private lemma w919 : 0 < a 919 := mk_P (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 915) rfl t3 t916 ⟨76, rfl⟩ rfl gp79
private lemma w920 : 0 < a 920 := mk_P (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 915) rfl t4 t916 ⟨76, rfl⟩ rfl gp79
private lemma w921 : 0 < a 921 := mk_P (Nat.zero_lt_succ 36) (Nat.zero_lt_succ 883) rfl t37 t884 ⟨64, rfl⟩ rfl gp101
private lemma w922 : 0 < a 922 := mk_P (Nat.zero_lt_succ 5) (Nat.zero_lt_succ 915) rfl t6 t916 ⟨76, rfl⟩ rfl gp79
private lemma w923 : 0 < a 923 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 896) rfl t26 t897 ⟨88, rfl⟩ rfl gp101
private lemma w924 : 0 < a 924 := mk_P (Nat.zero_lt_succ 57) (Nat.zero_lt_succ 865) rfl t58 t866 ⟨72, rfl⟩ rfl gp101
private lemma w925 : 0 < a 925 := mk_P (Nat.zero_lt_succ 27) (Nat.zero_lt_succ 896) rfl t28 t897 ⟨88, rfl⟩ rfl gp101
private lemma w926 : 0 < a 926 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 863) rfl t62 t864 ⟨48, rfl⟩ rfl gp79
private lemma w927 : 0 < a 927 := mk_P (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 925) rfl t1 t926 ⟨77, rfl⟩ rfl gp79
private lemma w928 : 0 < a 928 := mk_P (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 925) rfl t2 t926 ⟨77, rfl⟩ rfl gp79
private lemma w929 : 0 < a 929 := mk_P (Nat.zero_lt_succ 52) (Nat.zero_lt_succ 875) rfl t53 t876 ⟨48, rfl⟩ rfl gp101
private lemma w930 : 0 < a 930 := mk_P (Nat.zero_lt_succ 95) (Nat.zero_lt_succ 833) rfl t96 t834 ⟨46, rfl⟩ rfl gp79
private lemma w931 : 0 < a 931 := mk_P (Nat.zero_lt_succ 56) (Nat.zero_lt_succ 873) rfl t57 t874 ⟨66, rfl⟩ rfl gp103
private lemma w932 : 0 < a 932 := mk_P (Nat.zero_lt_succ 133) (Nat.zero_lt_succ 797) rfl t134 t798 ⟨36, rfl⟩ rfl gp103
private lemma w933 : 0 < a 933 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 896) rfl t36 t897 ⟨88, rfl⟩ rfl gp101
private lemma w934 : 0 < a 934 := mk_P (Nat.zero_lt_succ 93) (Nat.zero_lt_succ 839) rfl t94 t840 ⟨32, rfl⟩ rfl gp79
private lemma w935 : 0 < a 935 := mk_P (Nat.zero_lt_succ 28) (Nat.zero_lt_succ 905) rfl t29 t906 ⟨50, rfl⟩ rfl gp79
private lemma w936 : 0 < a 936 := mk_P (Nat.zero_lt_succ 101) (Nat.zero_lt_succ 833) rfl t102 t834 ⟨46, rfl⟩ rfl gp79
private lemma w937 : 0 < a 937 := mk_P (Nat.zero_lt_succ 33) (Nat.zero_lt_succ 902) rfl t34 t903 ⟨84, rfl⟩ rfl gp101
private lemma w938 : 0 < a 938 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 875) rfl t62 t876 ⟨48, rfl⟩ rfl gp79
private lemma w939 : 0 < a 939 := mk_P (Nat.zero_lt_succ 56) (Nat.zero_lt_succ 881) rfl t57 t882 ⟨42, rfl⟩ rfl gp79
private lemma w940 : 0 < a 940 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 914) rfl t25 t915 ⟨80, rfl⟩ rfl gp101
private lemma w941 : 0 < a 941 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 909) rfl t31 t910 ⟨48, rfl⟩ rfl gp79
private lemma w942 : 0 < a 942 := mk_P (Nat.zero_lt_succ 95) (Nat.zero_lt_succ 845) rfl t96 t846 ⟨46, rfl⟩ rfl gp79
private lemma w943 : 0 < a 943 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 911) rfl t31 t912 ⟨48, rfl⟩ rfl gp79
private lemma w944 : 0 < a 944 := mk_P (Nat.zero_lt_succ 115) (Nat.zero_lt_succ 827) rfl t116 t828 ⟨44, rfl⟩ rfl gp101
private lemma w945 : 0 < a 945 := mk_P (Nat.zero_lt_succ 62) (Nat.zero_lt_succ 881) rfl t63 t882 ⟨42, rfl⟩ rfl gp79
private lemma w946 : 0 < a 946 := mk_P (Nat.zero_lt_succ 109) (Nat.zero_lt_succ 835) rfl t110 t836 ⟨60, rfl⟩ rfl gp101
private lemma w947 : 0 < a 947 := mk_P (Nat.zero_lt_succ 62) (Nat.zero_lt_succ 883) rfl t63 t884 ⟨64, rfl⟩ rfl gp101
private lemma w948 : 0 < a 948 := mk_P (Nat.zero_lt_succ 101) (Nat.zero_lt_succ 845) rfl t102 t846 ⟨46, rfl⟩ rfl gp79
private lemma w949 : 0 < a 949 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 917) rfl t31 t918 ⟨48, rfl⟩ rfl gp79
private lemma w950 : 0 < a 950 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 887) rfl t62 t888 ⟨48, rfl⟩ rfl gp79
private lemma w951 : 0 < a 951 := mk_P (Nat.zero_lt_succ 12) (Nat.zero_lt_succ 937) rfl t13 t938 ⟨66, rfl⟩ rfl gp79
private lemma w952 : 0 < a 952 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 944) rfl t7 t945 ⟨72, rfl⟩ rfl gp79
private lemma w953 : 0 < a 953 := mk_P (Nat.zero_lt_succ 38) (Nat.zero_lt_succ 913) rfl t39 t914 ⟨76, rfl⟩ rfl gp101
private lemma w954 : 0 < a 954 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 944) rfl t9 t945 ⟨72, rfl⟩ rfl gp79
private lemma w955 : 0 < a 955 := mk_P (Nat.zero_lt_succ 38) (Nat.zero_lt_succ 915) rfl t39 t916 ⟨76, rfl⟩ rfl gp101
private lemma w956 : 0 < a 956 := mk_P (Nat.zero_lt_succ 73) (Nat.zero_lt_succ 881) rfl t74 t882 ⟨42, rfl⟩ rfl gp79
private lemma w957 : 0 < a 957 := mk_P (Nat.zero_lt_succ 98) (Nat.zero_lt_succ 857) rfl t99 t858 ⟨40, rfl⟩ rfl gp101
private lemma w958 : 0 < a 958 := mk_P (Nat.zero_lt_succ 75) (Nat.zero_lt_succ 881) rfl t76 t882 ⟨42, rfl⟩ rfl gp79
private lemma w959 : 0 < a 959 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 944) rfl t14 t945 ⟨72, rfl⟩ rfl gp79
private lemma w960 : 0 < a 960 := mk_P (Nat.zero_lt_succ 75) (Nat.zero_lt_succ 883) rfl t76 t884 ⟨64, rfl⟩ rfl gp101
private lemma w961 : 0 < a 961 := mk_P (Nat.zero_lt_succ 14) (Nat.zero_lt_succ 945) rfl t15 t946 ⟨70, rfl⟩ rfl gp79
private lemma w962 : 0 < a 962 := mk_P (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 945) rfl t16 t946 ⟨70, rfl⟩ rfl gp79
private lemma w963 : 0 < a 963 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 944) rfl t18 t945 ⟨72, rfl⟩ rfl gp79
private lemma w964 : 0 < a 964 := mk_P (Nat.zero_lt_succ 25) (Nat.zero_lt_succ 937) rfl t26 t938 ⟨66, rfl⟩ rfl gp79
private lemma w965 : 0 < a 965 := mk_P (Nat.zero_lt_succ 49) (Nat.zero_lt_succ 914) rfl t50 t915 ⟨80, rfl⟩ rfl gp101
private lemma w966 : 0 < a 966 := mk_P (Nat.zero_lt_succ 19) (Nat.zero_lt_succ 945) rfl t20 t946 ⟨70, rfl⟩ rfl gp79
private lemma w967 : 0 < a 967 := mk_P (Nat.zero_lt_succ 30) (Nat.zero_lt_succ 935) rfl t31 t936 ⟨48, rfl⟩ rfl gp79
private lemma w968 : 0 < a 968 := mk_P (Nat.zero_lt_succ 51) (Nat.zero_lt_succ 915) rfl t52 t916 ⟨76, rfl⟩ rfl gp101
private lemma w969 : 0 < a 969 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 961) rfl t7 t962 ⟨72, rfl⟩ rfl gp79
private lemma w970 : 0 < a 970 := mk_P (Nat.zero_lt_succ 23) (Nat.zero_lt_succ 945) rfl t24 t946 ⟨70, rfl⟩ rfl gp79
private lemma w971 : 0 < a 971 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 961) rfl t9 t962 ⟨72, rfl⟩ rfl gp79
private lemma w972 : 0 < a 972 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 909) rfl t62 t910 ⟨48, rfl⟩ rfl gp79
private lemma w973 : 0 < a 973 := mk_P (Nat.zero_lt_succ 57) (Nat.zero_lt_succ 914) rfl t58 t915 ⟨80, rfl⟩ rfl gp109
private lemma w974 : 0 < a 974 := mk_P (Nat.zero_lt_succ 35) (Nat.zero_lt_succ 937) rfl t36 t938 ⟨66, rfl⟩ rfl gp79
private lemma w975 : 0 < a 975 := mk_P (Nat.zero_lt_succ 36) (Nat.zero_lt_succ 937) rfl t37 t938 ⟨66, rfl⟩ rfl gp103
private lemma w976 : 0 < a 976 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 961) rfl t14 t962 ⟨72, rfl⟩ rfl gp79
private lemma w977 : 0 < a 977 := mk_P (Nat.zero_lt_succ 26) (Nat.zero_lt_succ 949) rfl t27 t950 ⟨60, rfl⟩ rfl gp79
private lemma w978 : 0 < a 978 := mk_P (Nat.zero_lt_succ 109) (Nat.zero_lt_succ 867) rfl t110 t868 ⟨60, rfl⟩ rfl gp101
private lemma w979 : 0 < a 979 := mk_P (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 968) rfl t10 t969 ⟨96, rfl⟩ rfl gp101
private lemma w980 : 0 < a 980 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 961) rfl t18 t962 ⟨72, rfl⟩ rfl gp79
private lemma w981 : 0 < a 981 := mk_P (Nat.zero_lt_succ 11) (Nat.zero_lt_succ 968) rfl t12 t969 ⟨96, rfl⟩ rfl gp101
private lemma w982 : 0 < a 982 := mk_P (Nat.zero_lt_succ 105) (Nat.zero_lt_succ 875) rfl t106 t876 ⟨48, rfl⟩ rfl gp101
private lemma w983 : 0 < a 983 := mk_P (Nat.zero_lt_succ 13) (Nat.zero_lt_succ 968) rfl t14 t969 ⟨96, rfl⟩ rfl gp103
private lemma w984 : 0 < a 984 := mk_P (Nat.zero_lt_succ 69) (Nat.zero_lt_succ 913) rfl t70 t914 ⟨76, rfl⟩ rfl gp101
private lemma w985 : 0 < a 985 := mk_P (Nat.zero_lt_succ 60) (Nat.zero_lt_succ 923) rfl t61 t924 ⟨40, rfl⟩ rfl gp101
private lemma w986 : 0 < a 986 := mk_P (Nat.zero_lt_succ 69) (Nat.zero_lt_succ 915) rfl t70 t916 ⟨76, rfl⟩ rfl gp101
private lemma w987 : 0 < a 987 := mk_P (Nat.zero_lt_succ 17) (Nat.zero_lt_succ 968) rfl t18 t969 ⟨96, rfl⟩ rfl gp103
private lemma w988 : 0 < a 988 := mk_P (Nat.zero_lt_succ 37) (Nat.zero_lt_succ 949) rfl t38 t950 ⟨60, rfl⟩ rfl gp79
private lemma w989 : 0 < a 989 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 963) rfl t25 t964 ⟨80, rfl⟩ rfl gp101
private lemma w990 : 0 < a 990 := mk_P (Nat.zero_lt_succ 107) (Nat.zero_lt_succ 881) rfl t108 t882 ⟨42, rfl⟩ rfl gp79
private lemma w991 : 0 < a 991 := mk_P (Nat.zero_lt_succ 28) (Nat.zero_lt_succ 961) rfl t29 t962 ⟨72, rfl⟩ rfl gp101
private lemma w992 : 0 < a 992 := mk_P (Nat.zero_lt_succ 77) (Nat.zero_lt_succ 913) rfl t78 t914 ⟨76, rfl⟩ rfl gp101
private lemma w993 : 0 < a 993 := mk_P (Nat.zero_lt_succ 92) (Nat.zero_lt_succ 899) rfl t93 t900 ⟨40, rfl⟩ rfl gp101
private lemma w994 : 0 < a 994 := mk_P (Nat.zero_lt_succ 77) (Nat.zero_lt_succ 915) rfl t78 t916 ⟨76, rfl⟩ rfl gp101
private lemma w995 : 0 < a 995 := mk_P (Nat.zero_lt_succ 6) (Nat.zero_lt_succ 987) rfl t7 t988 ⟨72, rfl⟩ rfl gp79
private lemma w996 : 0 < a 996 := mk_P (Nat.zero_lt_succ 113) (Nat.zero_lt_succ 881) rfl t114 t882 ⟨42, rfl⟩ rfl gp79
private lemma w997 : 0 < a 997 := mk_P (Nat.zero_lt_succ 8) (Nat.zero_lt_succ 987) rfl t9 t988 ⟨72, rfl⟩ rfl gp79
private lemma w998 : 0 < a 998 := mk_P (Nat.zero_lt_succ 61) (Nat.zero_lt_succ 935) rfl t62 t936 ⟨48, rfl⟩ rfl gp79
private lemma w999 : 0 < a 999 := mk_P (Nat.zero_lt_succ 98) (Nat.zero_lt_succ 899) rfl t99 t900 ⟨40, rfl⟩ rfl gp101
private lemma w1000 : 0 < a 1000 := mk_P (Nat.zero_lt_succ 24) (Nat.zero_lt_succ 974) rfl t25 t975 ⟨80, rfl⟩ rfl gp101

private lemma b_117 (n : ℕ) (a : 117 ≤ n) (b : n ≤ 206) : 0 < OMA.S_oeis_a236074.a n :=
  (if h161 : n ≤ 161 then (if h139 : n ≤ 139 then (if h128 : n ≤ 128 then (if h122 : n ≤ 122 then (if h119 : n ≤ 119 then (if h118 : n ≤ 118 then (if h117 : n ≤ 117 then (la h117 a ▸ w117) else (la h118 (nl h117) ▸ w118)) else (la h119 (nl h118) ▸ w119)) else (if h121 : n ≤ 121 then (if h120 : n ≤ 120 then (la h120 (nl h119) ▸ w120) else (la h121 (nl h120) ▸ w121)) else (la h122 (nl h121) ▸ w122))) else (if h125 : n ≤ 125 then (if h124 : n ≤ 124 then (if h123 : n ≤ 123 then (la h123 (nl h122) ▸ w123) else (la h124 (nl h123) ▸ w124)) else (la h125 (nl h124) ▸ w125)) else (if h127 : n ≤ 127 then (if h126 : n ≤ 126 then (la h126 (nl h125) ▸ w126) else (la h127 (nl h126) ▸ w127)) else (la h128 (nl h127) ▸ w128)))) else (if h134 : n ≤ 134 then (if h131 : n ≤ 131 then (if h130 : n ≤ 130 then (if h129 : n ≤ 129 then (la h129 (nl h128) ▸ w129) else (la h130 (nl h129) ▸ w130)) else (la h131 (nl h130) ▸ w131)) else (if h133 : n ≤ 133 then (if h132 : n ≤ 132 then (la h132 (nl h131) ▸ w132) else (la h133 (nl h132) ▸ w133)) else (la h134 (nl h133) ▸ w134))) else (if h137 : n ≤ 137 then (if h136 : n ≤ 136 then (if h135 : n ≤ 135 then (la h135 (nl h134) ▸ w135) else (la h136 (nl h135) ▸ w136)) else (la h137 (nl h136) ▸ w137)) else (if h138 : n ≤ 138 then (la h138 (nl h137) ▸ w138) else (la h139 (nl h138) ▸ w139))))) else (if h150 : n ≤ 150 then (if h145 : n ≤ 145 then (if h142 : n ≤ 142 then (if h141 : n ≤ 141 then (if h140 : n ≤ 140 then (la h140 (nl h139) ▸ w140) else (la h141 (nl h140) ▸ w141)) else (la h142 (nl h141) ▸ w142)) else (if h144 : n ≤ 144 then (if h143 : n ≤ 143 then (la h143 (nl h142) ▸ w143) else (la h144 (nl h143) ▸ w144)) else (la h145 (nl h144) ▸ w145))) else (if h148 : n ≤ 148 then (if h147 : n ≤ 147 then (if h146 : n ≤ 146 then (la h146 (nl h145) ▸ w146) else (la h147 (nl h146) ▸ w147)) else (la h148 (nl h147) ▸ w148)) else (if h149 : n ≤ 149 then (la h149 (nl h148) ▸ w149) else (la h150 (nl h149) ▸ w150)))) else (if h156 : n ≤ 156 then (if h153 : n ≤ 153 then (if h152 : n ≤ 152 then (if h151 : n ≤ 151 then (la h151 (nl h150) ▸ w151) else (la h152 (nl h151) ▸ w152)) else (la h153 (nl h152) ▸ w153)) else (if h155 : n ≤ 155 then (if h154 : n ≤ 154 then (la h154 (nl h153) ▸ w154) else (la h155 (nl h154) ▸ w155)) else (la h156 (nl h155) ▸ w156))) else (if h159 : n ≤ 159 then (if h158 : n ≤ 158 then (if h157 : n ≤ 157 then (la h157 (nl h156) ▸ w157) else (la h158 (nl h157) ▸ w158)) else (la h159 (nl h158) ▸ w159)) else (if h160 : n ≤ 160 then (la h160 (nl h159) ▸ w160) else (la h161 (nl h160) ▸ w161)))))) else (if h184 : n ≤ 184 then (if h173 : n ≤ 173 then (if h167 : n ≤ 167 then (if h164 : n ≤ 164 then (if h163 : n ≤ 163 then (if h162 : n ≤ 162 then (la h162 (nl h161) ▸ w162) else (la h163 (nl h162) ▸ w163)) else (la h164 (nl h163) ▸ w164)) else (if h166 : n ≤ 166 then (if h165 : n ≤ 165 then (la h165 (nl h164) ▸ w165) else (la h166 (nl h165) ▸ w166)) else (la h167 (nl h166) ▸ w167))) else (if h170 : n ≤ 170 then (if h169 : n ≤ 169 then (if h168 : n ≤ 168 then (la h168 (nl h167) ▸ w168) else (la h169 (nl h168) ▸ w169)) else (la h170 (nl h169) ▸ w170)) else (if h172 : n ≤ 172 then (if h171 : n ≤ 171 then (la h171 (nl h170) ▸ w171) else (la h172 (nl h171) ▸ w172)) else (la h173 (nl h172) ▸ w173)))) else (if h179 : n ≤ 179 then (if h176 : n ≤ 176 then (if h175 : n ≤ 175 then (if h174 : n ≤ 174 then (la h174 (nl h173) ▸ w174) else (la h175 (nl h174) ▸ w175)) else (la h176 (nl h175) ▸ w176)) else (if h178 : n ≤ 178 then (if h177 : n ≤ 177 then (la h177 (nl h176) ▸ w177) else (la h178 (nl h177) ▸ w178)) else (la h179 (nl h178) ▸ w179))) else (if h182 : n ≤ 182 then (if h181 : n ≤ 181 then (if h180 : n ≤ 180 then (la h180 (nl h179) ▸ w180) else (la h181 (nl h180) ▸ w181)) else (la h182 (nl h181) ▸ w182)) else (if h183 : n ≤ 183 then (la h183 (nl h182) ▸ w183) else (la h184 (nl h183) ▸ w184))))) else (if h195 : n ≤ 195 then (if h190 : n ≤ 190 then (if h187 : n ≤ 187 then (if h186 : n ≤ 186 then (if h185 : n ≤ 185 then (la h185 (nl h184) ▸ w185) else (la h186 (nl h185) ▸ w186)) else (la h187 (nl h186) ▸ w187)) else (if h189 : n ≤ 189 then (if h188 : n ≤ 188 then (la h188 (nl h187) ▸ w188) else (la h189 (nl h188) ▸ w189)) else (la h190 (nl h189) ▸ w190))) else (if h193 : n ≤ 193 then (if h192 : n ≤ 192 then (if h191 : n ≤ 191 then (la h191 (nl h190) ▸ w191) else (la h192 (nl h191) ▸ w192)) else (la h193 (nl h192) ▸ w193)) else (if h194 : n ≤ 194 then (la h194 (nl h193) ▸ w194) else (la h195 (nl h194) ▸ w195)))) else (if h201 : n ≤ 201 then (if h198 : n ≤ 198 then (if h197 : n ≤ 197 then (if h196 : n ≤ 196 then (la h196 (nl h195) ▸ w196) else (la h197 (nl h196) ▸ w197)) else (la h198 (nl h197) ▸ w198)) else (if h200 : n ≤ 200 then (if h199 : n ≤ 199 then (la h199 (nl h198) ▸ w199) else (la h200 (nl h199) ▸ w200)) else (la h201 (nl h200) ▸ w201))) else (if h204 : n ≤ 204 then (if h203 : n ≤ 203 then (if h202 : n ≤ 202 then (la h202 (nl h201) ▸ w202) else (la h203 (nl h202) ▸ w203)) else (la h204 (nl h203) ▸ w204)) else (if h205 : n ≤ 205 then (la h205 (nl h204) ▸ w205) else (la b (nl h205) ▸ w206)))))))

private lemma b_207 (n : ℕ) (a : 207 ≤ n) (b : n ≤ 296) : 0 < OMA.S_oeis_a236074.a n :=
  (if h251 : n ≤ 251 then (if h229 : n ≤ 229 then (if h218 : n ≤ 218 then (if h212 : n ≤ 212 then (if h209 : n ≤ 209 then (if h208 : n ≤ 208 then (if h207 : n ≤ 207 then (la h207 a ▸ w207) else (la h208 (nl h207) ▸ w208)) else (la h209 (nl h208) ▸ w209)) else (if h211 : n ≤ 211 then (if h210 : n ≤ 210 then (la h210 (nl h209) ▸ w210) else (la h211 (nl h210) ▸ w211)) else (la h212 (nl h211) ▸ w212))) else (if h215 : n ≤ 215 then (if h214 : n ≤ 214 then (if h213 : n ≤ 213 then (la h213 (nl h212) ▸ w213) else (la h214 (nl h213) ▸ w214)) else (la h215 (nl h214) ▸ w215)) else (if h217 : n ≤ 217 then (if h216 : n ≤ 216 then (la h216 (nl h215) ▸ w216) else (la h217 (nl h216) ▸ w217)) else (la h218 (nl h217) ▸ w218)))) else (if h224 : n ≤ 224 then (if h221 : n ≤ 221 then (if h220 : n ≤ 220 then (if h219 : n ≤ 219 then (la h219 (nl h218) ▸ w219) else (la h220 (nl h219) ▸ w220)) else (la h221 (nl h220) ▸ w221)) else (if h223 : n ≤ 223 then (if h222 : n ≤ 222 then (la h222 (nl h221) ▸ w222) else (la h223 (nl h222) ▸ w223)) else (la h224 (nl h223) ▸ w224))) else (if h227 : n ≤ 227 then (if h226 : n ≤ 226 then (if h225 : n ≤ 225 then (la h225 (nl h224) ▸ w225) else (la h226 (nl h225) ▸ w226)) else (la h227 (nl h226) ▸ w227)) else (if h228 : n ≤ 228 then (la h228 (nl h227) ▸ w228) else (la h229 (nl h228) ▸ w229))))) else (if h240 : n ≤ 240 then (if h235 : n ≤ 235 then (if h232 : n ≤ 232 then (if h231 : n ≤ 231 then (if h230 : n ≤ 230 then (la h230 (nl h229) ▸ w230) else (la h231 (nl h230) ▸ w231)) else (la h232 (nl h231) ▸ w232)) else (if h234 : n ≤ 234 then (if h233 : n ≤ 233 then (la h233 (nl h232) ▸ w233) else (la h234 (nl h233) ▸ w234)) else (la h235 (nl h234) ▸ w235))) else (if h238 : n ≤ 238 then (if h237 : n ≤ 237 then (if h236 : n ≤ 236 then (la h236 (nl h235) ▸ w236) else (la h237 (nl h236) ▸ w237)) else (la h238 (nl h237) ▸ w238)) else (if h239 : n ≤ 239 then (la h239 (nl h238) ▸ w239) else (la h240 (nl h239) ▸ w240)))) else (if h246 : n ≤ 246 then (if h243 : n ≤ 243 then (if h242 : n ≤ 242 then (if h241 : n ≤ 241 then (la h241 (nl h240) ▸ w241) else (la h242 (nl h241) ▸ w242)) else (la h243 (nl h242) ▸ w243)) else (if h245 : n ≤ 245 then (if h244 : n ≤ 244 then (la h244 (nl h243) ▸ w244) else (la h245 (nl h244) ▸ w245)) else (la h246 (nl h245) ▸ w246))) else (if h249 : n ≤ 249 then (if h248 : n ≤ 248 then (if h247 : n ≤ 247 then (la h247 (nl h246) ▸ w247) else (la h248 (nl h247) ▸ w248)) else (la h249 (nl h248) ▸ w249)) else (if h250 : n ≤ 250 then (la h250 (nl h249) ▸ w250) else (la h251 (nl h250) ▸ w251)))))) else (if h274 : n ≤ 274 then (if h263 : n ≤ 263 then (if h257 : n ≤ 257 then (if h254 : n ≤ 254 then (if h253 : n ≤ 253 then (if h252 : n ≤ 252 then (la h252 (nl h251) ▸ w252) else (la h253 (nl h252) ▸ w253)) else (la h254 (nl h253) ▸ w254)) else (if h256 : n ≤ 256 then (if h255 : n ≤ 255 then (la h255 (nl h254) ▸ w255) else (la h256 (nl h255) ▸ w256)) else (la h257 (nl h256) ▸ w257))) else (if h260 : n ≤ 260 then (if h259 : n ≤ 259 then (if h258 : n ≤ 258 then (la h258 (nl h257) ▸ w258) else (la h259 (nl h258) ▸ w259)) else (la h260 (nl h259) ▸ w260)) else (if h262 : n ≤ 262 then (if h261 : n ≤ 261 then (la h261 (nl h260) ▸ w261) else (la h262 (nl h261) ▸ w262)) else (la h263 (nl h262) ▸ w263)))) else (if h269 : n ≤ 269 then (if h266 : n ≤ 266 then (if h265 : n ≤ 265 then (if h264 : n ≤ 264 then (la h264 (nl h263) ▸ w264) else (la h265 (nl h264) ▸ w265)) else (la h266 (nl h265) ▸ w266)) else (if h268 : n ≤ 268 then (if h267 : n ≤ 267 then (la h267 (nl h266) ▸ w267) else (la h268 (nl h267) ▸ w268)) else (la h269 (nl h268) ▸ w269))) else (if h272 : n ≤ 272 then (if h271 : n ≤ 271 then (if h270 : n ≤ 270 then (la h270 (nl h269) ▸ w270) else (la h271 (nl h270) ▸ w271)) else (la h272 (nl h271) ▸ w272)) else (if h273 : n ≤ 273 then (la h273 (nl h272) ▸ w273) else (la h274 (nl h273) ▸ w274))))) else (if h285 : n ≤ 285 then (if h280 : n ≤ 280 then (if h277 : n ≤ 277 then (if h276 : n ≤ 276 then (if h275 : n ≤ 275 then (la h275 (nl h274) ▸ w275) else (la h276 (nl h275) ▸ w276)) else (la h277 (nl h276) ▸ w277)) else (if h279 : n ≤ 279 then (if h278 : n ≤ 278 then (la h278 (nl h277) ▸ w278) else (la h279 (nl h278) ▸ w279)) else (la h280 (nl h279) ▸ w280))) else (if h283 : n ≤ 283 then (if h282 : n ≤ 282 then (if h281 : n ≤ 281 then (la h281 (nl h280) ▸ w281) else (la h282 (nl h281) ▸ w282)) else (la h283 (nl h282) ▸ w283)) else (if h284 : n ≤ 284 then (la h284 (nl h283) ▸ w284) else (la h285 (nl h284) ▸ w285)))) else (if h291 : n ≤ 291 then (if h288 : n ≤ 288 then (if h287 : n ≤ 287 then (if h286 : n ≤ 286 then (la h286 (nl h285) ▸ w286) else (la h287 (nl h286) ▸ w287)) else (la h288 (nl h287) ▸ w288)) else (if h290 : n ≤ 290 then (if h289 : n ≤ 289 then (la h289 (nl h288) ▸ w289) else (la h290 (nl h289) ▸ w290)) else (la h291 (nl h290) ▸ w291))) else (if h294 : n ≤ 294 then (if h293 : n ≤ 293 then (if h292 : n ≤ 292 then (la h292 (nl h291) ▸ w292) else (la h293 (nl h292) ▸ w293)) else (la h294 (nl h293) ▸ w294)) else (if h295 : n ≤ 295 then (la h295 (nl h294) ▸ w295) else (la b (nl h295) ▸ w296)))))))

private lemma b_297 (n : ℕ) (a : 297 ≤ n) (b : n ≤ 386) : 0 < OMA.S_oeis_a236074.a n :=
  (if h341 : n ≤ 341 then (if h319 : n ≤ 319 then (if h308 : n ≤ 308 then (if h302 : n ≤ 302 then (if h299 : n ≤ 299 then (if h298 : n ≤ 298 then (if h297 : n ≤ 297 then (la h297 a ▸ w297) else (la h298 (nl h297) ▸ w298)) else (la h299 (nl h298) ▸ w299)) else (if h301 : n ≤ 301 then (if h300 : n ≤ 300 then (la h300 (nl h299) ▸ w300) else (la h301 (nl h300) ▸ w301)) else (la h302 (nl h301) ▸ w302))) else (if h305 : n ≤ 305 then (if h304 : n ≤ 304 then (if h303 : n ≤ 303 then (la h303 (nl h302) ▸ w303) else (la h304 (nl h303) ▸ w304)) else (la h305 (nl h304) ▸ w305)) else (if h307 : n ≤ 307 then (if h306 : n ≤ 306 then (la h306 (nl h305) ▸ w306) else (la h307 (nl h306) ▸ w307)) else (la h308 (nl h307) ▸ w308)))) else (if h314 : n ≤ 314 then (if h311 : n ≤ 311 then (if h310 : n ≤ 310 then (if h309 : n ≤ 309 then (la h309 (nl h308) ▸ w309) else (la h310 (nl h309) ▸ w310)) else (la h311 (nl h310) ▸ w311)) else (if h313 : n ≤ 313 then (if h312 : n ≤ 312 then (la h312 (nl h311) ▸ w312) else (la h313 (nl h312) ▸ w313)) else (la h314 (nl h313) ▸ w314))) else (if h317 : n ≤ 317 then (if h316 : n ≤ 316 then (if h315 : n ≤ 315 then (la h315 (nl h314) ▸ w315) else (la h316 (nl h315) ▸ w316)) else (la h317 (nl h316) ▸ w317)) else (if h318 : n ≤ 318 then (la h318 (nl h317) ▸ w318) else (la h319 (nl h318) ▸ w319))))) else (if h330 : n ≤ 330 then (if h325 : n ≤ 325 then (if h322 : n ≤ 322 then (if h321 : n ≤ 321 then (if h320 : n ≤ 320 then (la h320 (nl h319) ▸ w320) else (la h321 (nl h320) ▸ w321)) else (la h322 (nl h321) ▸ w322)) else (if h324 : n ≤ 324 then (if h323 : n ≤ 323 then (la h323 (nl h322) ▸ w323) else (la h324 (nl h323) ▸ w324)) else (la h325 (nl h324) ▸ w325))) else (if h328 : n ≤ 328 then (if h327 : n ≤ 327 then (if h326 : n ≤ 326 then (la h326 (nl h325) ▸ w326) else (la h327 (nl h326) ▸ w327)) else (la h328 (nl h327) ▸ w328)) else (if h329 : n ≤ 329 then (la h329 (nl h328) ▸ w329) else (la h330 (nl h329) ▸ w330)))) else (if h336 : n ≤ 336 then (if h333 : n ≤ 333 then (if h332 : n ≤ 332 then (if h331 : n ≤ 331 then (la h331 (nl h330) ▸ w331) else (la h332 (nl h331) ▸ w332)) else (la h333 (nl h332) ▸ w333)) else (if h335 : n ≤ 335 then (if h334 : n ≤ 334 then (la h334 (nl h333) ▸ w334) else (la h335 (nl h334) ▸ w335)) else (la h336 (nl h335) ▸ w336))) else (if h339 : n ≤ 339 then (if h338 : n ≤ 338 then (if h337 : n ≤ 337 then (la h337 (nl h336) ▸ w337) else (la h338 (nl h337) ▸ w338)) else (la h339 (nl h338) ▸ w339)) else (if h340 : n ≤ 340 then (la h340 (nl h339) ▸ w340) else (la h341 (nl h340) ▸ w341)))))) else (if h364 : n ≤ 364 then (if h353 : n ≤ 353 then (if h347 : n ≤ 347 then (if h344 : n ≤ 344 then (if h343 : n ≤ 343 then (if h342 : n ≤ 342 then (la h342 (nl h341) ▸ w342) else (la h343 (nl h342) ▸ w343)) else (la h344 (nl h343) ▸ w344)) else (if h346 : n ≤ 346 then (if h345 : n ≤ 345 then (la h345 (nl h344) ▸ w345) else (la h346 (nl h345) ▸ w346)) else (la h347 (nl h346) ▸ w347))) else (if h350 : n ≤ 350 then (if h349 : n ≤ 349 then (if h348 : n ≤ 348 then (la h348 (nl h347) ▸ w348) else (la h349 (nl h348) ▸ w349)) else (la h350 (nl h349) ▸ w350)) else (if h352 : n ≤ 352 then (if h351 : n ≤ 351 then (la h351 (nl h350) ▸ w351) else (la h352 (nl h351) ▸ w352)) else (la h353 (nl h352) ▸ w353)))) else (if h359 : n ≤ 359 then (if h356 : n ≤ 356 then (if h355 : n ≤ 355 then (if h354 : n ≤ 354 then (la h354 (nl h353) ▸ w354) else (la h355 (nl h354) ▸ w355)) else (la h356 (nl h355) ▸ w356)) else (if h358 : n ≤ 358 then (if h357 : n ≤ 357 then (la h357 (nl h356) ▸ w357) else (la h358 (nl h357) ▸ w358)) else (la h359 (nl h358) ▸ w359))) else (if h362 : n ≤ 362 then (if h361 : n ≤ 361 then (if h360 : n ≤ 360 then (la h360 (nl h359) ▸ w360) else (la h361 (nl h360) ▸ w361)) else (la h362 (nl h361) ▸ w362)) else (if h363 : n ≤ 363 then (la h363 (nl h362) ▸ w363) else (la h364 (nl h363) ▸ w364))))) else (if h375 : n ≤ 375 then (if h370 : n ≤ 370 then (if h367 : n ≤ 367 then (if h366 : n ≤ 366 then (if h365 : n ≤ 365 then (la h365 (nl h364) ▸ w365) else (la h366 (nl h365) ▸ w366)) else (la h367 (nl h366) ▸ w367)) else (if h369 : n ≤ 369 then (if h368 : n ≤ 368 then (la h368 (nl h367) ▸ w368) else (la h369 (nl h368) ▸ w369)) else (la h370 (nl h369) ▸ w370))) else (if h373 : n ≤ 373 then (if h372 : n ≤ 372 then (if h371 : n ≤ 371 then (la h371 (nl h370) ▸ w371) else (la h372 (nl h371) ▸ w372)) else (la h373 (nl h372) ▸ w373)) else (if h374 : n ≤ 374 then (la h374 (nl h373) ▸ w374) else (la h375 (nl h374) ▸ w375)))) else (if h381 : n ≤ 381 then (if h378 : n ≤ 378 then (if h377 : n ≤ 377 then (if h376 : n ≤ 376 then (la h376 (nl h375) ▸ w376) else (la h377 (nl h376) ▸ w377)) else (la h378 (nl h377) ▸ w378)) else (if h380 : n ≤ 380 then (if h379 : n ≤ 379 then (la h379 (nl h378) ▸ w379) else (la h380 (nl h379) ▸ w380)) else (la h381 (nl h380) ▸ w381))) else (if h384 : n ≤ 384 then (if h383 : n ≤ 383 then (if h382 : n ≤ 382 then (la h382 (nl h381) ▸ w382) else (la h383 (nl h382) ▸ w383)) else (la h384 (nl h383) ▸ w384)) else (if h385 : n ≤ 385 then (la h385 (nl h384) ▸ w385) else (la b (nl h385) ▸ w386)))))))

private lemma b_387 (n : ℕ) (a : 387 ≤ n) (b : n ≤ 476) : 0 < OMA.S_oeis_a236074.a n :=
  (if h431 : n ≤ 431 then (if h409 : n ≤ 409 then (if h398 : n ≤ 398 then (if h392 : n ≤ 392 then (if h389 : n ≤ 389 then (if h388 : n ≤ 388 then (if h387 : n ≤ 387 then (la h387 a ▸ w387) else (la h388 (nl h387) ▸ w388)) else (la h389 (nl h388) ▸ w389)) else (if h391 : n ≤ 391 then (if h390 : n ≤ 390 then (la h390 (nl h389) ▸ w390) else (la h391 (nl h390) ▸ w391)) else (la h392 (nl h391) ▸ w392))) else (if h395 : n ≤ 395 then (if h394 : n ≤ 394 then (if h393 : n ≤ 393 then (la h393 (nl h392) ▸ w393) else (la h394 (nl h393) ▸ w394)) else (la h395 (nl h394) ▸ w395)) else (if h397 : n ≤ 397 then (if h396 : n ≤ 396 then (la h396 (nl h395) ▸ w396) else (la h397 (nl h396) ▸ w397)) else (la h398 (nl h397) ▸ w398)))) else (if h404 : n ≤ 404 then (if h401 : n ≤ 401 then (if h400 : n ≤ 400 then (if h399 : n ≤ 399 then (la h399 (nl h398) ▸ w399) else (la h400 (nl h399) ▸ w400)) else (la h401 (nl h400) ▸ w401)) else (if h403 : n ≤ 403 then (if h402 : n ≤ 402 then (la h402 (nl h401) ▸ w402) else (la h403 (nl h402) ▸ w403)) else (la h404 (nl h403) ▸ w404))) else (if h407 : n ≤ 407 then (if h406 : n ≤ 406 then (if h405 : n ≤ 405 then (la h405 (nl h404) ▸ w405) else (la h406 (nl h405) ▸ w406)) else (la h407 (nl h406) ▸ w407)) else (if h408 : n ≤ 408 then (la h408 (nl h407) ▸ w408) else (la h409 (nl h408) ▸ w409))))) else (if h420 : n ≤ 420 then (if h415 : n ≤ 415 then (if h412 : n ≤ 412 then (if h411 : n ≤ 411 then (if h410 : n ≤ 410 then (la h410 (nl h409) ▸ w410) else (la h411 (nl h410) ▸ w411)) else (la h412 (nl h411) ▸ w412)) else (if h414 : n ≤ 414 then (if h413 : n ≤ 413 then (la h413 (nl h412) ▸ w413) else (la h414 (nl h413) ▸ w414)) else (la h415 (nl h414) ▸ w415))) else (if h418 : n ≤ 418 then (if h417 : n ≤ 417 then (if h416 : n ≤ 416 then (la h416 (nl h415) ▸ w416) else (la h417 (nl h416) ▸ w417)) else (la h418 (nl h417) ▸ w418)) else (if h419 : n ≤ 419 then (la h419 (nl h418) ▸ w419) else (la h420 (nl h419) ▸ w420)))) else (if h426 : n ≤ 426 then (if h423 : n ≤ 423 then (if h422 : n ≤ 422 then (if h421 : n ≤ 421 then (la h421 (nl h420) ▸ w421) else (la h422 (nl h421) ▸ w422)) else (la h423 (nl h422) ▸ w423)) else (if h425 : n ≤ 425 then (if h424 : n ≤ 424 then (la h424 (nl h423) ▸ w424) else (la h425 (nl h424) ▸ w425)) else (la h426 (nl h425) ▸ w426))) else (if h429 : n ≤ 429 then (if h428 : n ≤ 428 then (if h427 : n ≤ 427 then (la h427 (nl h426) ▸ w427) else (la h428 (nl h427) ▸ w428)) else (la h429 (nl h428) ▸ w429)) else (if h430 : n ≤ 430 then (la h430 (nl h429) ▸ w430) else (la h431 (nl h430) ▸ w431)))))) else (if h454 : n ≤ 454 then (if h443 : n ≤ 443 then (if h437 : n ≤ 437 then (if h434 : n ≤ 434 then (if h433 : n ≤ 433 then (if h432 : n ≤ 432 then (la h432 (nl h431) ▸ w432) else (la h433 (nl h432) ▸ w433)) else (la h434 (nl h433) ▸ w434)) else (if h436 : n ≤ 436 then (if h435 : n ≤ 435 then (la h435 (nl h434) ▸ w435) else (la h436 (nl h435) ▸ w436)) else (la h437 (nl h436) ▸ w437))) else (if h440 : n ≤ 440 then (if h439 : n ≤ 439 then (if h438 : n ≤ 438 then (la h438 (nl h437) ▸ w438) else (la h439 (nl h438) ▸ w439)) else (la h440 (nl h439) ▸ w440)) else (if h442 : n ≤ 442 then (if h441 : n ≤ 441 then (la h441 (nl h440) ▸ w441) else (la h442 (nl h441) ▸ w442)) else (la h443 (nl h442) ▸ w443)))) else (if h449 : n ≤ 449 then (if h446 : n ≤ 446 then (if h445 : n ≤ 445 then (if h444 : n ≤ 444 then (la h444 (nl h443) ▸ w444) else (la h445 (nl h444) ▸ w445)) else (la h446 (nl h445) ▸ w446)) else (if h448 : n ≤ 448 then (if h447 : n ≤ 447 then (la h447 (nl h446) ▸ w447) else (la h448 (nl h447) ▸ w448)) else (la h449 (nl h448) ▸ w449))) else (if h452 : n ≤ 452 then (if h451 : n ≤ 451 then (if h450 : n ≤ 450 then (la h450 (nl h449) ▸ w450) else (la h451 (nl h450) ▸ w451)) else (la h452 (nl h451) ▸ w452)) else (if h453 : n ≤ 453 then (la h453 (nl h452) ▸ w453) else (la h454 (nl h453) ▸ w454))))) else (if h465 : n ≤ 465 then (if h460 : n ≤ 460 then (if h457 : n ≤ 457 then (if h456 : n ≤ 456 then (if h455 : n ≤ 455 then (la h455 (nl h454) ▸ w455) else (la h456 (nl h455) ▸ w456)) else (la h457 (nl h456) ▸ w457)) else (if h459 : n ≤ 459 then (if h458 : n ≤ 458 then (la h458 (nl h457) ▸ w458) else (la h459 (nl h458) ▸ w459)) else (la h460 (nl h459) ▸ w460))) else (if h463 : n ≤ 463 then (if h462 : n ≤ 462 then (if h461 : n ≤ 461 then (la h461 (nl h460) ▸ w461) else (la h462 (nl h461) ▸ w462)) else (la h463 (nl h462) ▸ w463)) else (if h464 : n ≤ 464 then (la h464 (nl h463) ▸ w464) else (la h465 (nl h464) ▸ w465)))) else (if h471 : n ≤ 471 then (if h468 : n ≤ 468 then (if h467 : n ≤ 467 then (if h466 : n ≤ 466 then (la h466 (nl h465) ▸ w466) else (la h467 (nl h466) ▸ w467)) else (la h468 (nl h467) ▸ w468)) else (if h470 : n ≤ 470 then (if h469 : n ≤ 469 then (la h469 (nl h468) ▸ w469) else (la h470 (nl h469) ▸ w470)) else (la h471 (nl h470) ▸ w471))) else (if h474 : n ≤ 474 then (if h473 : n ≤ 473 then (if h472 : n ≤ 472 then (la h472 (nl h471) ▸ w472) else (la h473 (nl h472) ▸ w473)) else (la h474 (nl h473) ▸ w474)) else (if h475 : n ≤ 475 then (la h475 (nl h474) ▸ w475) else (la b (nl h475) ▸ w476)))))))

private lemma b_477 (n : ℕ) (a : 477 ≤ n) (b : n ≤ 566) : 0 < OMA.S_oeis_a236074.a n :=
  (if h521 : n ≤ 521 then (if h499 : n ≤ 499 then (if h488 : n ≤ 488 then (if h482 : n ≤ 482 then (if h479 : n ≤ 479 then (if h478 : n ≤ 478 then (if h477 : n ≤ 477 then (la h477 a ▸ w477) else (la h478 (nl h477) ▸ w478)) else (la h479 (nl h478) ▸ w479)) else (if h481 : n ≤ 481 then (if h480 : n ≤ 480 then (la h480 (nl h479) ▸ w480) else (la h481 (nl h480) ▸ w481)) else (la h482 (nl h481) ▸ w482))) else (if h485 : n ≤ 485 then (if h484 : n ≤ 484 then (if h483 : n ≤ 483 then (la h483 (nl h482) ▸ w483) else (la h484 (nl h483) ▸ w484)) else (la h485 (nl h484) ▸ w485)) else (if h487 : n ≤ 487 then (if h486 : n ≤ 486 then (la h486 (nl h485) ▸ w486) else (la h487 (nl h486) ▸ w487)) else (la h488 (nl h487) ▸ w488)))) else (if h494 : n ≤ 494 then (if h491 : n ≤ 491 then (if h490 : n ≤ 490 then (if h489 : n ≤ 489 then (la h489 (nl h488) ▸ w489) else (la h490 (nl h489) ▸ w490)) else (la h491 (nl h490) ▸ w491)) else (if h493 : n ≤ 493 then (if h492 : n ≤ 492 then (la h492 (nl h491) ▸ w492) else (la h493 (nl h492) ▸ w493)) else (la h494 (nl h493) ▸ w494))) else (if h497 : n ≤ 497 then (if h496 : n ≤ 496 then (if h495 : n ≤ 495 then (la h495 (nl h494) ▸ w495) else (la h496 (nl h495) ▸ w496)) else (la h497 (nl h496) ▸ w497)) else (if h498 : n ≤ 498 then (la h498 (nl h497) ▸ w498) else (la h499 (nl h498) ▸ w499))))) else (if h510 : n ≤ 510 then (if h505 : n ≤ 505 then (if h502 : n ≤ 502 then (if h501 : n ≤ 501 then (if h500 : n ≤ 500 then (la h500 (nl h499) ▸ w500) else (la h501 (nl h500) ▸ w501)) else (la h502 (nl h501) ▸ w502)) else (if h504 : n ≤ 504 then (if h503 : n ≤ 503 then (la h503 (nl h502) ▸ w503) else (la h504 (nl h503) ▸ w504)) else (la h505 (nl h504) ▸ w505))) else (if h508 : n ≤ 508 then (if h507 : n ≤ 507 then (if h506 : n ≤ 506 then (la h506 (nl h505) ▸ w506) else (la h507 (nl h506) ▸ w507)) else (la h508 (nl h507) ▸ w508)) else (if h509 : n ≤ 509 then (la h509 (nl h508) ▸ w509) else (la h510 (nl h509) ▸ w510)))) else (if h516 : n ≤ 516 then (if h513 : n ≤ 513 then (if h512 : n ≤ 512 then (if h511 : n ≤ 511 then (la h511 (nl h510) ▸ w511) else (la h512 (nl h511) ▸ w512)) else (la h513 (nl h512) ▸ w513)) else (if h515 : n ≤ 515 then (if h514 : n ≤ 514 then (la h514 (nl h513) ▸ w514) else (la h515 (nl h514) ▸ w515)) else (la h516 (nl h515) ▸ w516))) else (if h519 : n ≤ 519 then (if h518 : n ≤ 518 then (if h517 : n ≤ 517 then (la h517 (nl h516) ▸ w517) else (la h518 (nl h517) ▸ w518)) else (la h519 (nl h518) ▸ w519)) else (if h520 : n ≤ 520 then (la h520 (nl h519) ▸ w520) else (la h521 (nl h520) ▸ w521)))))) else (if h544 : n ≤ 544 then (if h533 : n ≤ 533 then (if h527 : n ≤ 527 then (if h524 : n ≤ 524 then (if h523 : n ≤ 523 then (if h522 : n ≤ 522 then (la h522 (nl h521) ▸ w522) else (la h523 (nl h522) ▸ w523)) else (la h524 (nl h523) ▸ w524)) else (if h526 : n ≤ 526 then (if h525 : n ≤ 525 then (la h525 (nl h524) ▸ w525) else (la h526 (nl h525) ▸ w526)) else (la h527 (nl h526) ▸ w527))) else (if h530 : n ≤ 530 then (if h529 : n ≤ 529 then (if h528 : n ≤ 528 then (la h528 (nl h527) ▸ w528) else (la h529 (nl h528) ▸ w529)) else (la h530 (nl h529) ▸ w530)) else (if h532 : n ≤ 532 then (if h531 : n ≤ 531 then (la h531 (nl h530) ▸ w531) else (la h532 (nl h531) ▸ w532)) else (la h533 (nl h532) ▸ w533)))) else (if h539 : n ≤ 539 then (if h536 : n ≤ 536 then (if h535 : n ≤ 535 then (if h534 : n ≤ 534 then (la h534 (nl h533) ▸ w534) else (la h535 (nl h534) ▸ w535)) else (la h536 (nl h535) ▸ w536)) else (if h538 : n ≤ 538 then (if h537 : n ≤ 537 then (la h537 (nl h536) ▸ w537) else (la h538 (nl h537) ▸ w538)) else (la h539 (nl h538) ▸ w539))) else (if h542 : n ≤ 542 then (if h541 : n ≤ 541 then (if h540 : n ≤ 540 then (la h540 (nl h539) ▸ w540) else (la h541 (nl h540) ▸ w541)) else (la h542 (nl h541) ▸ w542)) else (if h543 : n ≤ 543 then (la h543 (nl h542) ▸ w543) else (la h544 (nl h543) ▸ w544))))) else (if h555 : n ≤ 555 then (if h550 : n ≤ 550 then (if h547 : n ≤ 547 then (if h546 : n ≤ 546 then (if h545 : n ≤ 545 then (la h545 (nl h544) ▸ w545) else (la h546 (nl h545) ▸ w546)) else (la h547 (nl h546) ▸ w547)) else (if h549 : n ≤ 549 then (if h548 : n ≤ 548 then (la h548 (nl h547) ▸ w548) else (la h549 (nl h548) ▸ w549)) else (la h550 (nl h549) ▸ w550))) else (if h553 : n ≤ 553 then (if h552 : n ≤ 552 then (if h551 : n ≤ 551 then (la h551 (nl h550) ▸ w551) else (la h552 (nl h551) ▸ w552)) else (la h553 (nl h552) ▸ w553)) else (if h554 : n ≤ 554 then (la h554 (nl h553) ▸ w554) else (la h555 (nl h554) ▸ w555)))) else (if h561 : n ≤ 561 then (if h558 : n ≤ 558 then (if h557 : n ≤ 557 then (if h556 : n ≤ 556 then (la h556 (nl h555) ▸ w556) else (la h557 (nl h556) ▸ w557)) else (la h558 (nl h557) ▸ w558)) else (if h560 : n ≤ 560 then (if h559 : n ≤ 559 then (la h559 (nl h558) ▸ w559) else (la h560 (nl h559) ▸ w560)) else (la h561 (nl h560) ▸ w561))) else (if h564 : n ≤ 564 then (if h563 : n ≤ 563 then (if h562 : n ≤ 562 then (la h562 (nl h561) ▸ w562) else (la h563 (nl h562) ▸ w563)) else (la h564 (nl h563) ▸ w564)) else (if h565 : n ≤ 565 then (la h565 (nl h564) ▸ w565) else (la b (nl h565) ▸ w566)))))))

private lemma b_567 (n : ℕ) (a : 567 ≤ n) (b : n ≤ 656) : 0 < OMA.S_oeis_a236074.a n :=
  (if h611 : n ≤ 611 then (if h589 : n ≤ 589 then (if h578 : n ≤ 578 then (if h572 : n ≤ 572 then (if h569 : n ≤ 569 then (if h568 : n ≤ 568 then (if h567 : n ≤ 567 then (la h567 a ▸ w567) else (la h568 (nl h567) ▸ w568)) else (la h569 (nl h568) ▸ w569)) else (if h571 : n ≤ 571 then (if h570 : n ≤ 570 then (la h570 (nl h569) ▸ w570) else (la h571 (nl h570) ▸ w571)) else (la h572 (nl h571) ▸ w572))) else (if h575 : n ≤ 575 then (if h574 : n ≤ 574 then (if h573 : n ≤ 573 then (la h573 (nl h572) ▸ w573) else (la h574 (nl h573) ▸ w574)) else (la h575 (nl h574) ▸ w575)) else (if h577 : n ≤ 577 then (if h576 : n ≤ 576 then (la h576 (nl h575) ▸ w576) else (la h577 (nl h576) ▸ w577)) else (la h578 (nl h577) ▸ w578)))) else (if h584 : n ≤ 584 then (if h581 : n ≤ 581 then (if h580 : n ≤ 580 then (if h579 : n ≤ 579 then (la h579 (nl h578) ▸ w579) else (la h580 (nl h579) ▸ w580)) else (la h581 (nl h580) ▸ w581)) else (if h583 : n ≤ 583 then (if h582 : n ≤ 582 then (la h582 (nl h581) ▸ w582) else (la h583 (nl h582) ▸ w583)) else (la h584 (nl h583) ▸ w584))) else (if h587 : n ≤ 587 then (if h586 : n ≤ 586 then (if h585 : n ≤ 585 then (la h585 (nl h584) ▸ w585) else (la h586 (nl h585) ▸ w586)) else (la h587 (nl h586) ▸ w587)) else (if h588 : n ≤ 588 then (la h588 (nl h587) ▸ w588) else (la h589 (nl h588) ▸ w589))))) else (if h600 : n ≤ 600 then (if h595 : n ≤ 595 then (if h592 : n ≤ 592 then (if h591 : n ≤ 591 then (if h590 : n ≤ 590 then (la h590 (nl h589) ▸ w590) else (la h591 (nl h590) ▸ w591)) else (la h592 (nl h591) ▸ w592)) else (if h594 : n ≤ 594 then (if h593 : n ≤ 593 then (la h593 (nl h592) ▸ w593) else (la h594 (nl h593) ▸ w594)) else (la h595 (nl h594) ▸ w595))) else (if h598 : n ≤ 598 then (if h597 : n ≤ 597 then (if h596 : n ≤ 596 then (la h596 (nl h595) ▸ w596) else (la h597 (nl h596) ▸ w597)) else (la h598 (nl h597) ▸ w598)) else (if h599 : n ≤ 599 then (la h599 (nl h598) ▸ w599) else (la h600 (nl h599) ▸ w600)))) else (if h606 : n ≤ 606 then (if h603 : n ≤ 603 then (if h602 : n ≤ 602 then (if h601 : n ≤ 601 then (la h601 (nl h600) ▸ w601) else (la h602 (nl h601) ▸ w602)) else (la h603 (nl h602) ▸ w603)) else (if h605 : n ≤ 605 then (if h604 : n ≤ 604 then (la h604 (nl h603) ▸ w604) else (la h605 (nl h604) ▸ w605)) else (la h606 (nl h605) ▸ w606))) else (if h609 : n ≤ 609 then (if h608 : n ≤ 608 then (if h607 : n ≤ 607 then (la h607 (nl h606) ▸ w607) else (la h608 (nl h607) ▸ w608)) else (la h609 (nl h608) ▸ w609)) else (if h610 : n ≤ 610 then (la h610 (nl h609) ▸ w610) else (la h611 (nl h610) ▸ w611)))))) else (if h634 : n ≤ 634 then (if h623 : n ≤ 623 then (if h617 : n ≤ 617 then (if h614 : n ≤ 614 then (if h613 : n ≤ 613 then (if h612 : n ≤ 612 then (la h612 (nl h611) ▸ w612) else (la h613 (nl h612) ▸ w613)) else (la h614 (nl h613) ▸ w614)) else (if h616 : n ≤ 616 then (if h615 : n ≤ 615 then (la h615 (nl h614) ▸ w615) else (la h616 (nl h615) ▸ w616)) else (la h617 (nl h616) ▸ w617))) else (if h620 : n ≤ 620 then (if h619 : n ≤ 619 then (if h618 : n ≤ 618 then (la h618 (nl h617) ▸ w618) else (la h619 (nl h618) ▸ w619)) else (la h620 (nl h619) ▸ w620)) else (if h622 : n ≤ 622 then (if h621 : n ≤ 621 then (la h621 (nl h620) ▸ w621) else (la h622 (nl h621) ▸ w622)) else (la h623 (nl h622) ▸ w623)))) else (if h629 : n ≤ 629 then (if h626 : n ≤ 626 then (if h625 : n ≤ 625 then (if h624 : n ≤ 624 then (la h624 (nl h623) ▸ w624) else (la h625 (nl h624) ▸ w625)) else (la h626 (nl h625) ▸ w626)) else (if h628 : n ≤ 628 then (if h627 : n ≤ 627 then (la h627 (nl h626) ▸ w627) else (la h628 (nl h627) ▸ w628)) else (la h629 (nl h628) ▸ w629))) else (if h632 : n ≤ 632 then (if h631 : n ≤ 631 then (if h630 : n ≤ 630 then (la h630 (nl h629) ▸ w630) else (la h631 (nl h630) ▸ w631)) else (la h632 (nl h631) ▸ w632)) else (if h633 : n ≤ 633 then (la h633 (nl h632) ▸ w633) else (la h634 (nl h633) ▸ w634))))) else (if h645 : n ≤ 645 then (if h640 : n ≤ 640 then (if h637 : n ≤ 637 then (if h636 : n ≤ 636 then (if h635 : n ≤ 635 then (la h635 (nl h634) ▸ w635) else (la h636 (nl h635) ▸ w636)) else (la h637 (nl h636) ▸ w637)) else (if h639 : n ≤ 639 then (if h638 : n ≤ 638 then (la h638 (nl h637) ▸ w638) else (la h639 (nl h638) ▸ w639)) else (la h640 (nl h639) ▸ w640))) else (if h643 : n ≤ 643 then (if h642 : n ≤ 642 then (if h641 : n ≤ 641 then (la h641 (nl h640) ▸ w641) else (la h642 (nl h641) ▸ w642)) else (la h643 (nl h642) ▸ w643)) else (if h644 : n ≤ 644 then (la h644 (nl h643) ▸ w644) else (la h645 (nl h644) ▸ w645)))) else (if h651 : n ≤ 651 then (if h648 : n ≤ 648 then (if h647 : n ≤ 647 then (if h646 : n ≤ 646 then (la h646 (nl h645) ▸ w646) else (la h647 (nl h646) ▸ w647)) else (la h648 (nl h647) ▸ w648)) else (if h650 : n ≤ 650 then (if h649 : n ≤ 649 then (la h649 (nl h648) ▸ w649) else (la h650 (nl h649) ▸ w650)) else (la h651 (nl h650) ▸ w651))) else (if h654 : n ≤ 654 then (if h653 : n ≤ 653 then (if h652 : n ≤ 652 then (la h652 (nl h651) ▸ w652) else (la h653 (nl h652) ▸ w653)) else (la h654 (nl h653) ▸ w654)) else (if h655 : n ≤ 655 then (la h655 (nl h654) ▸ w655) else (la b (nl h655) ▸ w656)))))))

private lemma b_657 (n : ℕ) (a : 657 ≤ n) (b : n ≤ 746) : 0 < OMA.S_oeis_a236074.a n :=
  (if h701 : n ≤ 701 then (if h679 : n ≤ 679 then (if h668 : n ≤ 668 then (if h662 : n ≤ 662 then (if h659 : n ≤ 659 then (if h658 : n ≤ 658 then (if h657 : n ≤ 657 then (la h657 a ▸ w657) else (la h658 (nl h657) ▸ w658)) else (la h659 (nl h658) ▸ w659)) else (if h661 : n ≤ 661 then (if h660 : n ≤ 660 then (la h660 (nl h659) ▸ w660) else (la h661 (nl h660) ▸ w661)) else (la h662 (nl h661) ▸ w662))) else (if h665 : n ≤ 665 then (if h664 : n ≤ 664 then (if h663 : n ≤ 663 then (la h663 (nl h662) ▸ w663) else (la h664 (nl h663) ▸ w664)) else (la h665 (nl h664) ▸ w665)) else (if h667 : n ≤ 667 then (if h666 : n ≤ 666 then (la h666 (nl h665) ▸ w666) else (la h667 (nl h666) ▸ w667)) else (la h668 (nl h667) ▸ w668)))) else (if h674 : n ≤ 674 then (if h671 : n ≤ 671 then (if h670 : n ≤ 670 then (if h669 : n ≤ 669 then (la h669 (nl h668) ▸ w669) else (la h670 (nl h669) ▸ w670)) else (la h671 (nl h670) ▸ w671)) else (if h673 : n ≤ 673 then (if h672 : n ≤ 672 then (la h672 (nl h671) ▸ w672) else (la h673 (nl h672) ▸ w673)) else (la h674 (nl h673) ▸ w674))) else (if h677 : n ≤ 677 then (if h676 : n ≤ 676 then (if h675 : n ≤ 675 then (la h675 (nl h674) ▸ w675) else (la h676 (nl h675) ▸ w676)) else (la h677 (nl h676) ▸ w677)) else (if h678 : n ≤ 678 then (la h678 (nl h677) ▸ w678) else (la h679 (nl h678) ▸ w679))))) else (if h690 : n ≤ 690 then (if h685 : n ≤ 685 then (if h682 : n ≤ 682 then (if h681 : n ≤ 681 then (if h680 : n ≤ 680 then (la h680 (nl h679) ▸ w680) else (la h681 (nl h680) ▸ w681)) else (la h682 (nl h681) ▸ w682)) else (if h684 : n ≤ 684 then (if h683 : n ≤ 683 then (la h683 (nl h682) ▸ w683) else (la h684 (nl h683) ▸ w684)) else (la h685 (nl h684) ▸ w685))) else (if h688 : n ≤ 688 then (if h687 : n ≤ 687 then (if h686 : n ≤ 686 then (la h686 (nl h685) ▸ w686) else (la h687 (nl h686) ▸ w687)) else (la h688 (nl h687) ▸ w688)) else (if h689 : n ≤ 689 then (la h689 (nl h688) ▸ w689) else (la h690 (nl h689) ▸ w690)))) else (if h696 : n ≤ 696 then (if h693 : n ≤ 693 then (if h692 : n ≤ 692 then (if h691 : n ≤ 691 then (la h691 (nl h690) ▸ w691) else (la h692 (nl h691) ▸ w692)) else (la h693 (nl h692) ▸ w693)) else (if h695 : n ≤ 695 then (if h694 : n ≤ 694 then (la h694 (nl h693) ▸ w694) else (la h695 (nl h694) ▸ w695)) else (la h696 (nl h695) ▸ w696))) else (if h699 : n ≤ 699 then (if h698 : n ≤ 698 then (if h697 : n ≤ 697 then (la h697 (nl h696) ▸ w697) else (la h698 (nl h697) ▸ w698)) else (la h699 (nl h698) ▸ w699)) else (if h700 : n ≤ 700 then (la h700 (nl h699) ▸ w700) else (la h701 (nl h700) ▸ w701)))))) else (if h724 : n ≤ 724 then (if h713 : n ≤ 713 then (if h707 : n ≤ 707 then (if h704 : n ≤ 704 then (if h703 : n ≤ 703 then (if h702 : n ≤ 702 then (la h702 (nl h701) ▸ w702) else (la h703 (nl h702) ▸ w703)) else (la h704 (nl h703) ▸ w704)) else (if h706 : n ≤ 706 then (if h705 : n ≤ 705 then (la h705 (nl h704) ▸ w705) else (la h706 (nl h705) ▸ w706)) else (la h707 (nl h706) ▸ w707))) else (if h710 : n ≤ 710 then (if h709 : n ≤ 709 then (if h708 : n ≤ 708 then (la h708 (nl h707) ▸ w708) else (la h709 (nl h708) ▸ w709)) else (la h710 (nl h709) ▸ w710)) else (if h712 : n ≤ 712 then (if h711 : n ≤ 711 then (la h711 (nl h710) ▸ w711) else (la h712 (nl h711) ▸ w712)) else (la h713 (nl h712) ▸ w713)))) else (if h719 : n ≤ 719 then (if h716 : n ≤ 716 then (if h715 : n ≤ 715 then (if h714 : n ≤ 714 then (la h714 (nl h713) ▸ w714) else (la h715 (nl h714) ▸ w715)) else (la h716 (nl h715) ▸ w716)) else (if h718 : n ≤ 718 then (if h717 : n ≤ 717 then (la h717 (nl h716) ▸ w717) else (la h718 (nl h717) ▸ w718)) else (la h719 (nl h718) ▸ w719))) else (if h722 : n ≤ 722 then (if h721 : n ≤ 721 then (if h720 : n ≤ 720 then (la h720 (nl h719) ▸ w720) else (la h721 (nl h720) ▸ w721)) else (la h722 (nl h721) ▸ w722)) else (if h723 : n ≤ 723 then (la h723 (nl h722) ▸ w723) else (la h724 (nl h723) ▸ w724))))) else (if h735 : n ≤ 735 then (if h730 : n ≤ 730 then (if h727 : n ≤ 727 then (if h726 : n ≤ 726 then (if h725 : n ≤ 725 then (la h725 (nl h724) ▸ w725) else (la h726 (nl h725) ▸ w726)) else (la h727 (nl h726) ▸ w727)) else (if h729 : n ≤ 729 then (if h728 : n ≤ 728 then (la h728 (nl h727) ▸ w728) else (la h729 (nl h728) ▸ w729)) else (la h730 (nl h729) ▸ w730))) else (if h733 : n ≤ 733 then (if h732 : n ≤ 732 then (if h731 : n ≤ 731 then (la h731 (nl h730) ▸ w731) else (la h732 (nl h731) ▸ w732)) else (la h733 (nl h732) ▸ w733)) else (if h734 : n ≤ 734 then (la h734 (nl h733) ▸ w734) else (la h735 (nl h734) ▸ w735)))) else (if h741 : n ≤ 741 then (if h738 : n ≤ 738 then (if h737 : n ≤ 737 then (if h736 : n ≤ 736 then (la h736 (nl h735) ▸ w736) else (la h737 (nl h736) ▸ w737)) else (la h738 (nl h737) ▸ w738)) else (if h740 : n ≤ 740 then (if h739 : n ≤ 739 then (la h739 (nl h738) ▸ w739) else (la h740 (nl h739) ▸ w740)) else (la h741 (nl h740) ▸ w741))) else (if h744 : n ≤ 744 then (if h743 : n ≤ 743 then (if h742 : n ≤ 742 then (la h742 (nl h741) ▸ w742) else (la h743 (nl h742) ▸ w743)) else (la h744 (nl h743) ▸ w744)) else (if h745 : n ≤ 745 then (la h745 (nl h744) ▸ w745) else (la b (nl h745) ▸ w746)))))))

private lemma b_747 (n : ℕ) (a : 747 ≤ n) (b : n ≤ 836) : 0 < OMA.S_oeis_a236074.a n :=
  (if h791 : n ≤ 791 then (if h769 : n ≤ 769 then (if h758 : n ≤ 758 then (if h752 : n ≤ 752 then (if h749 : n ≤ 749 then (if h748 : n ≤ 748 then (if h747 : n ≤ 747 then (la h747 a ▸ w747) else (la h748 (nl h747) ▸ w748)) else (la h749 (nl h748) ▸ w749)) else (if h751 : n ≤ 751 then (if h750 : n ≤ 750 then (la h750 (nl h749) ▸ w750) else (la h751 (nl h750) ▸ w751)) else (la h752 (nl h751) ▸ w752))) else (if h755 : n ≤ 755 then (if h754 : n ≤ 754 then (if h753 : n ≤ 753 then (la h753 (nl h752) ▸ w753) else (la h754 (nl h753) ▸ w754)) else (la h755 (nl h754) ▸ w755)) else (if h757 : n ≤ 757 then (if h756 : n ≤ 756 then (la h756 (nl h755) ▸ w756) else (la h757 (nl h756) ▸ w757)) else (la h758 (nl h757) ▸ w758)))) else (if h764 : n ≤ 764 then (if h761 : n ≤ 761 then (if h760 : n ≤ 760 then (if h759 : n ≤ 759 then (la h759 (nl h758) ▸ w759) else (la h760 (nl h759) ▸ w760)) else (la h761 (nl h760) ▸ w761)) else (if h763 : n ≤ 763 then (if h762 : n ≤ 762 then (la h762 (nl h761) ▸ w762) else (la h763 (nl h762) ▸ w763)) else (la h764 (nl h763) ▸ w764))) else (if h767 : n ≤ 767 then (if h766 : n ≤ 766 then (if h765 : n ≤ 765 then (la h765 (nl h764) ▸ w765) else (la h766 (nl h765) ▸ w766)) else (la h767 (nl h766) ▸ w767)) else (if h768 : n ≤ 768 then (la h768 (nl h767) ▸ w768) else (la h769 (nl h768) ▸ w769))))) else (if h780 : n ≤ 780 then (if h775 : n ≤ 775 then (if h772 : n ≤ 772 then (if h771 : n ≤ 771 then (if h770 : n ≤ 770 then (la h770 (nl h769) ▸ w770) else (la h771 (nl h770) ▸ w771)) else (la h772 (nl h771) ▸ w772)) else (if h774 : n ≤ 774 then (if h773 : n ≤ 773 then (la h773 (nl h772) ▸ w773) else (la h774 (nl h773) ▸ w774)) else (la h775 (nl h774) ▸ w775))) else (if h778 : n ≤ 778 then (if h777 : n ≤ 777 then (if h776 : n ≤ 776 then (la h776 (nl h775) ▸ w776) else (la h777 (nl h776) ▸ w777)) else (la h778 (nl h777) ▸ w778)) else (if h779 : n ≤ 779 then (la h779 (nl h778) ▸ w779) else (la h780 (nl h779) ▸ w780)))) else (if h786 : n ≤ 786 then (if h783 : n ≤ 783 then (if h782 : n ≤ 782 then (if h781 : n ≤ 781 then (la h781 (nl h780) ▸ w781) else (la h782 (nl h781) ▸ w782)) else (la h783 (nl h782) ▸ w783)) else (if h785 : n ≤ 785 then (if h784 : n ≤ 784 then (la h784 (nl h783) ▸ w784) else (la h785 (nl h784) ▸ w785)) else (la h786 (nl h785) ▸ w786))) else (if h789 : n ≤ 789 then (if h788 : n ≤ 788 then (if h787 : n ≤ 787 then (la h787 (nl h786) ▸ w787) else (la h788 (nl h787) ▸ w788)) else (la h789 (nl h788) ▸ w789)) else (if h790 : n ≤ 790 then (la h790 (nl h789) ▸ w790) else (la h791 (nl h790) ▸ w791)))))) else (if h814 : n ≤ 814 then (if h803 : n ≤ 803 then (if h797 : n ≤ 797 then (if h794 : n ≤ 794 then (if h793 : n ≤ 793 then (if h792 : n ≤ 792 then (la h792 (nl h791) ▸ w792) else (la h793 (nl h792) ▸ w793)) else (la h794 (nl h793) ▸ w794)) else (if h796 : n ≤ 796 then (if h795 : n ≤ 795 then (la h795 (nl h794) ▸ w795) else (la h796 (nl h795) ▸ w796)) else (la h797 (nl h796) ▸ w797))) else (if h800 : n ≤ 800 then (if h799 : n ≤ 799 then (if h798 : n ≤ 798 then (la h798 (nl h797) ▸ w798) else (la h799 (nl h798) ▸ w799)) else (la h800 (nl h799) ▸ w800)) else (if h802 : n ≤ 802 then (if h801 : n ≤ 801 then (la h801 (nl h800) ▸ w801) else (la h802 (nl h801) ▸ w802)) else (la h803 (nl h802) ▸ w803)))) else (if h809 : n ≤ 809 then (if h806 : n ≤ 806 then (if h805 : n ≤ 805 then (if h804 : n ≤ 804 then (la h804 (nl h803) ▸ w804) else (la h805 (nl h804) ▸ w805)) else (la h806 (nl h805) ▸ w806)) else (if h808 : n ≤ 808 then (if h807 : n ≤ 807 then (la h807 (nl h806) ▸ w807) else (la h808 (nl h807) ▸ w808)) else (la h809 (nl h808) ▸ w809))) else (if h812 : n ≤ 812 then (if h811 : n ≤ 811 then (if h810 : n ≤ 810 then (la h810 (nl h809) ▸ w810) else (la h811 (nl h810) ▸ w811)) else (la h812 (nl h811) ▸ w812)) else (if h813 : n ≤ 813 then (la h813 (nl h812) ▸ w813) else (la h814 (nl h813) ▸ w814))))) else (if h825 : n ≤ 825 then (if h820 : n ≤ 820 then (if h817 : n ≤ 817 then (if h816 : n ≤ 816 then (if h815 : n ≤ 815 then (la h815 (nl h814) ▸ w815) else (la h816 (nl h815) ▸ w816)) else (la h817 (nl h816) ▸ w817)) else (if h819 : n ≤ 819 then (if h818 : n ≤ 818 then (la h818 (nl h817) ▸ w818) else (la h819 (nl h818) ▸ w819)) else (la h820 (nl h819) ▸ w820))) else (if h823 : n ≤ 823 then (if h822 : n ≤ 822 then (if h821 : n ≤ 821 then (la h821 (nl h820) ▸ w821) else (la h822 (nl h821) ▸ w822)) else (la h823 (nl h822) ▸ w823)) else (if h824 : n ≤ 824 then (la h824 (nl h823) ▸ w824) else (la h825 (nl h824) ▸ w825)))) else (if h831 : n ≤ 831 then (if h828 : n ≤ 828 then (if h827 : n ≤ 827 then (if h826 : n ≤ 826 then (la h826 (nl h825) ▸ w826) else (la h827 (nl h826) ▸ w827)) else (la h828 (nl h827) ▸ w828)) else (if h830 : n ≤ 830 then (if h829 : n ≤ 829 then (la h829 (nl h828) ▸ w829) else (la h830 (nl h829) ▸ w830)) else (la h831 (nl h830) ▸ w831))) else (if h834 : n ≤ 834 then (if h833 : n ≤ 833 then (if h832 : n ≤ 832 then (la h832 (nl h831) ▸ w832) else (la h833 (nl h832) ▸ w833)) else (la h834 (nl h833) ▸ w834)) else (if h835 : n ≤ 835 then (la h835 (nl h834) ▸ w835) else (la b (nl h835) ▸ w836)))))))

private lemma b_837 (n : ℕ) (a : 837 ≤ n) (b : n ≤ 926) : 0 < OMA.S_oeis_a236074.a n :=
  (if h881 : n ≤ 881 then (if h859 : n ≤ 859 then (if h848 : n ≤ 848 then (if h842 : n ≤ 842 then (if h839 : n ≤ 839 then (if h838 : n ≤ 838 then (if h837 : n ≤ 837 then (la h837 a ▸ w837) else (la h838 (nl h837) ▸ w838)) else (la h839 (nl h838) ▸ w839)) else (if h841 : n ≤ 841 then (if h840 : n ≤ 840 then (la h840 (nl h839) ▸ w840) else (la h841 (nl h840) ▸ w841)) else (la h842 (nl h841) ▸ w842))) else (if h845 : n ≤ 845 then (if h844 : n ≤ 844 then (if h843 : n ≤ 843 then (la h843 (nl h842) ▸ w843) else (la h844 (nl h843) ▸ w844)) else (la h845 (nl h844) ▸ w845)) else (if h847 : n ≤ 847 then (if h846 : n ≤ 846 then (la h846 (nl h845) ▸ w846) else (la h847 (nl h846) ▸ w847)) else (la h848 (nl h847) ▸ w848)))) else (if h854 : n ≤ 854 then (if h851 : n ≤ 851 then (if h850 : n ≤ 850 then (if h849 : n ≤ 849 then (la h849 (nl h848) ▸ w849) else (la h850 (nl h849) ▸ w850)) else (la h851 (nl h850) ▸ w851)) else (if h853 : n ≤ 853 then (if h852 : n ≤ 852 then (la h852 (nl h851) ▸ w852) else (la h853 (nl h852) ▸ w853)) else (la h854 (nl h853) ▸ w854))) else (if h857 : n ≤ 857 then (if h856 : n ≤ 856 then (if h855 : n ≤ 855 then (la h855 (nl h854) ▸ w855) else (la h856 (nl h855) ▸ w856)) else (la h857 (nl h856) ▸ w857)) else (if h858 : n ≤ 858 then (la h858 (nl h857) ▸ w858) else (la h859 (nl h858) ▸ w859))))) else (if h870 : n ≤ 870 then (if h865 : n ≤ 865 then (if h862 : n ≤ 862 then (if h861 : n ≤ 861 then (if h860 : n ≤ 860 then (la h860 (nl h859) ▸ w860) else (la h861 (nl h860) ▸ w861)) else (la h862 (nl h861) ▸ w862)) else (if h864 : n ≤ 864 then (if h863 : n ≤ 863 then (la h863 (nl h862) ▸ w863) else (la h864 (nl h863) ▸ w864)) else (la h865 (nl h864) ▸ w865))) else (if h868 : n ≤ 868 then (if h867 : n ≤ 867 then (if h866 : n ≤ 866 then (la h866 (nl h865) ▸ w866) else (la h867 (nl h866) ▸ w867)) else (la h868 (nl h867) ▸ w868)) else (if h869 : n ≤ 869 then (la h869 (nl h868) ▸ w869) else (la h870 (nl h869) ▸ w870)))) else (if h876 : n ≤ 876 then (if h873 : n ≤ 873 then (if h872 : n ≤ 872 then (if h871 : n ≤ 871 then (la h871 (nl h870) ▸ w871) else (la h872 (nl h871) ▸ w872)) else (la h873 (nl h872) ▸ w873)) else (if h875 : n ≤ 875 then (if h874 : n ≤ 874 then (la h874 (nl h873) ▸ w874) else (la h875 (nl h874) ▸ w875)) else (la h876 (nl h875) ▸ w876))) else (if h879 : n ≤ 879 then (if h878 : n ≤ 878 then (if h877 : n ≤ 877 then (la h877 (nl h876) ▸ w877) else (la h878 (nl h877) ▸ w878)) else (la h879 (nl h878) ▸ w879)) else (if h880 : n ≤ 880 then (la h880 (nl h879) ▸ w880) else (la h881 (nl h880) ▸ w881)))))) else (if h904 : n ≤ 904 then (if h893 : n ≤ 893 then (if h887 : n ≤ 887 then (if h884 : n ≤ 884 then (if h883 : n ≤ 883 then (if h882 : n ≤ 882 then (la h882 (nl h881) ▸ w882) else (la h883 (nl h882) ▸ w883)) else (la h884 (nl h883) ▸ w884)) else (if h886 : n ≤ 886 then (if h885 : n ≤ 885 then (la h885 (nl h884) ▸ w885) else (la h886 (nl h885) ▸ w886)) else (la h887 (nl h886) ▸ w887))) else (if h890 : n ≤ 890 then (if h889 : n ≤ 889 then (if h888 : n ≤ 888 then (la h888 (nl h887) ▸ w888) else (la h889 (nl h888) ▸ w889)) else (la h890 (nl h889) ▸ w890)) else (if h892 : n ≤ 892 then (if h891 : n ≤ 891 then (la h891 (nl h890) ▸ w891) else (la h892 (nl h891) ▸ w892)) else (la h893 (nl h892) ▸ w893)))) else (if h899 : n ≤ 899 then (if h896 : n ≤ 896 then (if h895 : n ≤ 895 then (if h894 : n ≤ 894 then (la h894 (nl h893) ▸ w894) else (la h895 (nl h894) ▸ w895)) else (la h896 (nl h895) ▸ w896)) else (if h898 : n ≤ 898 then (if h897 : n ≤ 897 then (la h897 (nl h896) ▸ w897) else (la h898 (nl h897) ▸ w898)) else (la h899 (nl h898) ▸ w899))) else (if h902 : n ≤ 902 then (if h901 : n ≤ 901 then (if h900 : n ≤ 900 then (la h900 (nl h899) ▸ w900) else (la h901 (nl h900) ▸ w901)) else (la h902 (nl h901) ▸ w902)) else (if h903 : n ≤ 903 then (la h903 (nl h902) ▸ w903) else (la h904 (nl h903) ▸ w904))))) else (if h915 : n ≤ 915 then (if h910 : n ≤ 910 then (if h907 : n ≤ 907 then (if h906 : n ≤ 906 then (if h905 : n ≤ 905 then (la h905 (nl h904) ▸ w905) else (la h906 (nl h905) ▸ w906)) else (la h907 (nl h906) ▸ w907)) else (if h909 : n ≤ 909 then (if h908 : n ≤ 908 then (la h908 (nl h907) ▸ w908) else (la h909 (nl h908) ▸ w909)) else (la h910 (nl h909) ▸ w910))) else (if h913 : n ≤ 913 then (if h912 : n ≤ 912 then (if h911 : n ≤ 911 then (la h911 (nl h910) ▸ w911) else (la h912 (nl h911) ▸ w912)) else (la h913 (nl h912) ▸ w913)) else (if h914 : n ≤ 914 then (la h914 (nl h913) ▸ w914) else (la h915 (nl h914) ▸ w915)))) else (if h921 : n ≤ 921 then (if h918 : n ≤ 918 then (if h917 : n ≤ 917 then (if h916 : n ≤ 916 then (la h916 (nl h915) ▸ w916) else (la h917 (nl h916) ▸ w917)) else (la h918 (nl h917) ▸ w918)) else (if h920 : n ≤ 920 then (if h919 : n ≤ 919 then (la h919 (nl h918) ▸ w919) else (la h920 (nl h919) ▸ w920)) else (la h921 (nl h920) ▸ w921))) else (if h924 : n ≤ 924 then (if h923 : n ≤ 923 then (if h922 : n ≤ 922 then (la h922 (nl h921) ▸ w922) else (la h923 (nl h922) ▸ w923)) else (la h924 (nl h923) ▸ w924)) else (if h925 : n ≤ 925 then (la h925 (nl h924) ▸ w925) else (la b (nl h925) ▸ w926)))))))

private lemma b_927 (n : ℕ) (a : 927 ≤ n) (b : n ≤ 1000) : 0 < OMA.S_oeis_a236074.a n :=
  (if h963 : n ≤ 963 then (if h945 : n ≤ 945 then (if h936 : n ≤ 936 then (if h931 : n ≤ 931 then (if h929 : n ≤ 929 then (if h928 : n ≤ 928 then (if h927 : n ≤ 927 then (la h927 a ▸ w927) else (la h928 (nl h927) ▸ w928)) else (la h929 (nl h928) ▸ w929)) else (if h930 : n ≤ 930 then (la h930 (nl h929) ▸ w930) else (la h931 (nl h930) ▸ w931))) else (if h934 : n ≤ 934 then (if h933 : n ≤ 933 then (if h932 : n ≤ 932 then (la h932 (nl h931) ▸ w932) else (la h933 (nl h932) ▸ w933)) else (la h934 (nl h933) ▸ w934)) else (if h935 : n ≤ 935 then (la h935 (nl h934) ▸ w935) else (la h936 (nl h935) ▸ w936)))) else (if h941 : n ≤ 941 then (if h939 : n ≤ 939 then (if h938 : n ≤ 938 then (if h937 : n ≤ 937 then (la h937 (nl h936) ▸ w937) else (la h938 (nl h937) ▸ w938)) else (la h939 (nl h938) ▸ w939)) else (if h940 : n ≤ 940 then (la h940 (nl h939) ▸ w940) else (la h941 (nl h940) ▸ w941))) else (if h943 : n ≤ 943 then (if h942 : n ≤ 942 then (la h942 (nl h941) ▸ w942) else (la h943 (nl h942) ▸ w943)) else (if h944 : n ≤ 944 then (la h944 (nl h943) ▸ w944) else (la h945 (nl h944) ▸ w945))))) else (if h954 : n ≤ 954 then (if h950 : n ≤ 950 then (if h948 : n ≤ 948 then (if h947 : n ≤ 947 then (if h946 : n ≤ 946 then (la h946 (nl h945) ▸ w946) else (la h947 (nl h946) ▸ w947)) else (la h948 (nl h947) ▸ w948)) else (if h949 : n ≤ 949 then (la h949 (nl h948) ▸ w949) else (la h950 (nl h949) ▸ w950))) else (if h952 : n ≤ 952 then (if h951 : n ≤ 951 then (la h951 (nl h950) ▸ w951) else (la h952 (nl h951) ▸ w952)) else (if h953 : n ≤ 953 then (la h953 (nl h952) ▸ w953) else (la h954 (nl h953) ▸ w954)))) else (if h959 : n ≤ 959 then (if h957 : n ≤ 957 then (if h956 : n ≤ 956 then (if h955 : n ≤ 955 then (la h955 (nl h954) ▸ w955) else (la h956 (nl h955) ▸ w956)) else (la h957 (nl h956) ▸ w957)) else (if h958 : n ≤ 958 then (la h958 (nl h957) ▸ w958) else (la h959 (nl h958) ▸ w959))) else (if h961 : n ≤ 961 then (if h960 : n ≤ 960 then (la h960 (nl h959) ▸ w960) else (la h961 (nl h960) ▸ w961)) else (if h962 : n ≤ 962 then (la h962 (nl h961) ▸ w962) else (la h963 (nl h962) ▸ w963)))))) else (if h982 : n ≤ 982 then (if h973 : n ≤ 973 then (if h968 : n ≤ 968 then (if h966 : n ≤ 966 then (if h965 : n ≤ 965 then (if h964 : n ≤ 964 then (la h964 (nl h963) ▸ w964) else (la h965 (nl h964) ▸ w965)) else (la h966 (nl h965) ▸ w966)) else (if h967 : n ≤ 967 then (la h967 (nl h966) ▸ w967) else (la h968 (nl h967) ▸ w968))) else (if h971 : n ≤ 971 then (if h970 : n ≤ 970 then (if h969 : n ≤ 969 then (la h969 (nl h968) ▸ w969) else (la h970 (nl h969) ▸ w970)) else (la h971 (nl h970) ▸ w971)) else (if h972 : n ≤ 972 then (la h972 (nl h971) ▸ w972) else (la h973 (nl h972) ▸ w973)))) else (if h978 : n ≤ 978 then (if h976 : n ≤ 976 then (if h975 : n ≤ 975 then (if h974 : n ≤ 974 then (la h974 (nl h973) ▸ w974) else (la h975 (nl h974) ▸ w975)) else (la h976 (nl h975) ▸ w976)) else (if h977 : n ≤ 977 then (la h977 (nl h976) ▸ w977) else (la h978 (nl h977) ▸ w978))) else (if h980 : n ≤ 980 then (if h979 : n ≤ 979 then (la h979 (nl h978) ▸ w979) else (la h980 (nl h979) ▸ w980)) else (if h981 : n ≤ 981 then (la h981 (nl h980) ▸ w981) else (la h982 (nl h981) ▸ w982))))) else (if h991 : n ≤ 991 then (if h987 : n ≤ 987 then (if h985 : n ≤ 985 then (if h984 : n ≤ 984 then (if h983 : n ≤ 983 then (la h983 (nl h982) ▸ w983) else (la h984 (nl h983) ▸ w984)) else (la h985 (nl h984) ▸ w985)) else (if h986 : n ≤ 986 then (la h986 (nl h985) ▸ w986) else (la h987 (nl h986) ▸ w987))) else (if h989 : n ≤ 989 then (if h988 : n ≤ 988 then (la h988 (nl h987) ▸ w988) else (la h989 (nl h988) ▸ w989)) else (if h990 : n ≤ 990 then (la h990 (nl h989) ▸ w990) else (la h991 (nl h990) ▸ w991)))) else (if h996 : n ≤ 996 then (if h994 : n ≤ 994 then (if h993 : n ≤ 993 then (if h992 : n ≤ 992 then (la h992 (nl h991) ▸ w992) else (la h993 (nl h992) ▸ w993)) else (la h994 (nl h993) ▸ w994)) else (if h995 : n ≤ 995 then (la h995 (nl h994) ▸ w995) else (la h996 (nl h995) ▸ w996))) else (if h998 : n ≤ 998 then (if h997 : n ≤ 997 then (la h997 (nl h996) ▸ w997) else (la h998 (nl h997) ▸ w998)) else (if h999 : n ≤ 999 then (la h999 (nl h998) ▸ w999) else (la b (nl h999) ▸ w1000)))))))

theorem OMA.solution : OMA.R_oeis_a236074_R1.H1 := by
  intro n a b
  exact (if m566 : n ≤ 566 then (if m386 : n ≤ 386 then (if m296 : n ≤ 296 then (if m206 : n ≤ 206 then b_117 n a m206 else b_207 n (nl m206) m296) else b_297 n (nl m296) m386) else (if m476 : n ≤ 476 then b_387 n (nl m386) m476 else b_477 n (nl m476) m566)) else (if m836 : n ≤ 836 then (if m746 : n ≤ 746 then (if m656 : n ≤ 656 then b_567 n (nl m566) m656 else b_657 n (nl m656) m746) else b_747 n (nl m746) m836) else (if m926 : n ≤ 926 then b_837 n (nl m836) m926 else b_927 n (nl m926) b)))
