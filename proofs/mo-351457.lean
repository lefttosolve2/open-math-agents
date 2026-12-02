import OMAStatements.S_mo_351457
import Mathlib

namespace OMA.S_mo_351457

private def sumDiv1 (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumDiv1 n k + (k + 1) * (n / (k + 1))

private def sumDiv2 (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 =>
    let hi := n / (q + 1)
    sumDiv2 n m q + (hi * (hi + 1) / 2 - m * (m + 1) / 2)

private def fastS (n : ℕ) : ℕ :=
  let m := min 47 n
  n * n - (sumDiv1 n m + sumDiv2 n m (n / (m + 1)))

private lemma sumDiv1_eq (n m : ℕ) :
    sumDiv1 n m = ∑ k ∈ Finset.Icc 1 m, k * (n / k) := by
  induction m with
  | zero => simp [sumDiv1]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← ih]
    simp [sumDiv1, add_comm]

private lemma sumDiv2_eq (n m r : ℕ) :
    sumDiv2 n m r = ∑ q ∈ Finset.Icc 1 r, ((n / q) * (n / q + 1) / 2 - m * (m + 1) / 2) := by
  induction r with
  | zero => simp [sumDiv2]
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← ih]
    simp [sumDiv2, add_comm]

private lemma sum_Icc_one (k : ℕ) : ∑ i ∈ Finset.Icc 1 k, i = k * (k + 1) / 2 := by
  have h2 : 2 * ∑ i ∈ Finset.Icc 1 k, i = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      ring
  omega

private lemma sum_Icc_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc (a + 1) b, i = b * (b + 1) / 2 - a * (a + 1) / 2 := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hsum : ∑ i ∈ Finset.Icc 1 b, i =
      (∑ i ∈ Finset.Icc 1 a, i) + ∑ i ∈ Finset.Icc (a + 1) b, i := by
    rw [hunion, Finset.sum_union hdisj]
  rw [sum_Icc_one, sum_Icc_one] at hsum
  omega

private lemma S_eq_fastS (n : ℕ) : S n = fastS n := by
  set m := min 47 n with hmdef
  have hmn : m ≤ n := min_le_right 47 n
  have hmod : S n + ∑ k ∈ Finset.Icc 1 n, k * (n / k) = n * n := by
    rw [S, ← Finset.sum_add_distrib]
    have heq : ∀ k ∈ Finset.Icc 1 n, n % k + k * (n / k) = n := fun k _ => by
      rw [add_comm]; exact Nat.div_add_mod n k
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hsplit : ∑ k ∈ Finset.Icc 1 n, k * (n / k) =
      sumDiv1 n m + ∑ k ∈ Finset.Icc (m + 1) n, k * (n / k) := by
    have hunion : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hunion, Finset.sum_union hdisj, sumDiv1_eq]
  have htail : ∑ k ∈ Finset.Icc (m + 1) n, k * (n / k) = sumDiv2 n m (n / (m + 1)) := by
    set A := Finset.Icc (m + 1) n
    set B := Finset.Icc 1 (n / (m + 1))
    have hlhs : ∑ k ∈ A, k * (n / k) = ∑ k ∈ A, ∑ q ∈ B, if k * q ≤ n then k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [A, Finset.mem_Icc] at hk
      rw [← Finset.sum_filter]
      have hfilt : B.filter (fun q => k * q ≤ n) = Finset.Icc 1 (n / k) := by
        ext q
        simp only [B, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hq1, _⟩, hkq⟩
          exact ⟨hq1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])⟩
        · rintro ⟨hq1, hqk⟩
          have hkq : k * q ≤ n := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le (by omega)).mp hqk
          have hqm : q ≤ n / (m + 1) := le_trans hqk (Nat.div_le_div_left hk.1 (by omega))
          exact ⟨⟨hq1, hqm⟩, hkq⟩
      rw [hfilt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_comm]
    have hrhs : sumDiv2 n m (n / (m + 1)) = ∑ q ∈ B, ∑ k ∈ A, if k * q ≤ n then k else 0 := by
      rw [sumDiv2_eq]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [B, Finset.mem_Icc] at hq
      rw [← Finset.sum_filter]
      have hmq : m ≤ n / q := by
        have h1 : (m + 1) * q ≤ n := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega)).mp hq.2
        have h2 : m + 1 ≤ n / q := (Nat.le_div_iff_mul_le (by omega)).mpr h1
        omega
      have hfilt : A.filter (fun k => k * q ≤ n) = Finset.Icc (m + 1) (n / q) := by
        ext k
        simp only [A, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk1, _⟩, hkq⟩
          exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr hkq⟩
        · rintro ⟨hk1, hkq⟩
          exact ⟨⟨hk1, le_trans hkq (Nat.div_le_self n q)⟩,
            (Nat.le_div_iff_mul_le (by omega)).mp hkq⟩
      rw [hfilt, sum_Icc_sub hmq]
    rw [hlhs, hrhs, Finset.sum_comm]
  have hfast : fastS n = n * n - (sumDiv1 n m + sumDiv2 n m (n / (m + 1))) := by
    rw [fastS, ← hmdef]
  rw [hfast]
  omega

private def noDivUpTo (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (n % (d + 2) != 0) && noDivUpTo n (d + 1)

private lemma noDivUpTo_iff (n k : ℕ) :
    noDivUpTo n k = true ↔ ∀ d, 2 ≤ d → d ≤ k → ¬ (d ∣ n) := by
  induction k with
  | zero =>
    simp only [noDivUpTo, true_iff]
    intro d hd1 hd2; omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [noDivUpTo, true_iff]
      intro d hd1 hd2; omega
    | succ k =>
      change ((n % (k + 2) != 0) && noDivUpTo n (k + 1)) = true ↔ _
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ih]
      constructor
      · rintro ⟨hmod, hprev⟩ d hd2 hdk hdvd
        by_cases hdeq : d = k + 2
        · subst hdeq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact hprev d hd2 (by omega) hdvd
      · intro hall
        refine ⟨?_, fun d hd2 hdk => hall d hd2 (by omega)⟩
        intro hmod
        exact hall (k + 2) (by omega) le_rfl (Nat.dvd_of_mod_eq_zero hmod)

private def fastPrime (n : ℕ) : Bool :=
  Nat.ble 2 n && noDivUpTo n (min 46 (n - 1))

private lemma fastPrime_iff {n : ℕ} (hn : n ≤ 2161) : fastPrime n = true ↔ n.Prime := by
  simp only [fastPrime, Bool.and_eq_true, Nat.ble_eq, noDivUpTo_iff]
  constructor
  · rintro ⟨hn2, hnodiv⟩
    rw [Nat.prime_def_minFac]
    refine ⟨hn2, ?_⟩
    by_contra hne
    have hnp : ¬ n.Prime := fun hp => hne hp.minFac_eq
    have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hm46 : n.minFac ≤ 46 := by nlinarith
    have hmlt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
    exact hnodiv n.minFac hmp.two_le (le_min hm46 (by omega)) hmdvd
  · intro hp
    refine ⟨hp.two_le, fun d hd2 hdle hdvd => ?_⟩
    have hdn : d ≤ n - 1 := le_trans hdle (min_le_right 46 (n - 1))
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · omega

private def checkOne (p : ℕ) : Bool :=
  if Nat.ble p 2161 then
    let lhs := fastPrime p && (fastS p % p == 0)
    let rhs := (p == 2) || (p == 11) || (p == 17) || (p == 2161)
    lhs == rhs
  else true

private def checkTree (base : ℕ) : ℕ → Bool
  | 0 => checkOne base
  | d + 1 => checkTree base d && checkTree (base + 2 ^ d) d

private lemma checkTree_spec (d : ℕ) :
    ∀ base, checkTree base d = true → ∀ j < 2 ^ d, checkOne (base + j) = true := by
  induction d with
  | zero =>
    intro base h j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [checkTree] using h
  | succ d ih =>
    intro base h j hj
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : j < 2 ^ d
    · exact ih base h.1 j hlt
    · have hj' : j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
      have heq : base + 2 ^ d + (j - 2 ^ d) = base + j := by omega
      simpa [heq] using ih (base + 2 ^ d) h.2 (j - 2 ^ d) hj'

private lemma ct0 : checkTree 0 9 = true := rfl
private lemma ct1 : checkTree 512 9 = true := rfl
private lemma ct2 : checkTree 1024 9 = true := rfl
private lemma ct3 : checkTree 1536 9 = true := rfl
private lemma ct4 : checkTree 2048 7 = true := rfl

private lemma gcd_gt_one_iff_mod_zero {p k : ℕ} (hp : p.Prime) :
    1 < Nat.gcd p k ↔ k % p = 0 := by
  constructor
  · intro h
    have hd : Nat.gcd p k ∣ p := Nat.gcd_dvd_left p k
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · omega
    · have hpk : p ∣ k := by rw [← hp']; exact Nat.gcd_dvd_right p k
      exact Nat.mod_eq_zero_of_dvd hpk
  · intro h
    have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero h
    rw [Nat.gcd_eq_left hpk]
    exact hp.one_lt

private theorem p_main : ∀ p ≤ 2161,
    (p.Prime ∧ 1 < Nat.gcd p (S p)) ↔ p ∈ ({2, 11, 17, 2161} : Finset ℕ) := by
  intro p hp
  have hchk : checkOne p = true := by
    by_cases h0 : p < 512
    · simpa using checkTree_spec 9 0 ct0 p (by norm_num; omega)
    · by_cases h1 : p < 1024
      · simpa [show 512 + (p - 512) = p by omega] using
          checkTree_spec 9 512 ct1 (p - 512) (by norm_num; omega)
      · by_cases h2 : p < 1536
        · simpa [show 1024 + (p - 1024) = p by omega] using
            checkTree_spec 9 1024 ct2 (p - 1024) (by norm_num; omega)
        · by_cases h3 : p < 2048
          · simpa [show 1536 + (p - 1536) = p by omega] using
              checkTree_spec 9 1536 ct3 (p - 1536) (by norm_num; omega)
          · simpa [show 2048 + (p - 2048) = p by omega] using
              checkTree_spec 7 2048 ct4 (p - 2048) (by norm_num; omega)
  have hble : Nat.ble p 2161 = true := Nat.ble_eq.mpr hp
  simp only [checkOne, hble, ↓reduceIte, beq_iff_eq] at hchk
  have hiff : (fastPrime p && (fastS p % p == 0)) = true ↔
      ((p == 2) || (p == 11) || (p == 17) || (p == 2161)) = true := by
    rw [hchk]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, fastPrime_iff hp, ← S_eq_fastS] at hiff
  have hiff' : (p.Prime ∧ 1 < Nat.gcd p (S p)) ↔ (p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 2161) := by
    rw [← or_assoc, ← or_assoc, ← hiff]
    exact ⟨fun ⟨hpr, hg⟩ => ⟨hpr, (gcd_gt_one_iff_mod_zero hpr).mp hg⟩,
      fun ⟨hpr, hm⟩ => ⟨hpr, (gcd_gt_one_iff_mod_zero hpr).mpr hm⟩⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hiff'

end OMA.S_mo_351457

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := OMA.S_mo_351457.p_main
