import OMAReductions.R_oeis_a134143_R1
import Mathlib

/-!
# Proof of `oeis-a134143.R1.H1`: Positive Representation Counts for `3 ≤ n ≤ 2000`

Proves that for every `n` with `3 ≤ n ≤ 2000`, there exist `1 ≤ i ≤ j < n` such that
`twinPrimeSum i + twinPrimeSum j = twinPrimeSum n`, hence `0 < countRepresentations n`.

Architecture:
1. Let `Q` be the product of all 80 primes in `[5, 421]`. For every `n ∈ [427, 182029]`
   coprime to `6`, `n.Prime ↔ Nat.gcd n Q = 1` (proved symbolically via `Nat.minFac`).
2. Evaluate `Nat.gcd n Q` in the kernel via a structural fuel-bounded Euclidean algorithm
   `gcdResult 28 n (Q % n)` using pure GMP `Nat.mod` (avoiding well-founded recursion).
3. Count all twin pairs `6*j ± 1` for `j ∈ [72, 30339)` using binary-split `countPow2`
   chunks of size at most `2^10 = 1024`, proving `#{m ≤ 182027 | m.Prime ∧ (m+2).Prime} = 2000`.
4. Store the first 2000 twin primes and 1998 witness pairs in LSB-indexed balanced binary
   trees, verify monotonicity, twin primality, and the sum identity via `checkPow2`,
   deduce `Nat.nth IsTwin k = twinAt k` for `k < 2000`, and close `H1`.
-/

namespace OMA_A134143_H1

open OMA.S_oeis_a134143

private inductive BTree (α : Type) where
  | L : α → BTree α
  | N : BTree α → BTree α → BTree α

open BTree

private def BTree.get {α : Type} : BTree α → ℕ → α
  | L v, _ => v
  | N l r, k => if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)

private def primes421 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]

private def Q : ℕ := 490437810900415649721880757050595325181392107342901360663706972431793582425459299180223491261759246120594138823964370497164145014332791313212050724143247193054426830981565

private lemma Q_eq_prod : primes421.prod = Q := by rfl

private def gcdResult : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => if b == 0 then a else gcdResult k b (a % b)

private lemma gcdResult_eq : ∀ k a b, 0 < gcdResult k a b → gcdResult k a b = Nat.gcd a b
  | 0, _, _, h => by simp [gcdResult] at h
  | k + 1, a, b, h => by
    unfold gcdResult at h ⊢
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb] at h ⊢
      rw [gcdResult_eq k b (a % b) h, Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm]

private lemma gcd_Q_eq_of_gcdResult {n : ℕ} (h : 0 < gcdResult 28 n (Q % n)) :
    gcdResult 28 n (Q % n) = Nat.gcd n Q := by
  rw [gcdResult_eq 28 n (Q % n) h, Nat.gcd_comm n (Q % n), ← Nat.gcd_rec n Q]

private def checkSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => if n < q * q then true else if n % q == 0 then false else checkSmallDiv n qs

private def isPrime426B (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else checkSmallDiv n primes421

private def isPrimeBigB (n : ℕ) : Bool :=
  if n < 427 then isPrime426B n
  else if n % 2 == 0 || n % 3 == 0 then false
  else gcdResult 28 n (Q % n) == 1

private def isTwinFastB (m : ℕ) : Bool := isPrimeBigB m && isPrimeBigB (m + 2)

private def twinCodeBig (j : ℕ) : ℕ :=
  let m := 6 * j - 1
  let g1 := gcdResult 28 m (Q % m)
  if g1 == 0 then 100000
  else if g1 == 1 then
    let g2 := gcdResult 28 (m + 2) (Q % (m + 2))
    if g2 == 0 then 100000 else if g2 == 1 then 1 else 0
  else 0

private def countPow2 : ℕ → ℕ → ℕ
  | 0, start => twinCodeBig start
  | d + 1, start => countPow2 d start + countPow2 d (start + 2 ^ d)

private def primes21 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def isPrime426Fast (n : ℕ) : Bool :=
  n ∈ primes21 || (decide (2 ≤ n) && primes21.all (fun q => n % q != 0))

private lemma mem_primes21_prime : ∀ q ∈ primes21, q.Prime ∧ q ≤ 19 := by
  decide

private lemma prime_le_20_mem : ∀ p : Fin 21, p.val.Prime → p.val ∈ primes21 := by
  decide

private lemma isPrime426Fast_iff {n : ℕ} (hn : n ≤ 426) : isPrime426Fast n = true ↔ n.Prime := by
  unfold isPrime426Fast
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro (hmem | ⟨h2, hall⟩)
    · exact (mem_primes21_prime n hmem).1
    · by_contra hnp
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hle20 : n.minFac ≤ 20 := by nlinarith
      have hmem : n.minFac ∈ primes21 := prime_le_20_mem ⟨n.minFac, by omega⟩ hp
      exact hall n.minFac hmem (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hnp
    by_cases hmem : n ∈ primes21
    · exact Or.inl hmem
    · right
      refine ⟨hnp.two_le, fun q hq hmod => ?_⟩
      obtain ⟨hqP, _⟩ := mem_primes21_prime q hq
      have hqn : q = n := (hnp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod)).resolve_left hqP.ne_one
      exact hmem (hqn ▸ hq)

private lemma mem_primes421_props : ∀ q ∈ primes421, q.Prime ∧ 5 ≤ q ∧ q ≤ 421 := by
  have h : primes421.all (fun q => isPrime426Fast q && decide (5 ≤ q ∧ q ≤ 421)) = true := by rfl
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨(isPrime426Fast_iff (by omega)).mp h1.1, h1.2.1, h1.2.2⟩

private def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => f start
  | d + 1, start => checkPow2 f d start && checkPow2 f d (start + 2 ^ d)

private lemma checkPow2_spec (f : ℕ → Bool) : ∀ d start, checkPow2 f d start = true →
    ∀ k, start ≤ k → k < start + 2 ^ d → f k = true
  | 0, start, h, k, h1, h2 => by
    have hk : k = start := by simp at h2; omega
    exact hk ▸ h
  | d + 1, start, h, k, h1, h2 => by
    simp only [checkPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : k < start + 2 ^ d
    · exact checkPow2_spec f d start h.1 k h1 hlt
    · exact checkPow2_spec f d (start + 2 ^ d) h.2 k (by omega) (by omega)

private def chkPrimeMem426 (p : ℕ) : Bool :=
  if p < 427 then !isPrime426Fast p || decide (p = 2 ∨ p = 3 ∨ p ∈ primes421) else true

private def chkPrimeEq426 (n : ℕ) : Bool :=
  if n < 427 then isPrime426B n == isPrime426Fast n else true

private lemma chkPrimeMem426_ok : checkPow2 chkPrimeMem426 9 0 = true := by rfl

private lemma chkPrimeEq426_ok : checkPow2 chkPrimeEq426 9 0 = true := by rfl

private lemma prime_le_426_mem : ∀ p : Fin 427, p.val.Prime → p.val = 2 ∨ p.val = 3 ∨ p.val ∈ primes421 := by
  intro p hp
  have h1 := checkPow2_spec chkPrimeMem426 9 0 chkPrimeMem426_ok p.val (by omega) (by omega)
  simp only [chkPrimeMem426, if_pos p.isLt, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  have hfast : isPrime426Fast p.val = true := (isPrime426Fast_iff (by omega)).mpr hp
  rcases h1 with hf | hok
  · rw [hfast] at hf; simp at hf
  · exact hok

private lemma isPrime426B_iff : ∀ n : Fin 427, isPrime426B n.val = true ↔ n.val.Prime := by
  intro n
  have h1 := checkPow2_spec chkPrimeEq426 9 0 chkPrimeEq426_ok n.val (by omega) (by omega)
  simp only [chkPrimeEq426, if_pos n.isLt, beq_iff_eq] at h1
  rw [h1]
  exact isPrime426Fast_iff (by omega)

private lemma dvd_list_prod_prime {p : ℕ} (hp : p.Prime) : ∀ {l : List ℕ}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => absurd (Nat.eq_one_of_dvd_one h) hp.ne_one
  | a :: as, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | has
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨q, hq, hd⟩ := dvd_list_prod_prime hp has
      exact ⟨q, List.mem_cons_of_mem a hq, hd⟩

private lemma prime_iff_gcd_Q {n : ℕ} (hlo : 427 ≤ n) (hhi : n ≤ 182029)
    (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) : n.Prime ↔ Nat.gcd n Q = 1 := by
  constructor
  · intro hn
    by_contra hne
    have hd_dvd : Nat.gcd n Q ∣ n := Nat.gcd_dvd_left n Q
    have hd_eq : Nat.gcd n Q = n := (hn.eq_one_or_self_of_dvd _ hd_dvd).resolve_left hne
    have hnQ : n ∣ primes421.prod := by rw [Q_eq_prod, ← hd_eq]; exact Nat.gcd_dvd_right n Q
    obtain ⟨q, hq, hnq⟩ := dvd_list_prod_prime hn hnQ
    obtain ⟨hqP, _, hq421⟩ := mem_primes421_props q hq
    have hnq_eq : n = q := (hqP.eq_one_or_self_of_dvd n hnq).resolve_left hn.ne_one
    omega
  · intro hgcd
    by_contra hnp
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hle426 : n.minFac ≤ 426 := by nlinarith
    have hcases := prime_le_426_mem ⟨n.minFac, by omega⟩ hp
    rcases hcases with h2' | h3' | hmem
    · exact h2 (h2' ▸ hp_dvd)
    · exact h3 (h3' ▸ hp_dvd)
    · have hpQ : n.minFac ∣ Q := by rw [← Q_eq_prod]; exact List.dvd_prod hmem
      have hp1 : n.minFac ∣ 1 := hgcd ▸ Nat.dvd_gcd hp_dvd hpQ
      exact hp.ne_one (Nat.eq_one_of_dvd_one hp1)

private lemma prime_of_isPrimeBigB {n : ℕ} (hhi : n ≤ 182029) (h : isPrimeBigB n = true) : n.Prime := by
  unfold isPrimeBigB at h
  split_ifs at h with hlt h23
  · exact (isPrime426B_iff ⟨n, hlt⟩).mp h
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23
    rw [beq_iff_eq] at h
    have hpos : 0 < gcdResult 28 n (Q % n) := by omega
    have hgcd : Nat.gcd n Q = 1 := (gcd_Q_eq_of_gcdResult hpos).symm.trans h
    exact (prime_iff_gcd_Q (by omega) hhi (fun hd => h23.1 (Nat.mod_eq_zero_of_dvd hd))
      (fun hd => h23.2 (Nat.mod_eq_zero_of_dvd hd))).mpr hgcd

private lemma isTwin_of_isTwinFastB {m : ℕ} (hhi : m ≤ 182027) (h : isTwinFastB m = true) :
    m.Prime ∧ (m + 2).Prime := by
  unfold isTwinFastB at h
  rw [Bool.and_eq_true] at h
  exact ⟨prime_of_isPrimeBigB (by omega) h.1, prime_of_isPrimeBigB (by omega) h.2⟩

private lemma twinCodeBig_spec {j : ℕ} (hjlo : 72 ≤ j) (hjhi : j ≤ 30338)
    (hlt : twinCodeBig j < 100000) :
    twinCodeBig j = if (6 * j - 1).Prime ∧ (6 * j + 1).Prime then 1 else 0 := by
  unfold twinCodeBig at hlt ⊢
  dsimp only at hlt ⊢
  set m := 6 * j - 1
  have hm2_eq : m + 2 = 6 * j + 1 := by omega
  have h1_iff : m.Prime ↔ Nat.gcd m Q = 1 := prime_iff_gcd_Q (by omega) (by omega)
    (fun h => by obtain ⟨k, hk⟩ := h; omega) (fun h => by obtain ⟨k, hk⟩ := h; omega)
  have h2_iff : (m + 2).Prime ↔ Nat.gcd (m + 2) Q = 1 := prime_iff_gcd_Q (by omega) (by omega)
    (fun h => by obtain ⟨k, hk⟩ := h; omega) (fun h => by obtain ⟨k, hk⟩ := h; omega)
  set g1 := gcdResult 28 m (Q % m)
  by_cases hg1_0 : g1 = 0
  · rw [if_pos (beq_iff_eq.mpr hg1_0)] at hlt; omega
  · have hg1_eq : g1 = Nat.gcd m Q := gcd_Q_eq_of_gcdResult (by omega)
    rw [if_neg (by simp [hg1_0])] at hlt ⊢
    by_cases hg1_1 : g1 = 1
    · rw [if_pos (beq_iff_eq.mpr hg1_1)] at hlt ⊢
      have hmP : m.Prime := h1_iff.mpr (hg1_eq.symm.trans hg1_1)
      set g2 := gcdResult 28 (m + 2) (Q % (m + 2))
      by_cases hg2_0 : g2 = 0
      · rw [if_pos (beq_iff_eq.mpr hg2_0)] at hlt; omega
      · have hg2_eq : g2 = Nat.gcd (m + 2) Q := gcd_Q_eq_of_gcdResult (by omega)
        rw [if_neg (by simp [hg2_0])] at hlt ⊢
        by_cases hg2_1 : g2 = 1
        · rw [if_pos (beq_iff_eq.mpr hg2_1)]
          have hm2P : (6 * j + 1).Prime := hm2_eq ▸ h2_iff.mpr (hg2_eq.symm.trans hg2_1)
          simp only [hmP, hm2P, and_self, ↓reduceIte]
        · rw [if_neg (by simp [hg2_1])]
          have hm2NP : ¬ (6 * j + 1).Prime := fun hp => hg2_1 (hg2_eq.trans (h2_iff.mp (hm2_eq.symm ▸ hp)))
          simp only [hm2NP, and_false, ↓reduceIte]
    · rw [if_neg (by simp [hg1_1])]
      have hmNP : ¬ m.Prime := fun hp => hg1_1 (hg1_eq.trans (h1_iff.mp hp))
      simp only [hmNP, false_and, ↓reduceIte]

open Classical in
private lemma countPow2_spec : ∀ d start, 72 ≤ start → start + 2 ^ d ≤ 30339 →
    countPow2 d start < 100000 →
    ((Finset.Ico start (start + 2 ^ d)).filter (fun j => (6 * j - 1).Prime ∧ (6 * j + 1).Prime)).card =
      countPow2 d start
  | 0, start, hlo, hhi, hlt => by
    simp only [countPow2, pow_zero] at hlt ⊢
    rw [twinCodeBig_spec hlo (by omega) hlt]
    have hico : Finset.Ico start (start + 1) = {start} := by ext x; simp
    rw [hico, Finset.filter_singleton]
    split_ifs <;> simp
  | d + 1, start, hlo, hhi, hlt => by
    simp only [countPow2] at hlt ⊢
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hu : Finset.Ico start (start + 2 ^ (d + 1)) =
        Finset.Ico start (start + 2 ^ d) ∪ Finset.Ico (start + 2 ^ d) (start + 2 ^ d + 2 ^ d) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Ico start (start + 2 ^ d)) (Finset.Ico (start + 2 ^ d) (start + 2 ^ d + 2 ^ d)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [countPow2_spec d start hlo (by omega) (by omega),
        countPow2_spec d (start + 2 ^ d) (by omega) (by omega) (by omega)]

private def isTwinSmallB (j : ℕ) : Bool :=
  isPrime426B (6 * j - 1) && isPrime426B (6 * j + 1)

private def countSmall : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => countSmall k (if isTwinSmallB (k + 1) then acc + 1 else acc)

private lemma countSmall_spec : ∀ n acc,
    countSmall n acc = acc + ((Finset.Ico 1 (n + 1)).filter (fun j => isTwinSmallB j = true)).card
  | 0, acc => by simp [countSmall]
  | k + 1, acc => by
    rw [countSmall, countSmall_spec k]
    have hsplit : Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnm : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
    rw [hsplit, Finset.filter_insert]
    by_cases h : isTwinSmallB (k + 1) = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (fun hm => hnm (Finset.mem_filter.mp hm).1)]; omega
    · rw [if_neg h, if_neg h]

private lemma countSmall_71 : countSmall 71 0 = 21 := by rfl

open Classical in
private lemma count_small_twins : ((Finset.Ico 1 72).filter (fun j => (6 * j - 1).Prime ∧ (6 * j + 1).Prime)).card = 21 := by
  have heq : (Finset.Ico 1 72).filter (fun j => (6 * j - 1).Prime ∧ (6 * j + 1).Prime) =
      (Finset.Ico 1 72).filter (fun j => isTwinSmallB j = true) := by
    apply Finset.filter_congr
    intro j hj
    simp only [Finset.mem_Ico] at hj
    by_cases h71 : j = 71
    · subst h71
      have h1 : ¬ (6 * 71 - 1).Prime := fun h => by
        have := (h.eq_one_or_self_of_dvd 5 (by decide)).resolve_left (by decide); omega
      have h2 : isTwinSmallB 71 = false := by rfl
      simp [h1, h2]
    · simp only [isTwinSmallB, Bool.and_eq_true]
      rw [isPrime426B_iff ⟨6 * j - 1, by omega⟩, isPrime426B_iff ⟨6 * j + 1, by omega⟩]
  rw [heq]
  have h := countSmall_spec 71 0
  rw [countSmall_71, zero_add] at h
  convert h.symm

private lemma big_chunk_0 : countPow2 10 72 = 130 := by rfl
private lemma big_chunk_1 : countPow2 10 1096 = 92 := by rfl
private lemma big_chunk_2 : countPow2 10 2120 = 81 := by rfl
private lemma big_chunk_3 : countPow2 10 3144 = 83 := by rfl
private lemma big_chunk_4 : countPow2 10 4168 = 72 := by rfl
private lemma big_chunk_5 : countPow2 10 5192 = 81 := by rfl
private lemma big_chunk_6 : countPow2 10 6216 = 65 := by rfl
private lemma big_chunk_7 : countPow2 10 7240 = 73 := by rfl
private lemma big_chunk_8 : countPow2 10 8264 = 64 := by rfl
private lemma big_chunk_9 : countPow2 10 9288 = 63 := by rfl
private lemma big_chunk_10 : countPow2 10 10312 = 58 := by rfl
private lemma big_chunk_11 : countPow2 10 11336 = 65 := by rfl
private lemma big_chunk_12 : countPow2 10 12360 = 61 := by rfl
private lemma big_chunk_13 : countPow2 10 13384 = 71 := by rfl
private lemma big_chunk_14 : countPow2 10 14408 = 61 := by rfl
private lemma big_chunk_15 : countPow2 10 15432 = 69 := by rfl
private lemma big_chunk_16 : countPow2 10 16456 = 62 := by rfl
private lemma big_chunk_17 : countPow2 10 17480 = 55 := by rfl
private lemma big_chunk_18 : countPow2 10 18504 = 61 := by rfl
private lemma big_chunk_19 : countPow2 10 19528 = 67 := by rfl
private lemma big_chunk_20 : countPow2 10 20552 = 55 := by rfl
private lemma big_chunk_21 : countPow2 10 21576 = 59 := by rfl
private lemma big_chunk_22 : countPow2 10 22600 = 54 := by rfl
private lemma big_chunk_23 : countPow2 10 23624 = 50 := by rfl
private lemma big_chunk_24 : countPow2 10 24648 = 70 := by rfl
private lemma big_chunk_25 : countPow2 10 25672 = 60 := by rfl
private lemma big_chunk_26 : countPow2 10 26696 = 50 := by rfl
private lemma big_chunk_27 : countPow2 10 27720 = 47 := by rfl
private lemma big_chunk_28 : countPow2 10 28744 = 62 := by rfl
private lemma big_chunk_29 : countPow2 9 29768 = 31 := by rfl
private lemma big_chunk_30 : countPow2 5 30280 = 2 := by rfl
private lemma big_chunk_31 : countPow2 4 30312 = 2 := by rfl
private lemma big_chunk_32 : countPow2 3 30328 = 1 := by rfl
private lemma big_chunk_33 : countPow2 1 30336 = 0 := by rfl
private lemma big_chunk_34 : countPow2 0 30338 = 1 := by rfl

open Classical in
private lemma count_Ico_twins : ((Finset.Ico 1 30339).filter (fun j => (6 * j - 1).Prime ∧ (6 * j + 1).Prime)).card = 1999 := by
  let P : ℕ → Prop := fun j => (6 * j - 1).Prime ∧ (6 * j + 1).Prime
  have hjoin : ∀ a b c n1 n2 n3 : ℕ, a ≤ b → b ≤ c → n1 + n2 = n3 →
      ((Finset.Ico a b).filter P).card = n1 → ((Finset.Ico b c).filter P).card = n2 →
      ((Finset.Ico a c).filter P).card = n3 := by
    intro a b c n1 n2 n3 hab hbc hsum h1 h2
    have hu : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
    rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), h1, h2, hsum]
  have hstep : ∀ d st en cnt : ℕ, 72 ≤ st → en = st + 2 ^ d → en ≤ 30339 → cnt < 100000 → countPow2 d st = cnt →
      ((Finset.Ico st en).filter P).card = cnt := by
    intro d st en cnt hlo hen hhi hlt heq
    subst hen
    rw [countPow2_spec d st hlo hhi (heq ▸ hlt), heq]
  have hsmall : ((Finset.Ico 1 72).filter P).card = 21 := by convert count_small_twins
  have c0 : ((Finset.Ico 72 1096).filter P).card = 130 := hstep 10 72 1096 130 (by omega) rfl (by omega) (by omega) big_chunk_0
  have c1 : ((Finset.Ico 1096 2120).filter P).card = 92 := hstep 10 1096 2120 92 (by omega) rfl (by omega) (by omega) big_chunk_1
  have c2 : ((Finset.Ico 2120 3144).filter P).card = 81 := hstep 10 2120 3144 81 (by omega) rfl (by omega) (by omega) big_chunk_2
  have c3 : ((Finset.Ico 3144 4168).filter P).card = 83 := hstep 10 3144 4168 83 (by omega) rfl (by omega) (by omega) big_chunk_3
  have c4 : ((Finset.Ico 4168 5192).filter P).card = 72 := hstep 10 4168 5192 72 (by omega) rfl (by omega) (by omega) big_chunk_4
  have c5 : ((Finset.Ico 5192 6216).filter P).card = 81 := hstep 10 5192 6216 81 (by omega) rfl (by omega) (by omega) big_chunk_5
  have c6 : ((Finset.Ico 6216 7240).filter P).card = 65 := hstep 10 6216 7240 65 (by omega) rfl (by omega) (by omega) big_chunk_6
  have c7 : ((Finset.Ico 7240 8264).filter P).card = 73 := hstep 10 7240 8264 73 (by omega) rfl (by omega) (by omega) big_chunk_7
  have c8 : ((Finset.Ico 8264 9288).filter P).card = 64 := hstep 10 8264 9288 64 (by omega) rfl (by omega) (by omega) big_chunk_8
  have c9 : ((Finset.Ico 9288 10312).filter P).card = 63 := hstep 10 9288 10312 63 (by omega) rfl (by omega) (by omega) big_chunk_9
  have c10 : ((Finset.Ico 10312 11336).filter P).card = 58 := hstep 10 10312 11336 58 (by omega) rfl (by omega) (by omega) big_chunk_10
  have c11 : ((Finset.Ico 11336 12360).filter P).card = 65 := hstep 10 11336 12360 65 (by omega) rfl (by omega) (by omega) big_chunk_11
  have c12 : ((Finset.Ico 12360 13384).filter P).card = 61 := hstep 10 12360 13384 61 (by omega) rfl (by omega) (by omega) big_chunk_12
  have c13 : ((Finset.Ico 13384 14408).filter P).card = 71 := hstep 10 13384 14408 71 (by omega) rfl (by omega) (by omega) big_chunk_13
  have c14 : ((Finset.Ico 14408 15432).filter P).card = 61 := hstep 10 14408 15432 61 (by omega) rfl (by omega) (by omega) big_chunk_14
  have c15 : ((Finset.Ico 15432 16456).filter P).card = 69 := hstep 10 15432 16456 69 (by omega) rfl (by omega) (by omega) big_chunk_15
  have c16 : ((Finset.Ico 16456 17480).filter P).card = 62 := hstep 10 16456 17480 62 (by omega) rfl (by omega) (by omega) big_chunk_16
  have c17 : ((Finset.Ico 17480 18504).filter P).card = 55 := hstep 10 17480 18504 55 (by omega) rfl (by omega) (by omega) big_chunk_17
  have c18 : ((Finset.Ico 18504 19528).filter P).card = 61 := hstep 10 18504 19528 61 (by omega) rfl (by omega) (by omega) big_chunk_18
  have c19 : ((Finset.Ico 19528 20552).filter P).card = 67 := hstep 10 19528 20552 67 (by omega) rfl (by omega) (by omega) big_chunk_19
  have c20 : ((Finset.Ico 20552 21576).filter P).card = 55 := hstep 10 20552 21576 55 (by omega) rfl (by omega) (by omega) big_chunk_20
  have c21 : ((Finset.Ico 21576 22600).filter P).card = 59 := hstep 10 21576 22600 59 (by omega) rfl (by omega) (by omega) big_chunk_21
  have c22 : ((Finset.Ico 22600 23624).filter P).card = 54 := hstep 10 22600 23624 54 (by omega) rfl (by omega) (by omega) big_chunk_22
  have c23 : ((Finset.Ico 23624 24648).filter P).card = 50 := hstep 10 23624 24648 50 (by omega) rfl (by omega) (by omega) big_chunk_23
  have c24 : ((Finset.Ico 24648 25672).filter P).card = 70 := hstep 10 24648 25672 70 (by omega) rfl (by omega) (by omega) big_chunk_24
  have c25 : ((Finset.Ico 25672 26696).filter P).card = 60 := hstep 10 25672 26696 60 (by omega) rfl (by omega) (by omega) big_chunk_25
  have c26 : ((Finset.Ico 26696 27720).filter P).card = 50 := hstep 10 26696 27720 50 (by omega) rfl (by omega) (by omega) big_chunk_26
  have c27 : ((Finset.Ico 27720 28744).filter P).card = 47 := hstep 10 27720 28744 47 (by omega) rfl (by omega) (by omega) big_chunk_27
  have c28 : ((Finset.Ico 28744 29768).filter P).card = 62 := hstep 10 28744 29768 62 (by omega) rfl (by omega) (by omega) big_chunk_28
  have c29 : ((Finset.Ico 29768 30280).filter P).card = 31 := hstep 9 29768 30280 31 (by omega) rfl (by omega) (by omega) big_chunk_29
  have c30 : ((Finset.Ico 30280 30312).filter P).card = 2 := hstep 5 30280 30312 2 (by omega) rfl (by omega) (by omega) big_chunk_30
  have c31 : ((Finset.Ico 30312 30328).filter P).card = 2 := hstep 4 30312 30328 2 (by omega) rfl (by omega) (by omega) big_chunk_31
  have c32 : ((Finset.Ico 30328 30336).filter P).card = 1 := hstep 3 30328 30336 1 (by omega) rfl (by omega) (by omega) big_chunk_32
  have c33 : ((Finset.Ico 30336 30338).filter P).card = 0 := hstep 1 30336 30338 0 (by omega) rfl (by omega) (by omega) big_chunk_33
  have c34 : ((Finset.Ico 30338 30339).filter P).card = 1 := hstep 0 30338 30339 1 (by omega) rfl (by omega) (by omega) big_chunk_34
  have m1_0 : ((Finset.Ico 1 1096).filter P).card = 151 := hjoin 1 72 1096 21 130 151 (by omega) (by omega) rfl hsmall c0
  have m1_1 : ((Finset.Ico 1096 3144).filter P).card = 173 := hjoin 1096 2120 3144 92 81 173 (by omega) (by omega) rfl c1 c2
  have m1_2 : ((Finset.Ico 3144 5192).filter P).card = 155 := hjoin 3144 4168 5192 83 72 155 (by omega) (by omega) rfl c3 c4
  have m1_3 : ((Finset.Ico 5192 7240).filter P).card = 146 := hjoin 5192 6216 7240 81 65 146 (by omega) (by omega) rfl c5 c6
  have m1_4 : ((Finset.Ico 7240 9288).filter P).card = 137 := hjoin 7240 8264 9288 73 64 137 (by omega) (by omega) rfl c7 c8
  have m1_5 : ((Finset.Ico 9288 11336).filter P).card = 121 := hjoin 9288 10312 11336 63 58 121 (by omega) (by omega) rfl c9 c10
  have m1_6 : ((Finset.Ico 11336 13384).filter P).card = 126 := hjoin 11336 12360 13384 65 61 126 (by omega) (by omega) rfl c11 c12
  have m1_7 : ((Finset.Ico 13384 15432).filter P).card = 132 := hjoin 13384 14408 15432 71 61 132 (by omega) (by omega) rfl c13 c14
  have m1_8 : ((Finset.Ico 15432 17480).filter P).card = 131 := hjoin 15432 16456 17480 69 62 131 (by omega) (by omega) rfl c15 c16
  have m1_9 : ((Finset.Ico 17480 19528).filter P).card = 116 := hjoin 17480 18504 19528 55 61 116 (by omega) (by omega) rfl c17 c18
  have m1_10 : ((Finset.Ico 19528 21576).filter P).card = 122 := hjoin 19528 20552 21576 67 55 122 (by omega) (by omega) rfl c19 c20
  have m1_11 : ((Finset.Ico 21576 23624).filter P).card = 113 := hjoin 21576 22600 23624 59 54 113 (by omega) (by omega) rfl c21 c22
  have m1_12 : ((Finset.Ico 23624 25672).filter P).card = 120 := hjoin 23624 24648 25672 50 70 120 (by omega) (by omega) rfl c23 c24
  have m1_13 : ((Finset.Ico 25672 27720).filter P).card = 110 := hjoin 25672 26696 27720 60 50 110 (by omega) (by omega) rfl c25 c26
  have m1_14 : ((Finset.Ico 27720 29768).filter P).card = 109 := hjoin 27720 28744 29768 47 62 109 (by omega) (by omega) rfl c27 c28
  have m1_15 : ((Finset.Ico 29768 30312).filter P).card = 33 := hjoin 29768 30280 30312 31 2 33 (by omega) (by omega) rfl c29 c30
  have m1_16 : ((Finset.Ico 30312 30336).filter P).card = 3 := hjoin 30312 30328 30336 2 1 3 (by omega) (by omega) rfl c31 c32
  have m1_17 : ((Finset.Ico 30336 30339).filter P).card = 1 := hjoin 30336 30338 30339 0 1 1 (by omega) (by omega) rfl c33 c34
  have m2_0 : ((Finset.Ico 1 3144).filter P).card = 324 := hjoin 1 1096 3144 151 173 324 (by omega) (by omega) rfl m1_0 m1_1
  have m2_1 : ((Finset.Ico 3144 7240).filter P).card = 301 := hjoin 3144 5192 7240 155 146 301 (by omega) (by omega) rfl m1_2 m1_3
  have m2_2 : ((Finset.Ico 7240 11336).filter P).card = 258 := hjoin 7240 9288 11336 137 121 258 (by omega) (by omega) rfl m1_4 m1_5
  have m2_3 : ((Finset.Ico 11336 15432).filter P).card = 258 := hjoin 11336 13384 15432 126 132 258 (by omega) (by omega) rfl m1_6 m1_7
  have m2_4 : ((Finset.Ico 15432 19528).filter P).card = 247 := hjoin 15432 17480 19528 131 116 247 (by omega) (by omega) rfl m1_8 m1_9
  have m2_5 : ((Finset.Ico 19528 23624).filter P).card = 235 := hjoin 19528 21576 23624 122 113 235 (by omega) (by omega) rfl m1_10 m1_11
  have m2_6 : ((Finset.Ico 23624 27720).filter P).card = 230 := hjoin 23624 25672 27720 120 110 230 (by omega) (by omega) rfl m1_12 m1_13
  have m2_7 : ((Finset.Ico 27720 30312).filter P).card = 142 := hjoin 27720 29768 30312 109 33 142 (by omega) (by omega) rfl m1_14 m1_15
  have m2_8 : ((Finset.Ico 30312 30339).filter P).card = 4 := hjoin 30312 30336 30339 3 1 4 (by omega) (by omega) rfl m1_16 m1_17
  have m3_0 : ((Finset.Ico 1 7240).filter P).card = 625 := hjoin 1 3144 7240 324 301 625 (by omega) (by omega) rfl m2_0 m2_1
  have m3_1 : ((Finset.Ico 7240 15432).filter P).card = 516 := hjoin 7240 11336 15432 258 258 516 (by omega) (by omega) rfl m2_2 m2_3
  have m3_2 : ((Finset.Ico 15432 23624).filter P).card = 482 := hjoin 15432 19528 23624 247 235 482 (by omega) (by omega) rfl m2_4 m2_5
  have m3_3 : ((Finset.Ico 23624 30312).filter P).card = 372 := hjoin 23624 27720 30312 230 142 372 (by omega) (by omega) rfl m2_6 m2_7
  have m4_0 : ((Finset.Ico 1 15432).filter P).card = 1141 := hjoin 1 7240 15432 625 516 1141 (by omega) (by omega) rfl m3_0 m3_1
  have m4_1 : ((Finset.Ico 15432 30312).filter P).card = 854 := hjoin 15432 23624 30312 482 372 854 (by omega) (by omega) rfl m3_2 m3_3
  have m5_0 : ((Finset.Ico 1 30312).filter P).card = 1995 := hjoin 1 15432 30312 1141 854 1995 (by omega) (by omega) rfl m4_0 m4_1
  have m6_0 : ((Finset.Ico 1 30339).filter P).card = 1999 := hjoin 1 30312 30339 1995 4 1999 (by omega) (by omega) rfl m5_0 m2_8
  exact m6_0

private lemma twin_mod6 {m : ℕ} (hhi : m ≤ 182027) (hp : m.Prime) (hp2 : (m + 2).Prime) :
    m = 3 ∨ (∃ j : ℕ, 1 ≤ j ∧ j ≤ 30338 ∧ m = 6 * j - 1) := by
  by_cases hm3 : m = 3
  · exact Or.inl hm3
  · right
    have hm2 : 2 ≤ m := hp.two_le
    have hnot2 : m % 2 ≠ 0 := fun h => by
      have h2m := (hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
      have h4 : (2 + 2 : ℕ).Prime := h2m ▸ hp2
      exact absurd h4 (by decide)
    have hnot3 : m % 3 ≠ 0 := fun h => by
      have h3m := (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
      exact hm3 h3m.symm
    have hnot3' : (m + 2) % 3 ≠ 0 := fun h => by
      have h3m := (hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
      omega
    have hmod2 : m % 2 = (m % 6) % 2 := (Nat.mod_mod_of_dvd m (by decide : 2 ∣ 6)).symm
    have hmod3 : m % 3 = (m % 6) % 3 := (Nat.mod_mod_of_dvd m (by decide : 3 ∣ 6)).symm
    have hmod3' : (m + 2) % 3 = (m % 6 + 2) % 3 := by
      rw [Nat.add_mod, hmod3, ← Nat.add_mod]
    have hlt6 : m % 6 < 6 := Nat.mod_lt m (by decide)
    have hm6 : m % 6 = 5 := by
      interval_cases h : m % 6 <;> simp_all
    refine ⟨(m + 1) / 6, by omega, by omega, by omega⟩

open Classical in
private lemma card_twins_le : ((Finset.range 182028).filter (fun m => m.Prime ∧ (m + 2).Prime)).card = 2000 := by
  let S := (Finset.range 182028).filter (fun m => m.Prime ∧ (m + 2).Prime)
  let J := (Finset.Ico 1 30339).filter (fun j => (6 * j - 1).Prime ∧ (6 * j + 1).Prime)
  have hS : S = insert 3 (J.image (fun j => 6 * j - 1)) := by
    ext m
    simp only [S, J, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hp, hp2⟩
      rcases twin_mod6 (by omega) hp hp2 with rfl | ⟨j, hj1, hj2, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨j, ⟨⟨by omega, by omega⟩, hp, ?_⟩, rfl⟩
        rwa [show 6 * j - 1 + 2 = 6 * j + 1 by omega] at hp2
    · rintro (rfl | ⟨j, ⟨⟨hj1, hj2⟩, hp, hp2⟩, rfl⟩)
      · exact ⟨by omega, by decide, by decide⟩
      · refine ⟨by omega, hp, ?_⟩
        rwa [show 6 * j - 1 + 2 = 6 * j + 1 by omega]
  have h3_nmem : 3 ∉ J.image (fun j => 6 * j - 1) := by
    simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]; rintro ⟨j, ⟨⟨hj1, _⟩, _⟩, heq⟩; omega
  have hinj : Set.InjOn (fun j : ℕ => 6 * j - 1) (J : Set ℕ) := fun j1 hj1 j2 hj2 heq => by
    simp only [Finset.mem_coe, J, Finset.mem_filter, Finset.mem_Ico] at hj1 hj2
    dsimp only at heq; omega
  change S.card = 2000
  rw [hS, Finset.card_insert_of_notMem h3_nmem, Finset.card_image_of_injOn hinj, count_Ico_twins]

private def twinSub_0 : BTree ℕ := N (N (N (N (N (N (N (L 3) (L 81281)) (N (L 33179) (L 132047))) (N (N (L 13829) (L 106187)) (N (L 56207) (L 159347)))) (N (N (N (L 5099) (L 93479)) (N (L 44381) (L 146519))) (N (N (L 22697) (L 118799)) (N (L 69257) (L 174989))))) (N (N (N (N (L 2111) (L 87221)) (N (L 38609) (L 139121))) (N (N (L 18251) (L 112757)) (N (L 62969) (L 166667)))) (N (N (N (L 9239) (L 99131)) (N (L 49991) (L 152459))) (N (N (L 28181) (L 124979)) (N (L 75209) (L 181001)))))) (N (N (N (N (N (L 827) (L 84317)) (N (L 35531) (L 135461))) (N (N (L 16229) (L 109451)) (N (L 59009) (L 162527)))) (N (N (N (L 6947) (L 96587)) (N (L 47741) (L 149711))) (N (N (L 25799) (L 121949)) (N (L 71711) (L 177887))))) (N (N (N (N (L 3581) (L 90401)) (N (L 41849) (L 142757))) (N (N (L 20747) (L 115859)) (N (L 65729) (L 171077)))) (N (N (N (L 11159) (L 102677)) (N (L 53087) (L 155717))) (N (N (L 31151) (L 128939)) (N (L 78569) (L 0))))))) (N (N (N (N (N (N (L 239) (L 82721)) (N (L 34301) (L 133979))) (N (N (L 15137) (L 107837)) (N (L 57347) (L 160709)))) (N (N (N (L 6131) (L 94541)) (N (L 46307) (L 148691))) (N (N (L 23831) (L 120047)) (N (L 70487) (L 176459))))) (N (N (N (N (L 2969) (L 88661)) (N (L 40127) (L 140867))) (N (N (L 19697) (L 114041)) (N (L 64451) (L 168629)))) (N (N (N (L 10091) (L 101159)) (N (L 51419) (L 154079))) (N (N (L 29669) (L 127247)) (N (L 76871) (L 0)))))) (N (N (N (N (N (L 1481) (L 85667)) (N (L 37199) (L 136859))) (N (N (L 17579) (L 111029)) (N (L 60659) (L 164249)))) (N (N (N (L 8087) (L 97841)) (N (L 49031) (L 151049))) (N (N (L 27107) (L 123377)) (N (L 73361) (L 179579))))) (N (N (N (N (L 4259) (L 92177)) (N (L 43319) (L 144539))) (N (N (L 21611) (L 117371)) (N (L 67427) (L 173207)))) (N (N (N (L 12251) (L 104231)) (N (L 54581) (L 157271))) (N (N (L 32297) (L 130409)) (N (L 80207) (L 0)))))))
private def twinSub_1 : BTree ℕ := N (N (N (N (N (N (N (L 5) (L 81371)) (N (L 33287) (L 132329))) (N (N (L 13877) (L 106217)) (N (L 56237) (L 159539)))) (N (N (N (L 5231) (L 93491)) (N (L 44531) (L 146681))) (N (N (L 22739) (L 118901)) (N (L 69401) (L 175067))))) (N (N (N (N (L 2129) (L 87251)) (N (L 38651) (L 139199))) (N (N (L 18287) (L 112919)) (N (L 62981) (L 166739)))) (N (N (N (L 9281) (L 99137)) (N (L 50021) (L 152531))) (N (N (L 28277) (L 125117)) (N (L 75389) (L 181061)))))) (N (N (N (N (N (L 857) (L 84347)) (N (L 35591) (L 135467))) (N (N (L 16361) (L 109469)) (N (L 59021) (L 162749)))) (N (N (N (L 6959) (L 96737)) (N (L 47777) (L 149729))) (N (N (L 25847) (L 122027)) (N (L 71807) (L 178037))))) (N (N (N (N (L 3671) (L 90437)) (N (L 41957) (L 142787))) (N (N (L 20771) (L 115877)) (N (L 65837) (L 171161)))) (N (N (N (L 11171) (L 102761)) (N (L 53147) (L 155849))) (N (N (L 31181) (L 128969)) (N (L 78779) (L 0))))))) (N (N (N (N (N (N (L 269) (L 82727)) (N (L 34367) (L 134087))) (N (N (L 15269) (L 108011)) (N (L 57527) (L 160751)))) (N (N (N (L 6197) (L 94559)) (N (L 46349) (L 148721))) (N (N (L 23909) (L 120077)) (N (L 70571) (L 176507))))) (N (N (N (N (L 2999) (L 88799)) (N (L 40151) (L 140891))) (N (N (L 19751) (L 114197)) (N (L 64577) (L 168899)))) (N (N (N (L 10139) (L 101207)) (N (L 51437) (L 154157))) (N (N (L 29759) (L 127289)) (N (L 76961) (L 0)))))) (N (N (N (N (N (L 1487) (L 85817)) (N (L 37307) (L 136949))) (N (N (L 17597) (L 111119)) (N (L 60761) (L 164429)))) (N (N (N (L 8219) (L 97847)) (N (L 49121) (L 151169))) (N (N (L 27239) (L 123491)) (N (L 73607) (L 179591))))) (N (N (N (N (L 4271) (L 92219)) (N (L 43397) (L 144887))) (N (N (L 21647) (L 117497)) (N (L 67577) (L 173291)))) (N (N (N (L 12377) (L 104309)) (N (L 54629) (L 157277))) (N (N (L 32321) (L 130619)) (N (L 80231) (L 0)))))))
private def twinSub_2 : BTree ℕ := N (N (N (N (N (N (N (L 11) (L 81551)) (N (L 33329) (L 132437))) (N (N (L 13901) (L 106277)) (N (L 56267) (L 159569)))) (N (N (N (L 5279) (L 93557)) (N (L 44621) (L 146891))) (N (N (L 22859) (L 119087)) (N (L 69491) (L 175079))))) (N (N (N (N (L 2141) (L 87509)) (N (L 38669) (L 139301))) (N (N (L 18311) (L 113021)) (N (L 62987) (L 166781)))) (N (N (N (L 9341) (L 99257)) (N (L 50051) (L 152597))) (N (N (L 28307) (L 125219)) (N (L 75401) (L 181199)))))) (N (N (N (N (N (L 881) (L 84389)) (N (L 35729) (L 135599))) (N (N (L 16451) (L 109517)) (N (L 59051) (L 162821)))) (N (N (N (L 7127) (L 96797)) (N (L 47807) (L 149837))) (N (N (L 25931) (L 122039)) (N (L 71879) (L 178067))))) (N (N (N (N (L 3767) (L 90527)) (N (L 41981) (L 142871))) (N (N (L 20807) (L 115901)) (N (L 65927) (L 171167)))) (N (N (N (L 11351) (L 102911)) (N (L 53171) (L 155861))) (N (N (L 31247) (L 128981)) (N (L 78887) (L 0))))))) (N (N (N (N (N (N (L 281) (L 82757)) (N (L 34469) (L 134291))) (N (N (L 15287) (L 108107)) (N (L 57557) (L 160877)))) (N (N (N (L 6269) (L 94649)) (N (L 46439) (L 148781))) (N (N (L 24107) (L 120689)) (N (L 70619) (L 176549))))) (N (N (N (N (L 3119) (L 88811)) (N (L 40427) (L 141179))) (N (N (L 19841) (L 114599)) (N (L 64661) (L 169007)))) (N (N (N (L 10271) (L 101279)) (N (L 51479) (L 154181))) (N (N (L 29879) (L 127607)) (N (L 77237) (L 0)))))) (N (N (N (N (N (L 1607) (L 85829)) (N (L 37337) (L 136991))) (N (N (L 17657) (L 111227)) (N (L 60887) (L 164447)))) (N (N (N (L 8231) (L 97859)) (N (L 49169) (L 151241))) (N (N (L 27281) (L 123551)) (N (L 73679) (L 179657))))) (N (N (N (N (L 4337) (L 92381)) (N (L 43541) (L 145007))) (N (N (L 21737) (L 117539)) (N (L 67757) (L 173357)))) (N (N (N (L 12539) (L 104381)) (N (L 54917) (L 157349))) (N (N (L 32369) (L 130631)) (N (L 80447) (L 0)))))))
private def twinSub_3 : BTree ℕ := N (N (N (N (N (N (N (L 17) (L 81647)) (N (L 33347) (L 132527))) (N (N (L 13931) (L 106319)) (N (L 56477) (L 159629)))) (N (N (N (L 5417) (L 93701)) (N (L 44699) (L 146987))) (N (N (L 22961) (L 119099)) (N (L 69497) (L 175391))))) (N (N (N (N (L 2237) (L 87539)) (N (L 38711) (L 139367))) (N (N (L 18521) (L 113039)) (N (L 63029) (L 166841)))) (N (N (N (L 9419) (L 99347)) (N (L 50129) (L 152639))) (N (N (L 28349) (L 125507)) (N (L 75539) (L 181211)))))) (N (N (N (N (N (L 1019) (L 84521)) (N (L 35801) (L 135647))) (N (N (L 16631) (L 109619)) (N (L 59207) (L 162971)))) (N (N (N (L 7211) (L 96821)) (N (L 48119) (L 149909))) (N (N (L 25997) (L 122051)) (N (L 72089) (L 178091))))) (N (N (N (N (L 3821) (L 90617)) (N (L 42017) (L 142979))) (N (N (L 20897) (L 115931)) (N (L 65981) (L 171251)))) (N (N (N (L 11489) (L 102929)) (N (L 53231) (L 155891))) (N (N (L 31319) (L 129119)) (N (L 78977) (L 0))))))) (N (N (N (N (N (N (L 311) (L 82811)) (N (L 34499) (L 134339))) (N (N (L 15329) (L 108191)) (N (L 57791) (L 160967)))) (N (N (N (L 6299) (L 94847)) (N (L 46589) (L 148859))) (N (N (L 24179) (L 120737)) (N (L 70841) (L 176597))))) (N (N (N (N (L 3167) (L 88817)) (N (L 40529) (L 141221))) (N (N (L 19889) (L 114641)) (N (L 64781) (L 169067)))) (N (N (N (L 10301) (L 101501)) (N (L 51719) (L 154211))) (N (N (L 30011) (L 127679)) (N (L 77261) (L 0)))))) (N (N (N (N (N (L 1619) (L 85931)) (N (L 37361) (L 137087))) (N (N (L 17681) (L 111269)) (N (L 60899) (L 164621)))) (N (N (N (L 8291) (L 98009)) (N (L 49199) (L 151337))) (N (N (L 27407) (L 123581)) (N (L 73847) (L 179687))))) (N (N (N (N (L 4421) (L 92399)) (N (L 43577) (L 145511))) (N (N (L 21839) (L 117617)) (N (L 67931) (L 173429)))) (N (N (N (L 12611) (L 104471)) (N (L 55049) (L 157427))) (N (N (L 32411) (L 130649)) (N (L 80471) (L 0)))))))
private def twinSub_4 : BTree ℕ := N (N (N (N (N (N (N (L 29) (L 81701)) (N (L 33587) (L 132707))) (N (N (L 13997) (L 106451)) (N (L 56501) (L 159671)))) (N (N (N (L 5441) (L 93761)) (N (L 44771) (L 147029))) (N (N (L 23027) (L 119129)) (N (L 69737) (L 175631))))) (N (N (N (N (L 2267) (L 87557)) (N (L 38747) (L 139457))) (N (N (L 18539) (L 113081)) (N (L 63197) (L 166847)))) (N (N (N (L 9431) (L 99527)) (N (L 50261) (L 152819))) (N (N (L 28409) (L 125639)) (N (L 75617) (L 181301)))))) (N (N (N (N (N (L 1031) (L 84629)) (N (L 35837) (L 135719))) (N (N (L 16649) (L 109661)) (N (L 59219) (L 163019)))) (N (N (N (L 7307) (L 97001)) (N (L 48311) (L 149969))) (N (N (L 26111) (L 122147)) (N (L 72101) (L 178247))))) (N (N (N (N (L 3851) (L 90677)) (N (L 42071) (L 143111))) (N (N (L 20981) (L 115979)) (N (L 66107) (L 171401)))) (N (N (N (L 11549) (L 103067)) (N (L 53267) (L 156059))) (N (N (L 31391) (L 129221)) (N (L 79151) (L 0))))))) (N (N (N (N (N (N (L 347) (L 82889)) (N (L 34511) (L 134369))) (N (N (L 15359) (L 108287)) (N (L 57899) (L 161339)))) (N (N (N (L 6359) (L 94949)) (N (L 46679) (L 148931))) (N (N (L 24371) (L 120917)) (N (L 70877) (L 176609))))) (N (N (N (N (L 3251) (L 89069)) (N (L 40637) (L 141497))) (N (N (L 19961) (L 114659)) (N (L 64877) (L 169217)))) (N (N (N (L 10331) (L 101531)) (N (L 51767) (L 154277))) (N (N (L 30089) (L 127709)) (N (L 77267) (L 0)))))) (N (N (N (N (N (L 1667) (L 86027)) (N (L 37547) (L 137117))) (N (N (L 17747) (L 111491)) (N (L 60917) (L 164837)))) (N (N (N (L 8387) (L 98297)) (N (L 49277) (L 151379))) (N (N (L 27479) (L 123731)) (N (L 74099) (L 179717))))) (N (N (N (N (L 4481) (L 92459)) (N (L 43607) (L 145547))) (N (N (L 22037) (L 117671)) (N (L 68111) (L 173669)))) (N (N (N (L 12821) (L 104549)) (N (L 55217) (L 157559))) (N (N (L 32441) (L 130841)) (N (L 80489) (L 0)))))))
private def twinSub_5 : BTree ℕ := N (N (N (N (N (N (N (L 41) (L 81899)) (N (L 33599) (L 132749))) (N (N (L 14009) (L 106541)) (N (L 56531) (L 159737)))) (N (N (N (L 5477) (L 93809)) (N (L 45119) (L 147137))) (N (N (L 23039) (L 119291)) (N (L 69761) (L 175757))))) (N (N (N (N (L 2309) (L 87587)) (N (L 38921) (L 139589))) (N (N (L 18911) (L 113147)) (N (L 63311) (L 167021)))) (N (N (N (L 9437) (L 99707)) (N (L 50459) (L 152837))) (N (N (L 28547) (L 125789)) (N (L 75707) (L 181397)))))) (N (N (N (N (N (L 1049) (L 84809)) (N (L 35897) (L 135911))) (N (N (L 16691) (L 109829)) (N (L 59357) (L 163061)))) (N (N (N (L 7331) (L 97157)) (N (L 48407) (L 150089))) (N (N (L 26249) (L 122201)) (N (L 72167) (L 178259))))) (N (N (N (N (L 3917) (L 90821)) (N (L 42179) (L 143261))) (N (N (L 21011) (L 116099)) (N (L 66359) (L 171467)))) (N (N (N (L 11699) (L 103091)) (N (L 53279) (L 156227))) (N (N (L 31511) (L 129287)) (N (L 79229) (L 0))))))) (N (N (N (N (N (N (L 419) (L 83219)) (N (L 34589) (L 134399))) (N (N (L 15581) (L 108377)) (N (L 58109) (L 161459)))) (N (N (N (L 6449) (L 95087)) (N (L 46769) (L 149057))) (N (N (L 24419) (L 120941)) (N (L 70919) (L 176711))))) (N (N (N (N (L 3257) (L 89519)) (N (L 40697) (L 141509))) (N (N (L 19991) (L 114689)) (N (L 64919) (L 169241)))) (N (N (N (L 10427) (L 101747)) (N (L 51827) (L 154571))) (N (N (L 30137) (L 127817)) (N (L 77417) (L 0)))))) (N (N (N (N (N (L 1697) (L 86111)) (N (L 37571) (L 137339))) (N (N (L 17789) (L 111731)) (N (L 61151) (L 164999)))) (N (N (N (L 8429) (L 98321)) (N (L 49331) (L 151607))) (N (N (L 27527) (L 124121)) (N (L 74159) (L 179819))))) (N (N (N (N (L 4517) (L 92567)) (N (L 43649) (L 145601))) (N (N (L 22091) (L 117701)) (N (L 68207) (L 173741)))) (N (N (N (L 12917) (L 104681)) (N (L 55331) (L 157637))) (N (N (L 32531) (L 131009)) (N (L 80627) (L 0)))))))
private def twinSub_6 : BTree ℕ := N (N (N (N (N (N (N (L 59) (L 81929)) (N (L 33617) (L 132761))) (N (N (L 14081) (L 106619)) (N (L 56597) (L 159791)))) (N (N (N (L 5501) (L 93887)) (N (L 45137) (L 147209))) (N (N (L 23057) (L 119297)) (N (L 69827) (L 175781))))) (N (N (N (N (L 2339) (L 87629)) (N (L 39041) (L 139661))) (N (N (L 18917) (L 113159)) (N (L 63389) (L 167117)))) (N (N (N (L 9461) (L 99719)) (N (L 50549) (L 152897))) (N (N (L 28571) (L 125897)) (N (L 75989) (L 181457)))))) (N (N (N (N (N (L 1061) (L 84857)) (N (L 36011) (L 135977))) (N (N (L 16829) (L 109841)) (N (L 59417) (L 163127)))) (N (N (N (L 7349) (L 97169)) (N (L 48479) (L 150209))) (N (N (L 26261) (L 122207)) (N (L 72221) (L 178349))))) (N (N (N (N (L 3929) (L 91079)) (N (L 42221) (L 143501))) (N (N (L 21017) (L 116189)) (N (L 66569) (L 171539)))) (N (N (N (L 11717) (L 103289)) (N (L 53549) (L 156257))) (N (N (L 31541) (L 129401)) (N (L 79397) (L 0))))))) (N (N (N (N (N (N (L 431) (L 83231)) (N (L 34649) (L 134591))) (N (N (L 15641) (L 108461)) (N (L 58151) (L 161561)))) (N (N (N (L 6551) (L 95189)) (N (L 46817) (L 149099))) (N (N (L 24917) (L 121019)) (N (L 70949) (L 176777))))) (N (N (N (N (L 3299) (L 89561)) (N (L 40847) (L 141677))) (N (N (L 20021) (L 114797)) (N (L 65027) (L 169319)))) (N (N (N (L 10457) (L 101837)) (N (L 51869) (L 154589))) (N (N (L 30269) (L 128111)) (N (L 77477) (L 0)))))) (N (N (N (N (N (L 1721) (L 86291)) (N (L 37589) (L 137867))) (N (N (L 17837) (L 111779)) (N (L 61331) (L 165047)))) (N (N (N (L 8537) (L 98387)) (N (L 49367) (L 151769))) (N (N (L 27539) (L 124181)) (N (L 74201) (L 179897))))) (N (N (N (N (L 4547) (L 92639)) (N (L 43781) (L 145679))) (N (N (L 22109) (L 117809)) (N (L 68279) (L 173777)))) (N (N (N (L 13001) (L 104759)) (N (L 55337) (L 157667))) (N (N (L 32561) (L 131111)) (N (L 80669) (L 0)))))))
private def twinSub_7 : BTree ℕ := N (N (N (N (N (N (N (L 71) (L 81971)) (N (L 33749) (L 132857))) (N (N (L 14249) (L 106661)) (N (L 56711) (L 159869)))) (N (N (N (L 5519) (L 93911)) (N (L 45179) (L 147227))) (N (N (L 23201) (L 119417)) (N (L 69857) (L 175937))))) (N (N (N (N (L 2381) (L 87641)) (N (L 39161) (L 139967))) (N (N (L 19079) (L 113171)) (N (L 63419) (L 167267)))) (N (N (N (L 9629) (L 99989)) (N (L 50591) (L 152939))) (N (N (L 28619) (L 125927)) (N (L 76001) (L 181499)))))) (N (N (N (N (N (L 1091) (L 84869)) (N (L 36107) (L 136067))) (N (N (L 16901) (L 109847)) (N (L 59441) (L 163169)))) (N (N (N (L 7457) (L 97301)) (N (L 48539) (L 150221))) (N (N (L 26681) (L 122321)) (N (L 72227) (L 178439))))) (N (N (N (N (L 4001) (L 91097)) (N (L 42281) (L 143567))) (N (N (L 21059) (L 116531)) (N (L 66749) (L 171671)))) (N (N (N (L 11777) (L 103391)) (N (L 53591) (L 156419))) (N (N (L 31721) (L 129497)) (N (L 79559) (L 0))))))) (N (N (N (N (N (N (L 461) (L 83267)) (N (L 34757) (L 134681))) (N (N (L 15647) (L 108497)) (N (L 58169) (L 161639)))) (N (N (N (L 6569) (L 95231)) (N (L 46829) (L 149111))) (N (N (L 24977) (L 121061)) (N (L 70979) (L 176789))))) (N (N (N (N (L 3329) (L 89597)) (N (L 41141) (L 141707))) (N (N (L 20147) (L 115019)) (N (L 65099) (L 169691)))) (N (N (N (L 10499) (L 101999)) (N (L 51971) (L 154619))) (N (N (L 30389) (L 128201)) (N (L 77489) (L 0)))))) (N (N (N (N (N (L 1787) (L 86351)) (N (L 37691) (L 137909))) (N (N (L 17909) (L 111827)) (N (L 61379) (L 165311)))) (N (N (N (L 8597) (L 98561)) (N (L 49391) (L 151847))) (N (N (L 27581) (L 124247)) (N (L 74381) (L 179951))))) (N (N (N (N (L 4637) (L 92669)) (N (L 43787) (L 145721))) (N (N (L 22157) (L 117839)) (N (L 68447) (L 174017)))) (N (N (N (L 13007) (L 104801)) (N (L 55439) (L 157769))) (N (N (L 32609) (L 131249)) (N (L 80681) (L 0)))))))
private def twinSub_8 : BTree ℕ := N (N (N (N (N (N (N (L 101) (L 82007)) (N (L 33767) (L 132947))) (N (N (L 14321) (L 106751)) (N (L 56807) (L 159977)))) (N (N (N (L 5639) (L 94007)) (N (L 45317) (L 147449))) (N (N (L 23291) (L 119549)) (N (L 69929) (L 175961))))) (N (N (N (N (L 2549) (L 87719)) (N (L 39227) (L 140069))) (N (N (L 19139) (L 113327)) (N (L 63587) (L 167309)))) (N (N (N (L 9677) (L 100151)) (N (L 50891) (L 153071))) (N (N (L 28661) (L 126011)) (N (L 76079) (L 181607)))))) (N (N (N (N (N (L 1151) (L 84977)) (N (L 36341) (L 136397))) (N (N (L 16979) (L 110321)) (N (L 59471) (L 163307)))) (N (N (N (L 7487) (L 97367)) (N (L 48647) (L 150299))) (N (N (L 26699) (L 122387)) (N (L 72251) (L 178487))))) (N (N (N (N (L 4019) (L 91127)) (N (L 42407) (L 143651))) (N (N (L 21191) (L 116537)) (N (L 66851) (L 171761)))) (N (N (N (L 11831) (L 103421)) (N (L 53609) (L 156491))) (N (N (L 31727) (L 129527)) (N (L 79631) (L 0))))))) (N (N (N (N (N (N (L 521) (L 83339)) (N (L 34841) (L 134837))) (N (N (L 15731) (L 108707)) (N (L 58229) (L 161729)))) (N (N (N (L 6659) (L 95441)) (N (L 47057) (L 149159))) (N (N (L 25031) (L 121169)) (N (L 70997) (L 176807))))) (N (N (N (N (L 3359) (L 89657)) (N (L 41177) (L 141767))) (N (N (L 20231) (L 115151)) (N (L 65171) (L 169751)))) (N (N (N (L 10529) (L 102059)) (N (L 52067) (L 154667))) (N (N (L 30467) (L 128237)) (N (L 77549) (L 0)))))) (N (N (N (N (N (L 1871) (L 86369)) (N (L 37781) (L 138077))) (N (N (L 17921) (L 111869)) (N (L 61469) (L 165551)))) (N (N (N (L 8627) (L 98639)) (N (L 49409) (L 151901))) (N (N (L 27689) (L 124301)) (N (L 74411) (L 179999))))) (N (N (N (N (L 4649) (L 92681)) (N (L 43889) (L 145757))) (N (N (L 22271) (L 117881)) (N (L 68489) (L 174047)))) (N (N (N (L 13217) (L 104849)) (N (L 55619) (L 157931))) (N (N (L 32717) (L 131447)) (N (L 80747) (L 0)))))))
private def twinSub_9 : BTree ℕ := N (N (N (N (N (N (N (L 107) (L 82037)) (N (L 33809) (L 133277))) (N (N (L 14387) (L 106781)) (N (L 56891) (L 160031)))) (N (N (N (L 5651) (L 94109)) (N (L 45341) (L 147671))) (N (N (L 23369) (L 119657)) (N (L 70001) (L 175991))))) (N (N (N (N (L 2591) (L 87959)) (N (L 39239) (L 140417))) (N (N (L 19181) (L 113357)) (N (L 63599) (L 167339)))) (N (N (N (L 9719) (L 100361)) (N (L 50969) (L 153269))) (N (N (L 28751) (L 126227)) (N (L 76157) (L 181667)))))) (N (N (N (N (N (L 1229) (L 85091)) (N (L 36467) (L 136481))) (N (N (L 17027) (L 110477)) (N (L 59627) (L 163409)))) (N (N (N (L 7547) (L 97379)) (N (L 48677) (L 150377))) (N (N (L 26711) (L 122399)) (N (L 72269) (L 178559))))) (N (N (N (N (L 4049) (L 91139)) (N (L 42461) (L 143831))) (N (N (L 21317) (L 116687)) (N (L 66947) (L 172169)))) (N (N (N (L 11939) (L 103811)) (N (L 53717) (L 156677))) (N (N (L 31769) (L 129587)) (N (L 79691) (L 0))))))) (N (N (N (N (N (N (L 569) (L 83399)) (N (L 34847) (L 134921))) (N (N (L 15737) (L 108791)) (N (L 58367) (L 161741)))) (N (N (N (L 6689) (L 95789)) (N (L 47147) (L 149249))) (N (N (L 25169) (L 121349)) (N (L 71261) (L 176921))))) (N (N (N (N (L 3371) (L 89669)) (N (L 41201) (L 141851))) (N (N (L 20357) (L 115301)) (N (L 65267) (L 169889)))) (N (N (N (L 10709) (L 102077)) (N (L 52181) (L 154787))) (N (N (L 30491) (L 128339)) (N (L 77687) (L 0)))))) (N (N (N (N (N (L 1877) (L 86531)) (N (L 37811) (L 138179))) (N (N (L 17957) (L 112067)) (N (L 61559) (L 165587)))) (N (N (N (L 8819) (L 98711)) (N (L 49529) (L 151937))) (N (N (L 27737) (L 124337)) (N (L 74507) (L 180071))))) (N (N (N (N (L 4721) (L 92789)) (N (L 43961) (L 145931))) (N (N (L 22277) (L 117977)) (N (L 68711) (L 174077)))) (N (N (N (L 13337) (L 105227)) (N (L 55631) (L 158141))) (N (N (L 32801) (L 131477)) (N (L 80777) (L 0)))))))
private def twinSub_10 : BTree ℕ := N (N (N (N (N (N (N (L 137) (L 82139)) (N (L 33827) (L 133319))) (N (N (L 14447) (L 106859)) (N (L 56909) (L 160079)))) (N (N (N (L 5657) (L 94151)) (N (L 45587) (L 148061))) (N (N (L 23537) (L 119687)) (N (L 70121) (L 176021))))) (N (N (N (N (L 2657) (L 88001)) (N (L 39341) (L 140549))) (N (N (L 19211) (L 113381)) (N (L 63647) (L 167441)))) (N (N (N (L 9767) (L 100391)) (N (L 51059) (L 153407))) (N (N (L 29021) (L 126491)) (N (L 76259) (L 181757)))))) (N (N (N (N (N (L 1277) (L 85199)) (N (L 36527) (L 136601))) (N (N (L 17189) (L 110501)) (N (L 59669) (L 163481)))) (N (N (N (L 7559) (L 97499)) (N (L 48731) (L 150587))) (N (N (L 26729) (L 122501)) (N (L 72467) (L 178601))))) (N (N (N (N (L 4091) (L 91151)) (N (L 42569) (L 143879))) (N (N (L 21377) (L 116789)) (N (L 67139) (L 172217)))) (N (N (N (L 11969) (L 103841)) (N (L 53897) (L 156797))) (N (N (L 31847) (L 129629)) (N (L 79697) (L 0))))))) (N (N (N (N (N (N (L 599) (L 83561)) (N (L 34961) (L 135017))) (N (N (L 15887) (L 108881)) (N (L 58391) (L 161771)))) (N (N (N (L 6701) (L 95801)) (N (L 47351) (L 149417))) (N (N (L 25301) (L 121367)) (N (L 71327) (L 177011))))) (N (N (N (N (L 3389) (L 89819)) (N (L 41231) (L 141959))) (N (N (L 20441) (L 115319)) (N (L 65447) (L 170099)))) (N (N (N (L 10859) (L 102101)) (N (L 52289) (L 154871))) (N (N (L 30557) (L 128411)) (N (L 77711) (L 0)))))) (N (N (N (N (N (L 1931) (L 86627)) (N (L 37991) (L 138239))) (N (N (L 17987) (L 112247)) (N (L 61979) (L 165701)))) (N (N (N (L 8837) (L 98729)) (N (L 49547) (L 151967))) (N (N (L 27749) (L 124349)) (N (L 74609) (L 180179))))) (N (N (N (N (L 4787) (L 92861)) (N (L 44027) (L 145967))) (N (N (L 22367) (L 117989)) (N (L 68819) (L 174257)))) (N (N (N (L 13397) (L 105251)) (N (L 55661) (L 158231))) (N (N (L 32831) (L 131639)) (N (L 80831) (L 0)))))))
private def twinSub_11 : BTree ℕ := N (N (N (N (N (N (N (L 149) (L 82217)) (N (L 34031) (L 133349))) (N (N (L 14549) (L 106961)) (N (L 56921) (L 160091)))) (N (N (N (L 5741) (L 94307)) (N (L 45821) (L 148151))) (N (N (L 23561) (L 119699)) (N (L 70139) (L 176051))))) (N (N (N (N (L 2687) (L 88259)) (N (L 39371) (L 140627))) (N (N (L 19379) (L 113537)) (N (L 63689) (L 167621)))) (N (N (N (L 9857) (L 100517)) (N (L 51131) (L 153509))) (N (N (L 29129) (L 126611)) (N (L 76367) (L 181787)))))) (N (N (N (N (N (L 1289) (L 85331)) (N (L 36779) (L 136649))) (N (N (L 17207) (L 110567)) (N (L 60089) (L 163859)))) (N (N (N (L 7589) (L 97547)) (N (L 48779) (L 150767))) (N (N (L 26861) (L 122597)) (N (L 72647) (L 178691))))) (N (N (N (N (L 4127) (L 91367)) (N (L 42641) (L 144071))) (N (N (L 21491) (L 116927)) (N (L 67187) (L 172421)))) (N (N (N (L 12041) (L 103967)) (N (L 54011) (L 156899))) (N (N (L 32027) (L 129641)) (N (L 79811) (L 0))))))) (N (N (N (N (N (N (L 617) (L 83639)) (N (L 35051) (L 135209))) (N (N (L 15971) (L 108947)) (N (L 58439) (L 161879)))) (N (N (N (L 6761) (L 95957)) (N (L 47387) (L 149489))) (N (N (L 25307) (L 121439)) (N (L 71339) (L 177209))))) (N (N (N (N (L 3461) (L 89897)) (N (L 41387) (L 142097))) (N (N (L 20477) (L 115361)) (N (L 65519) (L 170351)))) (N (N (N (L 10889) (L 102197)) (N (L 52361) (L 155081))) (N (N (L 30839) (L 128519)) (N (L 78137) (L 0)))))) (N (N (N (N (N (L 1949) (L 86927)) (N (L 38237) (L 138371))) (N (N (L 18041) (L 112289)) (N (L 62129) (L 165707)))) (N (N (N (L 8861) (L 98807)) (N (L 49667) (L 152027))) (N (N (L 27791) (L 124427)) (N (L 74717) (L 180239))))) (N (N (N (N (L 4799) (L 92957)) (N (L 44087) (L 146009))) (N (N (L 22481) (L 118169)) (N (L 68879) (L 174329)))) (N (N (N (L 13679) (L 105359)) (N (L 55817) (L 158357))) (N (N (L 32909) (L 131711)) (N (L 80909) (L 0)))))))
private def twinSub_12 : BTree ℕ := N (N (N (N (N (N (N (L 179) (L 82349)) (N (L 34127) (L 133541))) (N (N (L 14561) (L 107069)) (N (L 57191) (L 160481)))) (N (N (N (L 5849) (L 94349)) (N (L 46049) (L 148199))) (N (N (L 23627) (L 119771)) (N (L 70181) (L 176087))))) (N (N (N (N (L 2711) (L 88337)) (N (L 39509) (L 140681))) (N (N (L 19421) (L 113621)) (N (L 63839) (L 167777)))) (N (N (N (L 9929) (L 100547)) (N (L 51197) (L 153521))) (N (N (L 29207) (L 126857)) (N (L 76421) (L 181871)))))) (N (N (N (N (N (L 1301) (L 85361)) (N (L 36791) (L 136691))) (N (N (L 17291) (L 110729)) (N (L 60101) (L 163979)))) (N (N (N (L 7757) (L 97577)) (N (L 48821) (L 150881))) (N (N (L 26879) (L 122609)) (N (L 72671) (L 178817))))) (N (N (N (N (L 4157) (L 91457)) (N (L 42701) (L 144161))) (N (N (L 21521) (L 117041)) (N (L 67211) (L 172439)))) (N (N (N (L 12071) (L 103979)) (N (L 54401) (L 156941))) (N (N (L 32057) (L 129917)) (N (L 79841) (L 0))))))) (N (N (N (N (N (N (L 641) (L 83717)) (N (L 35081) (L 135281))) (N (N (L 16061) (L 108959)) (N (L 58451) (L 161921)))) (N (N (N (L 6779) (L 95987)) (N (L 47417) (L 149519))) (N (N (L 25409) (L 121577)) (N (L 71387) (L 177431))))) (N (N (N (N (L 3467) (L 90017)) (N (L 41411) (L 142157))) (N (N (L 20507) (L 115469)) (N (L 65537) (L 170369)))) (N (N (N (L 10937) (L 102251)) (N (L 52541) (L 155201))) (N (N (L 30851) (L 128549)) (N (L 78191) (L 0)))))) (N (N (N (N (N (L 1997) (L 87011)) (N (L 38327) (L 138401))) (N (N (L 18047) (L 112337)) (N (L 62141) (L 165719)))) (N (N (N (L 8969) (L 98867)) (N (L 49739) (L 152039))) (N (N (L 27917) (L 124541)) (N (L 74729) (L 180287))))) (N (N (N (N (L 4931) (L 93131)) (N (L 44129) (L 146021))) (N (N (L 22541) (L 118211)) (N (L 68897) (L 174467)))) (N (N (N (L 13691) (L 105527)) (N (L 55901) (L 158747))) (N (N (L 32939) (L 131777)) (N (L 81017) (L 0)))))))
private def twinSub_13 : BTree ℕ := N (N (N (N (N (N (N (L 191) (L 82469)) (N (L 34157) (L 133631))) (N (N (L 14591) (L 107099)) (N (L 57221) (L 160619)))) (N (N (N (L 5867) (L 94397)) (N (L 46091) (L 148301))) (N (N (L 23669) (L 119849)) (N (L 70199) (L 176159))))) (N (N (N (N (L 2729) (L 88469)) (N (L 39827) (L 140729))) (N (N (L 19427) (L 113717)) (N (L 64151) (L 167861)))) (N (N (N (L 10007) (L 100799)) (N (L 51239) (L 153887))) (N (N (L 29387) (L 127031)) (N (L 76541) (L 181889)))))) (N (N (N (N (N (L 1319) (L 85427)) (N (L 36899) (L 136709))) (N (N (L 17387) (L 110819)) (N (L 60167) (L 163991)))) (N (N (N (L 7877) (L 97607)) (N (L 48857) (L 150959))) (N (N (L 26891) (L 122651)) (N (L 72869) (L 178907))))) (N (N (N (N (L 4217) (L 91571)) (N (L 42839) (L 144167))) (N (N (L 21557) (L 117191)) (N (L 67217) (L 172517)))) (N (N (N (L 12107) (L 103991)) (N (L 54419) (L 157049))) (N (N (L 32117) (L 130199)) (N (L 79901) (L 0))))))) (N (N (N (N (N (N (L 659) (L 84059)) (N (L 35279) (L 135347))) (N (N (L 16067) (L 109139)) (N (L 58601) (L 161969)))) (N (N (N (L 6791) (L 96179)) (N (L 47657) (L 149531))) (N (N (L 25469) (L 121607)) (N (L 71411) (L 177677))))) (N (N (N (N (L 3527) (L 90071)) (N (L 41519) (L 142589))) (N (N (L 20549) (L 115601)) (N (L 65579) (L 170537)))) (N (N (N (L 11057) (L 102299)) (N (L 52709) (L 155381))) (N (N (L 30869) (L 128657)) (N (L 78437) (L 0)))))) (N (N (N (N (N (L 2027) (L 87119)) (N (L 38447) (L 138449))) (N (N (L 18059) (L 112361)) (N (L 62189) (L 166301)))) (N (N (N (L 8999) (L 98897)) (N (L 49787) (L 152081))) (N (N (L 27941) (L 124769)) (N (L 74759) (L 180539))))) (N (N (N (N (L 4967) (L 93239)) (N (L 44201) (L 146057))) (N (N (L 22571) (L 118247)) (N (L 69029) (L 174569)))) (N (N (N (L 13709) (L 105767)) (N (L 55931) (L 158759))) (N (N (L 32969) (L 131837)) (N (L 81041) (L 0)))))))
private def twinSub_14 : BTree ℕ := N (N (N (N (N (N (N (L 197) (L 82529)) (N (L 34211) (L 133709))) (N (N (L 14627) (L 107507)) (N (L 57269) (L 160637)))) (N (N (N (L 5879) (L 94439)) (N (L 46181) (L 148469))) (N (N (L 23687) (L 119921)) (N (L 70379) (L 176327))))) (N (N (N (N (L 2789) (L 88589)) (N (L 39839) (L 140759))) (N (N (L 19469) (L 113759)) (N (L 64187) (L 168449)))) (N (N (N (L 10037) (L 101111)) (N (L 51341) (L 153911))) (N (N (L 29399) (L 127079)) (N (L 76649) (L 182009)))))) (N (N (N (N (N (L 1427) (L 85451)) (N (L 36929) (L 136751))) (N (N (L 17417) (L 110879)) (N (L 60257) (L 164147)))) (N (N (N (L 7949) (L 97649)) (N (L 48869) (L 150989))) (N (N (L 26951) (L 122741)) (N (L 73037) (L 178931))))) (N (N (N (N (L 4229) (L 91811)) (N (L 42899) (L 144407))) (N (N (L 21587) (L 117239)) (N (L 67271) (L 173021)))) (N (N (N (L 12161) (L 104087)) (N (L 54497) (L 157217))) (N (N (L 32141) (L 130259)) (N (L 79997) (L 0))))))) (N (N (N (N (N (N (L 809) (L 84179)) (N (L 35447) (L 135389))) (N (N (L 16139) (L 109169)) (N (L 58787) (L 162287)))) (N (N (N (L 6827) (L 96221)) (N (L 47699) (L 149561))) (N (N (L 25577) (L 121631)) (N (L 71471) (L 177761))))) (N (N (N (N (L 3539) (L 90197)) (N (L 41609) (L 142607))) (N (N (L 20639) (L 115769)) (N (L 65699) (L 170759)))) (N (N (N (L 11069) (L 102407)) (N (L 52859) (L 155537))) (N (N (L 31079) (L 128747)) (N (L 78509) (L 0)))))) (N (N (N (N (N (L 2081) (L 87149)) (N (L 38459) (L 138569))) (N (N (L 18119) (L 112571)) (N (L 62297) (L 166349)))) (N (N (N (L 9011) (L 98909)) (N (L 49919) (L 152417))) (N (N (L 28097) (L 124781)) (N (L 75011) (L 180749))))) (N (N (N (N (L 5009) (L 93251)) (N (L 44267) (L 146297))) (N (N (L 22619) (L 118409)) (N (L 69149) (L 174761)))) (N (N (N (L 13721) (L 106031)) (N (L 56039) (L 159167))) (N (N (L 33071) (L 131891)) (N (L 81047) (L 0)))))))
private def twinSub_15 : BTree ℕ := N (N (N (N (N (N (N (L 227) (L 82559)) (N (L 34259) (L 133811))) (N (N (L 14867) (L 107717)) (N (L 57329) (L 160649)))) (N (N (N (L 6089) (L 94529)) (N (L 46271) (L 148667))) (N (N (L 23741) (L 119981)) (N (L 70457) (L 176417))))) (N (N (N (N (L 2801) (L 88607)) (N (L 40037) (L 140837))) (N (N (L 19541) (L 113777)) (N (L 64301) (L 168599)))) (N (N (N (L 10067) (L 101117)) (N (L 51347) (L 153947))) (N (N (L 29567) (L 127217)) (N (L 76829) (L 182027)))))) (N (N (N (N (N (L 1451) (L 85619)) (N (L 37019) (L 136811))) (N (N (L 17489) (L 110921)) (N (L 60647) (L 164231)))) (N (N (N (L 8009) (L 97787)) (N (L 48989) (L 151007))) (N (N (L 27059) (L 122867)) (N (L 73061) (L 179381))))) (N (N (N (N (L 4241) (L 91967)) (N (L 43049) (L 144479))) (N (N (L 21599) (L 117329)) (N (L 67409) (L 173189)))) (N (N (N (L 12239) (L 104147)) (N (L 54539) (L 157229))) (N (N (L 32189) (L 130367)) (N (L 80147) (L 0))))))) (N (N (N (N (N (N (L 821) (L 84221)) (N (L 35507) (L 135431))) (N (N (L 16187) (L 109199)) (N (L 58907) (L 162389)))) (N (N (N (L 6869) (L 96329)) (N (L 47711) (L 149627))) (N (N (L 25601) (L 121787)) (N (L 71549) (L 177839))))) (N (N (N (N (L 3557) (L 90371)) (N (L 41759) (L 142697))) (N (N (L 20717) (L 115781)) (N (L 65717) (L 171047)))) (N (N (N (L 11117) (L 102497)) (N (L 52901) (L 155579))) (N (N (L 31121) (L 128831)) (N (L 78539) (L 0)))))) (N (N (N (N (N (L 2087) (L 87179)) (N (L 38567) (L 138797))) (N (N (L 18131) (L 112601)) (N (L 62927) (L 166601)))) (N (N (N (L 9041) (L 98927)) (N (L 49937) (L 152441))) (N (N (L 28109) (L 124907)) (N (L 75167) (L 180797))))) (N (N (N (N (L 5021) (L 93281)) (N (L 44279) (L 146381))) (N (N (L 22637) (L 118619)) (N (L 69191) (L 174929)))) (N (N (N (L 13757) (L 106121)) (N (L 56099) (L 159191))) (N (N (L 33149) (L 131939)) (N (L 81197) (L 0)))))))
private def twinTree : BTree ℕ := N (N (N (N (twinSub_0) (twinSub_8)) (N (twinSub_4) (twinSub_12))) (N (N (twinSub_2) (twinSub_10)) (N (twinSub_6) (twinSub_14)))) (N (N (N (twinSub_1) (twinSub_9)) (N (twinSub_5) (twinSub_13))) (N (N (twinSub_3) (twinSub_11)) (N (twinSub_7) (twinSub_15))))

private def twinAt (k : ℕ) : ℕ := twinTree.get k

private def witSub_0 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (2, 2)) (L (13, 1026))) (N (L (6, 514)) (L (10, 1538)))) (N (N (L (8, 257)) (L (7, 1282))) (N (L (5, 770)) (L (5, 1794))))) (N (N (N (L (13, 129)) (L (27, 1148))) (N (L (17, 641)) (L (35, 1660)))) (N (N (L (17, 383)) (L (43, 1399))) (N (L (24, 894)) (L (3, 1922)))))) (N (N (N (N (L (3, 66)) (L (35, 1083))) (N (L (4, 578)) (L (9, 1602)))) (N (N (L (7, 321)) (L (9, 1346))) (N (L (2, 834)) (L (6, 1858))))) (N (N (N (L (7, 194)) (L (21, 1215))) (N (L (5, 706)) (L (11, 1729)))) (N (N (L (5, 450)) (L (9, 1474))) (N (L (3, 962)) (L (11, 1986))))))) (N (N (N (N (N (L (7, 32)) (L (6, 1058))) (N (L (11, 546)) (L (11, 1569)))) (N (N (L (20, 287)) (L (21, 1311))) (N (L (5, 802)) (L (8, 1826))))) (N (N (N (L (13, 161)) (L (7, 1186))) (N (L (5, 674)) (L (10, 1698)))) (N (N (L (24, 414)) (L (3, 1442))) (N (L (8, 930)) (L (5, 1954)))))) (N (N (N (N (L (16, 95)) (L (34, 1114))) (N (L (24, 606)) (L (19, 1630)))) (N (N (L (7, 353)) (L (6, 1377))) (N (L (15, 865)) (L (2, 1890))))) (N (N (N (L (13, 226)) (L (12, 1250))) (N (L (18, 736)) (L (3, 1762)))) (N (N (L (34, 472)) (L (3, 1506))) (N (L (10, 994)) (L (0, 0)))))))) (N (N (N (N (N (N (L (3, 18)) (L (5, 1042))) (N (L (9, 530)) (L (20, 1553)))) (N (N (L (4, 274)) (L (18, 1297))) (N (L (5, 786)) (L (16, 1808))))) (N (N (N (L (8, 146)) (L (10, 1169))) (N (L (21, 654)) (L (7, 1682)))) (N (N (L (15, 402)) (L (29, 1425))) (N (L (17, 911)) (L (6, 1938)))))) (N (N (N (N (L (12, 81)) (L (3, 1106))) (N (L (27, 590)) (L (20, 1617)))) (N (N (L (22, 333)) (L (32, 1360))) (N (L (32, 845)) (L (10, 1874))))) (N (N (N (L (13, 209)) (L (8, 1234))) (N (L (6, 722)) (L (9, 1745)))) (N (N (L (20, 464)) (L (86, 1467))) (N (L (52, 965)) (L (0, 0))))))) (N (N (N (N (N (L (13, 47)) (L (3, 1074))) (N (L (5, 562)) (L (6, 1586)))) (N (N (L (7, 306)) (L (10, 1330))) (N (L (16, 817)) (L (4, 1842))))) (N (N (N (L (3, 178)) (L (3, 1202))) (N (L (11, 689)) (L (8, 1714)))) (N (N (L (6, 434)) (L (7, 1458))) (N (L (8, 946)) (L (52, 1954)))))) (N (N (N (N (L (10, 111)) (L (26, 1135))) (N (L (29, 623)) (L (27, 1647)))) (N (N (L (11, 368)) (L (6, 1394))) (N (L (13, 882)) (L (12, 1905))))) (N (N (N (L (23, 238)) (L (8, 1266))) (N (L (22, 751)) (L (8, 1778)))) (N (N (L (8, 497)) (L (3, 1522))) (N (L (17, 1009)) (L (0, 0))))))))
private def witSub_1 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (2, 3)) (L (27, 1023))) (N (L (4, 515)) (L (15, 1538)))) (N (N (L (5, 259)) (L (6, 1283))) (N (L (17, 770)) (L (7, 1795))))) (N (N (N (L (11, 131)) (L (22, 1152))) (N (L (22, 640)) (L (36, 1659)))) (N (N (L (9, 387)) (L (3, 1411))) (N (L (2, 899)) (L (20, 1923)))))) (N (N (N (N (L (10, 66)) (L (5, 1091))) (N (L (6, 579)) (L (26, 1600)))) (N (N (L (18, 321)) (L (4, 1347))) (N (L (6, 835)) (L (7, 1859))))) (N (N (N (L (11, 194)) (L (22, 1216))) (N (L (10, 706)) (L (6, 1731)))) (N (N (L (6, 451)) (L (27, 1472))) (N (L (11, 963)) (L (3, 1987))))))) (N (N (N (N (N (L (11, 35)) (L (24, 1054))) (N (L (8, 547)) (L (13, 1570)))) (N (N (L (13, 291)) (L (9, 1315))) (N (L (15, 801)) (L (12, 1827))))) (N (N (N (L (22, 158)) (L (27, 1183))) (N (L (20, 675)) (L (8, 1699)))) (N (N (L (12, 418)) (L (3, 1443))) (N (L (19, 930)) (L (30, 1949)))))) (N (N (N (N (L (12, 98)) (L (13, 1122))) (N (L (7, 610)) (L (10, 1635)))) (N (N (L (12, 353)) (L (5, 1379))) (N (L (19, 863)) (L (35, 1885))))) (N (N (N (L (11, 227)) (L (4, 1251))) (N (L (7, 739)) (L (5, 1763)))) (N (N (L (8, 483)) (L (11, 1507))) (N (L (15, 994)) (L (0, 0)))))))) (N (N (N (N (N (N (L (5, 19)) (L (19, 1039))) (N (L (5, 531)) (L (36, 1547)))) (N (N (L (6, 275)) (L (13, 1298))) (N (L (24, 784)) (L (21, 1806))))) (N (N (N (L (5, 147)) (L (15, 1171))) (N (L (12, 659)) (L (11, 1682)))) (N (N (L (8, 403)) (L (30, 1426))) (N (L (18, 914)) (L (11, 1937)))))) (N (N (N (N (L (15, 81)) (L (2, 1107))) (N (L (9, 595)) (L (6, 1619)))) (N (N (L (11, 338)) (L (6, 1363))) (N (L (40, 844)) (L (7, 1875))))) (N (N (N (L (5, 211)) (L (74, 1215))) (N (L (17, 723)) (L (5, 1747)))) (N (N (L (35, 460)) (L (8, 1491))) (N (L (23, 976)) (L (0, 0))))))) (N (N (N (N (N (L (3, 51)) (L (9, 1075))) (N (L (23, 559)) (L (11, 1586)))) (N (N (L (9, 305)) (L (6, 1331))) (N (L (3, 819)) (L (14, 1842))))) (N (N (N (L (7, 179)) (L (12, 1203))) (N (L (5, 691)) (L (21, 1711)))) (N (N (L (21, 432)) (L (5, 1459))) (N (L (17, 946)) (L (5, 1971)))))) (N (N (N (N (L (12, 114)) (L (4, 1139))) (N (L (13, 626)) (L (37, 1648)))) (N (N (L (9, 371)) (L (33, 1387))) (N (L (25, 880)) (L (8, 1907))))) (N (N (N (L (8, 243)) (L (17, 1265))) (N (L (22, 754)) (L (12, 1778)))) (N (N (L (6, 499)) (L (4, 1523))) (N (L (17, 1010)) (L (0, 0))))))))
private def witSub_2 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (3, 4)) (L (12, 1027))) (N (L (17, 516)) (L (13, 1540)))) (N (N (L (17, 256)) (L (22, 1279))) (N (L (24, 767)) (L (6, 1796))))) (N (N (N (L (22, 128)) (L (7, 1156))) (N (L (8, 644)) (L (6, 1668)))) (N (N (L (30, 379)) (L (5, 1412))) (N (L (17, 900)) (L (17, 1924)))))) (N (N (N (N (L (5, 68)) (L (4, 1092))) (N (L (11, 577)) (L (30, 1600)))) (N (N (L (4, 324)) (L (6, 1348))) (N (L (16, 833)) (L (2, 1860))))) (N (N (N (L (3, 196)) (L (13, 1220))) (N (L (17, 706)) (L (13, 1732)))) (N (N (L (7, 452)) (L (22, 1475))) (N (L (16, 962)) (L (9, 1987))))))) (N (N (N (N (N (L (3, 36)) (L (10, 1060))) (N (L (10, 547)) (L (8, 1572)))) (N (N (L (4, 292)) (L (6, 1316))) (N (L (3, 804)) (L (15, 1827))))) (N (N (N (L (13, 163)) (L (13, 1188))) (N (L (14, 676)) (L (7, 1700)))) (N (N (L (13, 419)) (L (10, 1443))) (N (L (3, 932)) (L (13, 1955)))))) (N (N (N (N (L (5, 100)) (L (7, 1124))) (N (L (20, 608)) (L (17, 1635)))) (N (N (L (23, 350)) (L (9, 1378))) (N (L (13, 867)) (L (12, 1892))))) (N (N (N (L (7, 228)) (L (11, 1252))) (N (L (13, 737)) (L (15, 1763)))) (N (N (L (8, 484)) (L (9, 1508))) (N (L (29, 991)) (L (0, 0)))))))) (N (N (N (N (N (N (L (10, 17)) (L (22, 1038))) (N (L (3, 532)) (L (5, 1556)))) (N (N (L (5, 276)) (L (13, 1299))) (N (L (10, 788)) (L (24, 1811))))) (N (N (N (L (7, 148)) (L (9, 1172))) (N (L (17, 659)) (L (8, 1684)))) (N (N (L (14, 404)) (L (13, 1428))) (N (L (22, 912)) (L (3, 1940)))))) (N (N (N (N (L (19, 81)) (L (18, 1106))) (N (L (10, 596)) (L (30, 1616)))) (N (N (L (8, 340)) (L (4, 1364))) (N (L (42, 843)) (L (12, 1876))))) (N (N (N (L (5, 212)) (L (5, 1236))) (N (L (21, 721)) (L (15, 1745)))) (N (N (L (22, 465)) (L (5, 1492))) (N (L (2, 980)) (L (0, 0))))))) (N (N (N (N (N (L (7, 51)) (L (15, 1075))) (N (L (17, 562)) (L (5, 1588)))) (N (N (L (12, 306)) (L (24, 1329))) (N (L (4, 820)) (L (34, 1837))))) (N (N (N (L (33, 171)) (L (70, 1181))) (N (L (10, 691)) (L (6, 1716)))) (N (N (L (8, 436)) (L (12, 1460))) (N (L (22, 947)) (L (5, 1972)))))) (N (N (N (N (L (7, 116)) (L (7, 1140))) (N (L (5, 628)) (L (30, 1650)))) (N (N (L (15, 372)) (L (23, 1391))) (N (L (13, 884)) (L (17, 1908))))) (N (N (N (L (19, 243)) (L (17, 1266))) (N (L (46, 747)) (L (19, 1778)))) (N (N (L (5, 500)) (L (14, 1524))) (N (L (4, 1012)) (L (0, 0))))))))
private def witSub_3 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (3, 5)) (L (15, 1029))) (N (L (3, 517)) (L (6, 1541)))) (N (N (L (3, 261)) (L (22, 1280))) (N (L (5, 773)) (L (10, 1796))))) (N (N (N (L (7, 132)) (L (10, 1156))) (N (L (21, 645)) (L (10, 1669)))) (N (N (L (3, 389)) (L (14, 1412))) (N (L (18, 899)) (L (33, 1920)))))) (N (N (N (N (L (6, 69)) (L (5, 1093))) (N (L (18, 578)) (L (36, 1599)))) (N (N (L (27, 323)) (L (10, 1348))) (N (L (19, 836)) (L (13, 1860))))) (N (N (N (L (2, 197)) (L (13, 1221))) (N (L (15, 709)) (L (4, 1733)))) (N (N (L (11, 453)) (L (12, 1477))) (N (L (51, 949)) (L (15, 1987))))))) (N (N (N (N (N (L (4, 37)) (L (13, 1061))) (N (L (7, 549)) (L (14, 1573)))) (N (N (L (6, 293)) (L (20, 1315))) (N (L (11, 805)) (L (6, 1829))))) (N (N (N (L (24, 160)) (L (22, 1186))) (N (L (27, 675)) (L (13, 1700)))) (N (N (L (11, 421)) (L (12, 1444))) (N (L (28, 928)) (L (3, 1957)))))) (N (N (N (N (L (12, 99)) (L (22, 1121))) (N (L (10, 613)) (L (12, 1637)))) (N (N (L (5, 357)) (L (15, 1379))) (N (L (23, 867)) (L (22, 1888))))) (N (N (N (L (12, 229)) (L (13, 1251))) (N (L (3, 741)) (L (51, 1752)))) (N (N (L (14, 484)) (L (21, 1505))) (N (L (30, 993)) (L (0, 0)))))))) (N (N (N (N (N (N (L (8, 21)) (L (24, 1043))) (N (L (23, 526)) (L (5, 1557)))) (N (N (L (20, 274)) (L (18, 1299))) (N (L (45, 777)) (L (31, 1808))))) (N (N (N (L (12, 148)) (L (11, 1173))) (N (L (13, 660)) (L (15, 1684)))) (N (N (L (17, 404)) (L (36, 1423))) (N (L (6, 917)) (L (9, 1941)))))) (N (N (N (N (L (2, 85)) (L (34, 1105))) (N (L (7, 597)) (L (3, 1621)))) (N (N (L (5, 341)) (L (5, 1365))) (N (L (6, 853)) (L (29, 1872))))) (N (N (N (L (22, 206)) (L (42, 1228))) (N (L (7, 725)) (L (30, 1743)))) (N (N (L (26, 464)) (L (10, 1493))) (N (L (12, 981)) (L (0, 0))))))) (N (N (N (N (N (L (5, 53)) (L (13, 1076))) (N (L (29, 559)) (L (21, 1587)))) (N (N (L (6, 309)) (L (17, 1333))) (N (L (38, 813)) (L (26, 1842))))) (N (N (N (L (6, 181)) (L (20, 1204))) (N (L (24, 687)) (L (16, 1717)))) (N (N (L (22, 433)) (L (26, 1459))) (N (L (7, 949)) (L (9, 1973)))))) (N (N (N (N (L (13, 115)) (L (10, 1141))) (N (L (6, 629)) (L (39, 1649)))) (N (N (L (26, 365)) (L (5, 1397))) (N (L (36, 876)) (L (8, 1909))))) (N (N (N (L (31, 238)) (L (44, 1256))) (N (L (19, 756)) (L (22, 1775)))) (N (N (L (31, 488)) (L (27, 1521))) (N (L (11, 1013)) (L (0, 0))))))))
private def witSub_4 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (4, 6)) (L (5, 1030))) (N (L (4, 518)) (L (3, 1542)))) (N (N (L (8, 262)) (L (23, 1281))) (N (L (88, 741)) (L (27, 1792))))) (N (N (N (L (7, 133)) (L (46, 1142))) (N (L (4, 646)) (L (8, 1670)))) (N (N (L (4, 390)) (L (2, 1414))) (N (L (26, 897)) (L (12, 1925)))))) (N (N (N (N (L (5, 70)) (L (6, 1094))) (N (L (23, 577)) (L (8, 1606)))) (N (N (L (2, 326)) (L (3, 1350))) (N (L (14, 837)) (L (18, 1861))))) (N (N (N (L (5, 197)) (L (3, 1222))) (N (L (22, 708)) (L (7, 1734)))) (N (N (L (24, 448)) (L (10, 1478))) (N (L (19, 966)) (L (7, 1990))))))) (N (N (N (N (N (L (3, 38)) (L (16, 1061))) (N (L (19, 547)) (L (51, 1557)))) (N (N (L (11, 294)) (L (3, 1318))) (N (L (7, 806)) (L (10, 1829))))) (N (N (N (L (4, 166)) (L (3, 1190))) (N (L (8, 678)) (L (17, 1701)))) (N (N (L (3, 422)) (L (2, 1446))) (N (L (31, 926)) (L (9, 1957)))))) (N (N (N (N (L (3, 102)) (L (24, 1124))) (N (L (6, 614)) (L (17, 1638)))) (N (N (L (2, 358)) (L (20, 1378))) (N (L (24, 869)) (L (8, 1894))))) (N (N (N (L (4, 230)) (L (15, 1254))) (N (L (18, 742)) (L (5, 1766)))) (N (N (L (5, 486)) (L (13, 1509))) (N (L (22, 996)) (L (0, 0)))))))) (N (N (N (N (N (N (L (3, 22)) (L (3, 1046))) (N (L (7, 534)) (L (14, 1558)))) (N (N (L (7, 278)) (L (18, 1300))) (N (L (6, 790)) (L (9, 1814))))) (N (N (N (L (9, 150)) (L (9, 1174))) (N (L (11, 661)) (L (6, 1686)))) (N (N (L (31, 403)) (L (9, 1429))) (N (L (5, 918)) (L (13, 1940)))))) (N (N (N (N (L (6, 86)) (L (6, 1110))) (N (L (12, 598)) (L (13, 1621)))) (N (N (L (5, 342)) (L (10, 1366))) (N (L (10, 854)) (L (9, 1877))))) (N (N (N (L (5, 214)) (L (44, 1229))) (N (L (6, 726)) (L (4, 1750)))) (N (N (L (13, 469)) (L (23, 1492))) (N (L (7, 982)) (L (0, 0))))))) (N (N (N (N (N (L (9, 52)) (L (13, 1078))) (N (L (4, 566)) (L (69, 1571)))) (N (N (L (13, 307)) (L (30, 1330))) (N (L (13, 822)) (L (27, 1843))))) (N (N (N (L (10, 182)) (L (27, 1200))) (N (L (15, 691)) (L (23, 1716)))) (N (N (L (3, 438)) (L (7, 1462))) (N (L (6, 950)) (L (13, 1973)))))) (N (N (N (N (L (5, 118)) (L (8, 1142))) (N (L (17, 627)) (L (51, 1644)))) (N (N (L (4, 374)) (L (10, 1398))) (N (L (8, 886)) (L (10, 1909))))) (N (N (N (L (13, 245)) (L (53, 1254))) (N (L (2, 758)) (L (5, 1782)))) (N (N (L (5, 502)) (L (9, 1526))) (N (L (6, 1014)) (L (0, 0))))))))
private def witSub_5 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (3, 7)) (L (6, 1031))) (N (L (12, 518)) (L (10, 1542)))) (N (N (L (17, 262)) (L (6, 1287))) (N (L (13, 774)) (L (15, 1797))))) (N (N (N (L (4, 135)) (L (9, 1158))) (N (L (6, 647)) (L (4, 1671)))) (N (N (L (17, 388)) (L (28, 1409))) (N (L (5, 903)) (L (13, 1926)))))) (N (N (N (N (L (6, 71)) (L (3, 1095))) (N (L (17, 582)) (L (27, 1604)))) (N (N (L (33, 321)) (L (3, 1351))) (N (L (5, 839)) (L (12, 1863))))) (N (N (N (L (14, 198)) (L (18, 1223))) (N (L (6, 711)) (L (6, 1735)))) (N (N (L (8, 454)) (L (5, 1479))) (N (L (3, 967)) (L (6, 1991))))))) (N (N (N (N (N (L (5, 39)) (L (3, 1063))) (N (L (18, 549)) (L (21, 1573)))) (N (N (L (8, 295)) (L (2, 1319))) (N (L (22, 802)) (L (6, 1831))))) (N (N (N (L (10, 167)) (L (65, 1175))) (N (L (7, 679)) (L (3, 1703)))) (N (N (L (22, 423)) (L (18, 1444))) (N (L (2, 935)) (L (13, 1958)))))) (N (N (N (N (L (8, 103)) (L (4, 1127))) (N (L (7, 615)) (L (31, 1633)))) (N (N (L (6, 359)) (L (23, 1382))) (N (L (13, 871)) (L (18, 1893))))) (N (N (N (L (7, 231)) (L (9, 1255))) (N (L (6, 743)) (L (14, 1766)))) (N (N (L (13, 487)) (L (56, 1493))) (N (L (36, 992)) (L (0, 0)))))))) (N (N (N (N (N (N (L (5, 23)) (L (38, 1036))) (N (L (10, 535)) (L (19, 1558)))) (N (N (L (2, 279)) (L (30, 1297))) (N (L (4, 791)) (L (13, 1814))))) (N (N (N (L (4, 151)) (L (6, 1175))) (N (L (3, 663)) (L (3, 1687)))) (N (N (L (7, 407)) (L (6, 1431))) (N (L (5, 919)) (L (3, 1943)))))) (N (N (N (N (L (5, 87)) (L (58, 1097))) (N (L (45, 591)) (L (5, 1623)))) (N (N (L (42, 327)) (L (22, 1363))) (N (L (8, 855)) (L (39, 1873))))) (N (N (N (L (6, 215)) (L (35, 1232))) (N (L (9, 727)) (L (5, 1751)))) (N (N (L (32, 464)) (L (25, 1492))) (N (L (3, 983)) (L (0, 0))))))) (N (N (N (N (N (L (13, 51)) (L (7, 1079))) (N (L (9, 567)) (L (6, 1591)))) (N (N (L (8, 311)) (L (27, 1331))) (N (L (16, 822)) (L (20, 1846))))) (N (N (N (L (7, 183)) (L (17, 1206))) (N (L (7, 694)) (L (17, 1718)))) (N (N (L (6, 439)) (L (88, 1429))) (N (L (13, 951)) (L (26, 1968)))))) (N (N (N (N (L (22, 110)) (L (5, 1143))) (N (L (2, 631)) (L (6, 1655)))) (N (N (L (22, 371)) (L (5, 1399))) (N (L (17, 886)) (L (17, 1911))))) (N (N (N (L (2, 247)) (L (6, 1271))) (N (L (9, 759)) (L (9, 1783)))) (N (N (L (15, 500)) (L (11, 1527))) (N (L (3, 1015)) (L (0, 0))))))))
private def witSub_6 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (5, 8)) (L (10, 1030))) (N (L (4, 520)) (L (15, 1542)))) (N (N (L (8, 264)) (L (23, 1284))) (N (L (26, 770)) (L (10, 1800))))) (N (N (N (L (11, 135)) (L (15, 1158))) (N (L (11, 648)) (L (17, 1671)))) (N (N (L (23, 387)) (L (22, 1413))) (N (L (8, 904)) (L (13, 1927)))))) (N (N (N (N (L (17, 70)) (L (13, 1092))) (N (L (28, 577)) (L (9, 1608)))) (N (N (L (7, 328)) (L (13, 1350))) (N (L (15, 839)) (L (6, 1864))))) (N (N (N (L (17, 198)) (L (23, 1223))) (N (L (23, 710)) (L (23, 1732)))) (N (N (L (6, 456)) (L (37, 1473))) (N (L (24, 965)) (L (10, 1992))))))) (N (N (N (N (N (L (7, 40)) (L (10, 1064))) (N (L (31, 545)) (L (22, 1575)))) (N (N (L (12, 295)) (L (30, 1317))) (N (L (5, 808)) (L (11, 1832))))) (N (N (N (L (5, 168)) (L (15, 1191))) (N (L (10, 680)) (L (24, 1699)))) (N (N (L (4, 424)) (L (13, 1447))) (N (L (5, 935)) (L (11, 1959)))))) (N (N (N (N (L (4, 104)) (L (5, 1128))) (N (L (16, 614)) (L (12, 1639)))) (N (N (L (13, 358)) (L (2, 1384))) (N (L (9, 872)) (L (27, 1890))))) (N (N (N (L (19, 229)) (L (5, 1256))) (N (L (4, 744)) (L (8, 1768)))) (N (N (L (2, 488)) (L (5, 1512))) (N (L (8, 1000)) (L (0, 0)))))))) (N (N (N (N (N (N (L (7, 24)) (L (8, 1048))) (N (L (14, 535)) (L (34, 1553)))) (N (N (L (12, 278)) (L (22, 1301))) (N (L (7, 792)) (L (18, 1814))))) (N (N (N (L (10, 151)) (L (35, 1170))) (N (L (16, 664)) (L (7, 1687)))) (N (N (L (30, 405)) (L (10, 1432))) (N (L (4, 920)) (L (4, 1944)))))) (N (N (N (N (L (5, 88)) (L (7, 1112))) (N (L (38, 593)) (L (7, 1624)))) (N (N (L (17, 342)) (L (24, 1366))) (N (L (8, 856)) (L (7, 1880))))) (N (N (N (L (5, 216)) (L (7, 1240))) (N (L (15, 727)) (L (62, 1732)))) (N (N (L (15, 471)) (L (22, 1494))) (N (L (7, 984)) (L (0, 0))))))) (N (N (N (N (N (L (12, 55)) (L (4, 1080))) (N (L (14, 567)) (L (47, 1580)))) (N (N (L (3, 312)) (L (6, 1336))) (N (L (11, 823)) (L (17, 1848))))) (N (N (N (L (5, 184)) (L (37, 1198))) (N (L (4, 696)) (L (25, 1717)))) (N (N (L (10, 440)) (L (13, 1462))) (N (L (5, 952)) (L (9, 1975)))))) (N (N (N (N (L (3, 120)) (L (3, 1144))) (N (L (9, 632)) (L (43, 1648)))) (N (N (L (13, 374)) (L (6, 1400))) (N (L (6, 888)) (L (5, 1912))))) (N (N (N (L (43, 234)) (L (28, 1265))) (N (L (13, 760)) (L (30, 1777)))) (N (N (L (10, 504)) (L (15, 1528))) (N (L (27, 1008)) (L (0, 0))))))))
private def witSub_7 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (2, 9)) (L (5, 1033))) (N (L (6, 521)) (L (22, 1544)))) (N (N (L (11, 264)) (L (5, 1289))) (N (L (13, 776)) (L (17, 1799))))) (N (N (N (L (3, 137)) (L (9, 1161))) (N (L (26, 645)) (L (24, 1671)))) (N (N (L (20, 391)) (L (10, 1417))) (N (L (8, 905)) (L (5, 1929)))))) (N (N (N (N (L (6, 73)) (L (17, 1097))) (N (L (3, 585)) (L (21, 1609)))) (N (N (L (6, 329)) (L (5, 1353))) (N (L (3, 841)) (L (5, 1865))))) (N (N (N (L (6, 201)) (L (29, 1223))) (N (L (22, 711)) (L (15, 1737)))) (N (N (L (13, 455)) (L (46, 1472))) (N (L (28, 964)) (L (7, 1993))))))) (N (N (N (N (N (L (11, 40)) (L (19, 1062))) (N (L (26, 550)) (L (26, 1574)))) (N (N (L (15, 295)) (L (34, 1316))) (N (L (18, 806)) (L (9, 1833))))) (N (N (N (L (7, 169)) (L (3, 1193))) (N (L (5, 681)) (L (34, 1693)))) (N (N (L (3, 425)) (L (3, 1449))) (N (L (4, 937)) (L (8, 1961)))))) (N (N (N (N (L (5, 105)) (L (3, 1129))) (N (L (13, 616)) (L (13, 1641)))) (N (N (L (22, 356)) (L (12, 1385))) (N (L (15, 872)) (L (40, 1889))))) (N (N (N (L (10, 233)) (L (22, 1256))) (N (L (10, 745)) (L (22, 1767)))) (N (N (L (6, 489)) (L (7, 1513))) (N (L (7, 1001)) (L (0, 0)))))))) (N (N (N (N (N (N (L (10, 24)) (L (7, 1049))) (N (L (2, 537)) (L (17, 1560)))) (N (N (L (2, 281)) (L (27, 1300))) (N (L (11, 793)) (L (3, 1817))))) (N (N (N (L (5, 153)) (L (21, 1177))) (N (L (62, 646)) (L (11, 1688)))) (N (N (L (11, 409)) (L (13, 1433))) (N (L (19, 920)) (L (20, 1941)))))) (N (N (N (N (L (3, 89)) (L (3, 1113))) (N (L (7, 600)) (L (40, 1615)))) (N (N (L (30, 337)) (L (12, 1369))) (N (L (17, 855)) (L (11, 1881))))) (N (N (N (L (13, 217)) (L (4, 1241))) (N (L (20, 727)) (L (15, 1751)))) (N (N (L (9, 472)) (L (9, 1497))) (N (L (11, 985)) (L (0, 0))))))) (N (N (N (N (N (L (2, 57)) (L (13, 1080))) (N (L (5, 569)) (L (9, 1593)))) (N (N (L (26, 302)) (L (15, 1337))) (N (L (13, 824)) (L (51, 1837))))) (N (N (N (L (14, 185)) (L (8, 1209))) (N (L (11, 696)) (L (27, 1716)))) (N (N (L (15, 439)) (L (60, 1449))) (N (L (21, 950)) (L (8, 1977)))))) (N (N (N (N (L (8, 121)) (L (10, 1145))) (N (L (8, 633)) (L (22, 1652)))) (N (N (L (2, 377)) (L (11, 1400))) (N (L (23, 887)) (L (5, 1913))))) (N (N (N (L (22, 246)) (L (73, 1249))) (N (L (3, 761)) (L (40, 1774)))) (N (N (L (14, 504)) (L (5, 1529))) (N (L (5, 1017)) (L (0, 0))))))))
private def witSub_8 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (5, 10)) (L (9, 1034))) (N (L (4, 522)) (L (6, 1546)))) (N (N (L (7, 266)) (L (10, 1289))) (N (L (4, 778)) (L (9, 1801))))) (N (N (N (L (2, 138)) (L (6, 1162))) (N (L (18, 649)) (L (37, 1669)))) (N (N (L (47, 375)) (L (5, 1418))) (N (L (14, 905)) (L (5, 1930)))))) (N (N (N (N (L (10, 73)) (L (6, 1098))) (N (L (9, 586)) (L (40, 1605)))) (N (N (L (5, 330)) (L (24, 1346))) (N (L (7, 841)) (L (9, 1866))))) (N (N (N (L (11, 200)) (L (5, 1226))) (N (L (27, 710)) (L (11, 1738)))) (N (N (L (18, 458)) (L (55, 1470))) (N (L (9, 970)) (L (12, 1993))))))) (N (N (N (N (N (L (16, 38)) (L (10, 1066))) (N (L (7, 554)) (L (35, 1573)))) (N (N (L (33, 290)) (L (13, 1321))) (N (L (6, 810)) (L (8, 1834))))) (N (N (N (L (3, 170)) (L (15, 1192))) (N (L (14, 680)) (L (28, 1701)))) (N (N (L (4, 426)) (L (9, 1450))) (N (L (15, 938)) (L (6, 1962)))))) (N (N (N (N (L (6, 106)) (L (3, 1130))) (N (L (10, 618)) (L (16, 1641)))) (N (N (L (7, 362)) (L (9, 1386))) (N (L (14, 874)) (L (38, 1891))))) (N (N (N (L (5, 234)) (L (5, 1258))) (N (L (13, 746)) (L (26, 1766)))) (N (N (L (27, 483)) (L (6, 1514))) (N (L (2, 1002)) (L (0, 0)))))))) (N (N (N (N (N (N (L (5, 26)) (L (37, 1039))) (N (L (20, 535)) (L (13, 1561)))) (N (N (L (12, 282)) (L (22, 1303))) (N (L (17, 791)) (L (5, 1818))))) (N (N (N (L (3, 154)) (L (3, 1178))) (N (L (25, 664)) (L (83, 1663)))) (N (N (L (18, 409)) (L (4, 1434))) (N (L (21, 920)) (L (24, 1939)))))) (N (N (N (N (L (4, 90)) (L (12, 1114))) (N (L (5, 602)) (L (10, 1626)))) (N (N (L (22, 343)) (L (4, 1370))) (N (L (13, 858)) (L (21, 1881))))) (N (N (N (L (12, 218)) (L (6, 1241))) (N (L (10, 730)) (L (19, 1751)))) (N (N (L (22, 470)) (L (8, 1498))) (N (L (35, 976)) (L (0, 0))))))) (N (N (N (N (N (L (7, 57)) (L (27, 1077))) (N (L (13, 570)) (L (7, 1594)))) (N (N (L (5, 314)) (L (13, 1338))) (N (L (22, 826)) (L (12, 1849))))) (N (N (N (L (4, 186)) (L (4, 1210))) (N (L (4, 698)) (L (5, 1722)))) (N (N (L (3, 442)) (L (3, 1466))) (N (L (9, 954)) (L (10, 1978)))))) (N (N (N (N (L (11, 121)) (L (8, 1146))) (N (L (11, 633)) (L (22, 1653)))) (N (N (L (31, 366)) (L (3, 1402))) (N (L (10, 890)) (L (13, 1914))))) (N (N (N (L (7, 250)) (L (26, 1270))) (N (L (5, 762)) (L (24, 1784)))) (N (N (L (5, 506)) (L (14, 1529))) (N (L (12, 1016)) (L (0, 0))))))))
private def witSub_9 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (3, 11)) (L (13, 1034))) (N (L (19, 520)) (L (5, 1547)))) (N (N (L (9, 267)) (L (9, 1291))) (N (L (3, 779)) (L (3, 1803))))) (N (N (N (L (9, 137)) (L (15, 1162))) (N (L (29, 648)) (L (66, 1661)))) (N (N (L (14, 394)) (L (3, 1419))) (N (L (4, 907)) (L (5, 1931)))))) (N (N (N (N (L (5, 75)) (L (28, 1096))) (N (L (5, 587)) (L (30, 1608)))) (N (N (L (15, 330)) (L (13, 1354))) (N (L (6, 843)) (L (13, 1867))))) (N (N (N (L (11, 202)) (L (31, 1222))) (N (L (8, 715)) (L (9, 1739)))) (N (N (L (10, 459)) (L (27, 1481))) (N (L (10, 971)) (L (5, 1995))))))) (N (N (N (N (N (L (3, 43)) (L (17, 1066))) (N (L (20, 554)) (L (38, 1571)))) (N (N (L (4, 299)) (L (38, 1315))) (N (L (22, 811)) (L (64, 1819))))) (N (N (N (L (5, 171)) (L (13, 1193))) (N (L (9, 682)) (L (13, 1707)))) (N (N (L (12, 426)) (L (15, 1450))) (N (L (13, 939)) (L (23, 1958)))))) (N (N (N (N (L (10, 105)) (L (16, 1130))) (N (L (8, 619)) (L (14, 1643)))) (N (N (L (23, 360)) (L (11, 1387))) (N (L (17, 874)) (L (30, 1897))))) (N (N (N (L (8, 235)) (L (44, 1249))) (N (L (22, 744)) (L (9, 1771)))) (N (N (L (13, 491)) (L (3, 1515))) (N (L (13, 1001)) (L (0, 0)))))))) (N (N (N (N (N (N (L (4, 27)) (L (17, 1050))) (N (L (24, 534)) (L (14, 1563)))) (N (N (L (17, 281)) (L (17, 1305))) (N (L (8, 794)) (L (10, 1819))))) (N (N (N (L (7, 155)) (L (47, 1168))) (N (L (17, 666)) (L (8, 1691)))) (N (N (L (2, 411)) (L (8, 1435))) (N (L (3, 923)) (L (15, 1947)))))) (N (N (N (N (L (8, 91)) (L (16, 1114))) (N (L (34, 596)) (L (11, 1627)))) (N (N (L (38, 334)) (L (6, 1371))) (N (L (8, 859)) (L (24, 1882))))) (N (N (N (L (5, 219)) (L (11, 1241))) (N (L (8, 731)) (L (24, 1752)))) (N (N (L (19, 475)) (L (10, 1499))) (N (L (30, 983)) (L (0, 0))))))) (N (N (N (N (N (L (4, 59)) (L (60, 1065))) (N (L (66, 552)) (L (14, 1594)))) (N (N (L (24, 305)) (L (6, 1339))) (N (L (12, 827)) (L (2, 1851))))) (N (N (N (L (6, 186)) (L (22, 1207))) (N (L (11, 698)) (L (7, 1723)))) (N (N (L (6, 443)) (L (13, 1464))) (N (L (10, 955)) (L (7, 1979)))))) (N (N (N (N (L (3, 123)) (L (58, 1127))) (N (L (7, 635)) (L (6, 1659)))) (N (N (L (29, 372)) (L (13, 1403))) (N (L (7, 891)) (L (8, 1915))))) (N (N (N (L (19, 251)) (L (10, 1275))) (N (L (15, 761)) (L (66, 1766)))) (N (N (L (10, 506)) (L (8, 1531))) (N (L (16, 1016)) (L (0, 0))))))))
private def witSub_10 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (5, 12)) (L (20, 1034))) (N (L (86, 478)) (L (14, 1548)))) (N (N (L (3, 268)) (L (10, 1292))) (N (L (18, 780)) (L (31, 1797))))) (N (N (N (L (10, 140)) (L (6, 1164))) (N (L (16, 652)) (L (11, 1675)))) (N (N (L (26, 391)) (L (8, 1420))) (N (L (6, 908)) (L (12, 1928)))))) (N (N (N (N (L (26, 67)) (L (28, 1097))) (N (L (11, 588)) (L (36, 1607)))) (N (N (L (6, 332)) (L (17, 1355))) (N (L (12, 844)) (L (30, 1863))))) (N (N (N (L (8, 204)) (L (5, 1228))) (N (L (11, 715)) (L (3, 1740)))) (N (N (L (30, 454)) (L (58, 1473))) (N (L (22, 968)) (L (26, 1989))))))) (N (N (N (N (N (L (3, 44)) (L (5, 1068))) (N (L (3, 556)) (L (6, 1580)))) (N (N (L (9, 299)) (L (16, 1323))) (N (L (3, 812)) (L (26, 1834))))) (N (N (N (L (15, 171)) (L (5, 1196))) (N (L (6, 684)) (L (30, 1704)))) (N (N (L (4, 428)) (L (3, 1452))) (N (L (22, 937)) (L (26, 1957)))))) (N (N (N (N (L (5, 108)) (L (36, 1122))) (N (L (7, 620)) (L (19, 1643)))) (N (N (L (5, 364)) (L (39, 1381))) (N (L (8, 875)) (L (4, 1900))))) (N (N (N (L (5, 236)) (L (3, 1260))) (N (L (31, 744)) (L (6, 1772)))) (N (N (L (5, 492)) (L (22, 1512))) (N (L (5, 1004)) (L (0, 0)))))))) (N (N (N (N (N (N (L (6, 27)) (L (33, 1045))) (N (L (5, 540)) (L (8, 1564)))) (N (N (L (22, 279)) (L (3, 1308))) (N (L (3, 796)) (L (6, 1820))))) (N (N (N (L (4, 156)) (L (5, 1180))) (N (L (5, 668)) (L (5, 1692)))) (N (N (L (9, 412)) (L (11, 1436))) (N (L (7, 923)) (L (22, 1947)))))) (N (N (N (N (L (2, 92)) (L (15, 1115))) (N (L (13, 603)) (L (7, 1628)))) (N (N (L (5, 348)) (L (10, 1372))) (N (L (4, 860)) (L (4, 1884))))) (N (N (N (L (16, 218)) (L (12, 1243))) (N (L (13, 732)) (L (36, 1747)))) (N (N (L (3, 476)) (L (5, 1500))) (N (L (29, 985)) (L (0, 0))))))) (N (N (N (N (N (L (26, 47)) (L (29, 1081))) (N (L (36, 562)) (L (5, 1596)))) (N (N (L (2, 316)) (L (18, 1338))) (N (L (3, 828)) (L (3, 1852))))) (N (N (N (L (10, 188)) (L (7, 1212))) (N (L (8, 700)) (L (3, 1724)))) (N (N (L (13, 442)) (L (14, 1467))) (N (L (3, 956)) (L (10, 1979)))))) (N (N (N (N (L (19, 121)) (L (18, 1147))) (N (L (6, 636)) (L (3, 1660)))) (N (N (L (7, 380)) (L (6, 1404))) (N (L (4, 892)) (L (11, 1916))))) (N (N (N (L (3, 252)) (L (68, 1255))) (N (L (17, 763)) (L (46, 1780)))) (N (N (L (5, 508)) (L (11, 1531))) (N (L (10, 1020)) (L (0, 0))))))))
private def witSub_11 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (3, 13)) (L (23, 1034))) (N (L (5, 525)) (L (19, 1548)))) (N (N (L (5, 269)) (L (5, 1293))) (N (L (5, 781)) (L (11, 1805))))) (N (N (N (L (4, 141)) (L (51, 1146))) (N (L (6, 653)) (L (9, 1677)))) (N (N (L (6, 397)) (L (12, 1420))) (N (L (4, 909)) (L (8, 1933)))))) (N (N (N (N (L (4, 77)) (L (33, 1096))) (N (L (27, 585)) (L (9, 1612)))) (N (N (L (2, 333)) (L (13, 1356))) (N (L (20, 845)) (L (17, 1868))))) (N (N (N (L (12, 204)) (L (19, 1228))) (N (L (6, 717)) (L (28, 1738)))) (N (N (L (13, 461)) (L (22, 1484))) (N (L (19, 971)) (L (4, 1997))))))) (N (N (N (N (N (L (4, 45)) (L (16, 1067))) (N (L (10, 557)) (L (4, 1581)))) (N (N (L (13, 300)) (L (45, 1315))) (N (L (31, 806)) (L (3, 1837))))) (N (N (N (L (22, 168)) (L (5, 1197))) (N (L (13, 682)) (L (14, 1708)))) (N (N (L (3, 429)) (L (6, 1453))) (N (L (15, 941)) (L (21, 1962)))))) (N (N (N (N (L (7, 109)) (L (22, 1131))) (N (L (11, 621)) (L (2, 1645)))) (N (N (L (13, 363)) (L (12, 1389))) (N (L (2, 877)) (L (21, 1898))))) (N (N (N (L (11, 235)) (L (3, 1261))) (N (L (4, 749)) (L (10, 1773)))) (N (N (L (7, 493)) (L (19, 1517))) (N (L (7, 1005)) (L (0, 0)))))))) (N (N (N (N (N (N (L (4, 29)) (L (22, 1052))) (N (L (15, 541)) (L (11, 1564)))) (N (N (L (2, 285)) (L (13, 1309))) (N (L (12, 797)) (L (15, 1819))))) (N (N (N (L (3, 157)) (L (14, 1181))) (N (L (17, 669)) (L (3, 1693)))) (N (N (L (7, 413)) (L (5, 1437))) (N (L (8, 924)) (L (76, 1921)))))) (N (N (N (N (L (7, 93)) (L (49, 1103))) (N (L (10, 605)) (L (23, 1629)))) (N (N (L (6, 349)) (L (17, 1372))) (N (L (6, 861)) (L (46, 1877))))) (N (N (N (L (15, 219)) (L (9, 1244))) (N (L (21, 732)) (L (13, 1757)))) (N (N (L (4, 477)) (L (10, 1501))) (N (L (36, 982)) (L (0, 0))))))) (N (N (N (N (N (L (5, 61)) (L (10, 1085))) (N (L (34, 567)) (L (18, 1594)))) (N (N (L (3, 317)) (L (8, 1340))) (N (L (7, 828)) (L (27, 1851))))) (N (N (N (L (5, 189)) (L (5, 1213))) (N (L (17, 699)) (L (6, 1725)))) (N (N (L (12, 444)) (L (16, 1469))) (N (L (5, 957)) (L (29, 1975)))))) (N (N (N (N (L (13, 123)) (L (10, 1149))) (N (L (8, 637)) (L (38, 1651)))) (N (N (L (5, 381)) (L (18, 1402))) (N (L (12, 892)) (L (9, 1917))))) (N (N (N (L (4, 253)) (L (17, 1277))) (N (L (5, 765)) (L (3, 1789)))) (N (N (L (5, 509)) (L (7, 1533))) (N (L (26, 1012)) (L (0, 0))))))))
private def witSub_12 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (2, 14)) (L (7, 1038))) (N (L (13, 524)) (L (23, 1546)))) (N (N (L (13, 267)) (L (42, 1283))) (N (L (21, 780)) (L (4, 1806))))) (N (N (N (L (3, 142)) (L (6, 1166))) (N (L (39, 646)) (L (18, 1677)))) (N (N (L (4, 398)) (L (8, 1422))) (N (L (13, 910)) (L (17, 1933)))))) (N (N (N (N (L (7, 78)) (L (37, 1093))) (N (L (3, 590)) (L (5, 1614)))) (N (N (L (6, 334)) (L (6, 1358))) (N (L (21, 845)) (L (33, 1868))))) (N (N (N (L (5, 206)) (L (20, 1230))) (N (L (9, 718)) (L (29, 1738)))) (N (N (L (3, 462)) (L (41, 1480))) (N (L (10, 974)) (L (11, 1997))))))) (N (N (N (N (N (L (10, 46)) (L (29, 1062))) (N (L (5, 558)) (L (6, 1582)))) (N (N (L (5, 302)) (L (7, 1326))) (N (L (38, 804)) (L (36, 1831))))) (N (N (N (L (8, 174)) (L (6, 1198))) (N (L (3, 686)) (L (5, 1710)))) (N (N (L (7, 430)) (L (17, 1451))) (N (L (26, 939)) (L (17, 1964)))))) (N (N (N (N (L (3, 110)) (L (17, 1134))) (N (L (7, 622)) (L (17, 1646)))) (N (N (L (5, 366)) (L (15, 1389))) (N (L (7, 877)) (L (27, 1900))))) (N (N (N (L (14, 235)) (L (10, 1261))) (N (L (27, 747)) (L (22, 1771)))) (N (N (L (22, 488)) (L (7, 1518))) (N (L (27, 999)) (L (0, 0)))))))) (N (N (N (N (N (N (L (12, 30)) (L (24, 1053))) (N (L (27, 538)) (L (6, 1566)))) (N (N (L (8, 286)) (L (5, 1310))) (N (L (21, 796)) (L (33, 1814))))) (N (N (N (L (11, 154)) (L (6, 1182))) (N (L (6, 670)) (L (5, 1694)))) (N (N (L (10, 414)) (L (14, 1436))) (N (L (7, 926)) (L (38, 1942)))))) (N (N (N (N (L (3, 94)) (L (13, 1117))) (N (L (15, 605)) (L (4, 1630)))) (N (N (L (15, 347)) (L (28, 1369))) (N (L (13, 860)) (L (30, 1883))))) (N (N (N (L (3, 222)) (L (10, 1246))) (N (L (12, 734)) (L (62, 1740)))) (N (N (L (16, 477)) (L (15, 1501))) (N (L (8, 990)) (L (0, 0))))))) (N (N (N (N (N (L (12, 59)) (L (5, 1086))) (N (L (3, 574)) (L (15, 1596)))) (N (N (L (7, 318)) (L (19, 1340))) (N (L (10, 830)) (L (29, 1852))))) (N (N (N (L (3, 190)) (L (3, 1214))) (N (L (13, 701)) (L (26, 1720)))) (N (N (L (13, 445)) (L (3, 1470))) (N (L (19, 957)) (L (24, 1981)))))) (N (N (N (N (L (6, 126)) (L (3, 1150))) (N (L (11, 637)) (L (17, 1662)))) (N (N (L (11, 380)) (L (15, 1405))) (N (L (18, 892)) (L (14, 1918))))) (N (N (N (L (3, 254)) (L (42, 1272))) (N (L (10, 766)) (L (22, 1789)))) (N (N (L (9, 510)) (L (13, 1532))) (N (L (2, 1022)) (L (0, 0))))))))
private def witSub_13 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (5, 15)) (L (5, 1039))) (N (L (9, 526)) (L (9, 1551)))) (N (N (L (17, 271)) (L (28, 1294))) (N (L (7, 783)) (L (3, 1807))))) (N (N (N (L (17, 141)) (L (13, 1165))) (N (L (13, 654)) (L (15, 1679)))) (N (N (L (8, 398)) (L (7, 1423))) (N (L (27, 904)) (L (30, 1926)))))) (N (N (N (N (L (3, 79)) (L (4, 1103))) (N (L (15, 591)) (L (10, 1614)))) (N (N (L (8, 335)) (L (4, 1359))) (N (L (12, 846)) (L (12, 1871))))) (N (N (N (L (5, 207)) (L (2, 1231))) (N (L (2, 719)) (L (7, 1742)))) (N (N (L (13, 462)) (L (11, 1487))) (N (L (13, 975)) (L (4, 1999))))))) (N (N (N (N (N (L (12, 45)) (L (14, 1070))) (N (L (16, 557)) (L (7, 1583)))) (N (N (L (8, 303)) (L (6, 1327))) (N (L (36, 810)) (L (17, 1838))))) (N (N (N (L (7, 175)) (L (11, 1199))) (N (L (20, 682)) (L (4, 1711)))) (N (N (L (10, 431)) (L (18, 1452))) (N (L (14, 942)) (L (32, 1962)))))) (N (N (N (N (L (3, 111)) (L (27, 1132))) (N (L (12, 623)) (L (8, 1647)))) (N (N (L (3, 367)) (L (11, 1390))) (N (L (11, 879)) (L (36, 1898))))) (N (N (N (L (15, 236)) (L (7, 1263))) (N (L (6, 751)) (L (3, 1775)))) (N (N (L (8, 494)) (L (10, 1519))) (N (L (12, 1007)) (L (0, 0)))))))) (N (N (N (N (N (N (L (3, 31)) (L (6, 1055))) (N (L (7, 543)) (L (6, 1567)))) (N (N (L (33, 277)) (L (5, 1311))) (N (L (61, 779)) (L (9, 1823))))) (N (N (N (L (6, 159)) (L (10, 1183))) (N (L (3, 671)) (L (10, 1693)))) (N (N (L (14, 413)) (L (13, 1438))) (N (L (11, 926)) (L (33, 1947)))))) (N (N (N (N (L (4, 95)) (L (31, 1111))) (N (L (12, 607)) (L (10, 1630)))) (N (N (L (17, 348)) (L (3, 1375))) (N (L (4, 863)) (L (103, 1863))))) (N (N (N (L (7, 222)) (L (15, 1246))) (N (L (6, 735)) (L (6, 1759)))) (N (N (L (6, 479)) (L (19, 1501))) (N (L (5, 991)) (L (0, 0))))))) (N (N (N (N (N (L (2, 63)) (L (5, 1087))) (N (L (10, 575)) (L (16, 1599)))) (N (N (L (3, 319)) (L (5, 1343))) (N (L (62, 820)) (L (35, 1853))))) (N (N (N (L (5, 191)) (L (4, 1215))) (N (L (4, 703)) (L (39, 1717)))) (N (N (L (3, 447)) (L (11, 1470))) (N (L (30, 954)) (L (28, 1979)))))) (N (N (N (N (L (3, 127)) (L (5, 1151))) (N (L (3, 639)) (L (30, 1656)))) (N (N (L (4, 383)) (L (29, 1402))) (N (L (6, 895)) (L (24, 1917))))) (N (N (N (L (22, 250)) (L (46, 1272))) (N (L (7, 767)) (L (23, 1790)))) (N (N (L (13, 510)) (L (9, 1534))) (N (L (12, 1023)) (L (0, 0))))))))
private def witSub_14 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (3, 16)) (L (14, 1039))) (N (L (6, 528)) (L (18, 1551)))) (N (N (L (18, 272)) (L (52, 1282))) (N (L (4, 784)) (L (7, 1808))))) (N (N (N (L (6, 144)) (L (3, 1168))) (N (L (51, 644)) (L (36, 1674)))) (N (N (L (18, 396)) (L (15, 1422))) (N (L (5, 912)) (L (6, 1936)))))) (N (N (N (N (L (13, 79)) (L (8, 1103))) (N (L (28, 589)) (L (5, 1616)))) (N (N (L (16, 335)) (L (19, 1359))) (N (L (12, 848)) (L (5, 1872))))) (N (N (N (L (24, 200)) (L (6, 1232))) (N (L (8, 720)) (L (14, 1742)))) (N (N (L (9, 464)) (L (5, 1488))) (N (L (6, 976)) (L (0, 0))))))) (N (N (N (N (N (L (5, 48)) (L (17, 1070))) (N (L (13, 560)) (L (10, 1583)))) (N (N (L (14, 302)) (L (10, 1328))) (N (L (3, 816)) (L (4, 1840))))) (N (N (N (L (11, 175)) (L (14, 1199))) (N (L (6, 688)) (L (6, 1712)))) (N (N (L (16, 429)) (L (42, 1445))) (N (L (40, 938)) (L (15, 1968)))))) (N (N (N (N (L (4, 112)) (L (31, 1132))) (N (L (18, 624)) (L (7, 1648)))) (N (N (L (3, 368)) (L (6, 1392))) (N (L (4, 880)) (L (4, 1904))))) (N (N (N (L (3, 240)) (L (17, 1262))) (N (L (6, 752)) (L (6, 1776)))) (N (N (L (10, 496)) (L (6, 1520))) (N (L (7, 1008)) (L (0, 0)))))))) (N (N (N (N (N (N (L (2, 32)) (L (11, 1055))) (N (L (26, 539)) (L (5, 1568)))) (N (N (L (6, 288)) (L (19, 1311))) (N (L (9, 800)) (L (11, 1824))))) (N (N (N (L (34, 144)) (L (27, 1181))) (N (L (5, 672)) (L (12, 1695)))) (N (N (L (15, 416)) (L (27, 1434))) (N (L (17, 927)) (L (43, 1941)))))) (N (N (N (N (L (6, 95)) (L (5, 1120))) (N (L (17, 607)) (L (7, 1632)))) (N (N (L (5, 352)) (L (39, 1367))) (N (L (3, 864)) (L (5, 1888))))) (N (N (N (L (6, 224)) (L (13, 1248))) (N (L (16, 735)) (L (11, 1760)))) (N (N (L (5, 480)) (L (10, 1504))) (N (L (5, 992)) (L (0, 0))))))) (N (N (N (N (N (L (5, 63)) (L (6, 1088))) (N (L (6, 576)) (L (35, 1595)))) (N (N (L (14, 318)) (L (22, 1341))) (N (L (6, 832)) (L (52, 1847))))) (N (N (N (L (15, 192)) (L (22, 1210))) (N (L (8, 703)) (L (4, 1728)))) (N (N (L (8, 448)) (L (8, 1472))) (N (L (6, 960)) (L (24, 1982)))))) (N (N (N (N (L (20, 123)) (L (15, 1152))) (N (L (9, 640)) (L (11, 1664)))) (N (N (L (7, 384)) (L (13, 1408))) (N (L (10, 895)) (L (7, 1920))))) (N (N (N (L (8, 256)) (L (22, 1278))) (N (L (10, 768)) (L (13, 1791)))) (N (N (L (5, 512)) (L (10, 1536))) (N (L (17, 1022)) (L (0, 0))))))))
private def witSub_15 : BTree (ℕ × ℕ) := N (N (N (N (N (N (N (L (5, 17)) (L (2, 1041))) (N (L (10, 528)) (L (10, 1553)))) (N (N (L (29, 271)) (L (38, 1292))) (N (L (13, 785)) (L (6, 1809))))) (N (N (N (L (10, 144)) (L (4, 1169))) (N (L (6, 657)) (L (5, 1681)))) (N (N (L (17, 398)) (L (5, 1425))) (N (L (14, 911)) (L (13, 1935)))))) (N (N (N (N (L (5, 81)) (L (11, 1105))) (N (L (20, 591)) (L (32, 1609)))) (N (N (L (19, 335)) (L (22, 1360))) (N (L (51, 833)) (L (18, 1873))))) (N (N (N (L (8, 208)) (L (30, 1229))) (N (L (4, 721)) (L (18, 1742)))) (N (N (L (14, 464)) (L (6, 1489))) (N (L (20, 975)) (L (0, 0))))))) (N (N (N (N (N (L (2, 49)) (L (12, 1073))) (N (L (10, 561)) (L (11, 1584)))) (N (N (L (4, 305)) (L (15, 1328))) (N (L (9, 817)) (L (13, 1841))))) (N (N (N (L (18, 175)) (L (2, 1201))) (N (L (29, 679)) (L (13, 1711)))) (N (N (L (13, 432)) (L (35, 1453))) (N (L (26, 943)) (L (3, 1969)))))) (N (N (N (N (L (3, 113)) (L (6, 1137))) (N (L (21, 624)) (L (21, 1649)))) (N (N (L (7, 367)) (L (26, 1388))) (N (L (12, 881)) (L (9, 1904))))) (N (N (N (L (11, 240)) (L (36, 1255))) (N (L (16, 749)) (L (2, 1777)))) (N (N (L (13, 495)) (L (22, 1518))) (N (L (22, 1004)) (L (0, 0)))))))) (N (N (N (N (N (N (L (5, 33)) (L (5, 1057))) (N (L (7, 545)) (L (2, 1569)))) (N (N (L (37, 276)) (L (4, 1313))) (N (L (3, 801)) (L (24, 1823))))) (N (N (N (L (3, 161)) (L (12, 1185))) (N (L (47, 658)) (L (4, 1697)))) (N (N (L (18, 415)) (L (17, 1440))) (N (L (22, 925)) (L (12, 1953)))))) (N (N (N (N (L (19, 91)) (L (17, 1119))) (N (L (10, 609)) (L (5, 1633)))) (N (N (L (31, 341)) (L (4, 1377))) (N (L (10, 865)) (L (31, 1884))))) (N (N (N (L (3, 225)) (L (24, 1246))) (N (L (7, 737)) (L (18, 1760)))) (N (N (L (5, 481)) (L (5, 1505))) (N (L (17, 992)) (L (0, 0))))))) (N (N (N (N (N (L (4, 65)) (L (5, 1089))) (N (L (6, 577)) (L (33, 1596)))) (N (N (L (16, 318)) (L (21, 1343))) (N (L (3, 833)) (L (8, 1857))))) (N (N (N (L (6, 193)) (L (2, 1217))) (N (L (5, 705)) (L (8, 1729)))) (N (N (L (13, 447)) (L (11, 1473))) (N (L (13, 961)) (L (7, 1985)))))) (N (N (N (N (L (23, 124)) (L (3, 1153))) (N (L (12, 641)) (L (30, 1661)))) (N (N (L (6, 385)) (L (9, 1409))) (N (L (25, 892)) (L (11, 1920))))) (N (N (N (L (15, 252)) (L (5, 1281))) (N (L (5, 769)) (L (14, 1793)))) (N (N (L (10, 513)) (L (19, 1537))) (N (L (24, 1020)) (L (0, 0))))))))
private def witTree : BTree (ℕ × ℕ) := N (N (N (N (witSub_0) (witSub_8)) (N (witSub_4) (witSub_12))) (N (N (witSub_2) (witSub_10)) (N (witSub_6) (witSub_14)))) (N (N (N (witSub_1) (witSub_9)) (N (witSub_5) (witSub_13))) (N (N (witSub_3) (witSub_11)) (N (witSub_7) (witSub_15))))

private def witAt (k : ℕ) : ℕ × ℕ := witTree.get k

private def chkMono (k : ℕ) : Bool := if k < 1999 then decide (twinAt k < twinAt (k + 1)) else true
private def chkTwin (k : ℕ) : Bool := if k < 2000 then decide (twinAt k ≤ 182027) && isTwinFastB (twinAt k) else true
private def chkWit (k : ℕ) : Bool :=
  if k < 1998 then
    let n := k + 3
    let p := witAt k
    decide (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < n ∧ twinAt (p.1 - 1) + twinAt (p.2 - 1) + 1 = twinAt (n - 1))
  else true

private lemma mono_0 : checkPow2 chkMono 10 0 = true := by rfl
private lemma mono_1 : checkPow2 chkMono 10 1024 = true := by rfl
private lemma twin_0 : checkPow2 chkTwin 10 0 = true := by rfl
private lemma twin_1 : checkPow2 chkTwin 10 1024 = true := by rfl
private lemma wit_0 : checkPow2 chkWit 10 0 = true := by rfl
private lemma wit_1 : checkPow2 chkWit 10 1024 = true := by rfl

private lemma twinAt_step (k : ℕ) (hk : k < 1999) : twinAt k < twinAt (k + 1) := by
  have h : chkMono k = true := by
    by_cases h1 : k < 1024
    · exact checkPow2_spec chkMono 10 0 mono_0 k (by omega) (by omega)
    · exact checkPow2_spec chkMono 10 1024 mono_1 k (by omega) (by omega)
  simp only [chkMono, if_pos hk, decide_eq_true_eq] at h
  exact h

private lemma twinAt_strictMono : StrictMono (fun k : Fin 2000 => twinAt k.val) := by
  intro a b hab
  change twinAt a.val < twinAt b.val
  have hb := b.isLt
  have hlt : ∀ d : ℕ, ∀ x : ℕ, x + d + 1 < 2000 → twinAt x < twinAt (x + d + 1) := by
    intro d
    induction d with
    | zero => intro x hx; exact twinAt_step x (by omega)
    | succ d ih => intro x hx; exact lt_trans (ih x (by omega)) (twinAt_step (x + d + 1) (by omega))
  have heq : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
  rw [← heq]
  exact hlt (b.val - a.val - 1) a.val (by omega)

private lemma twinAt_props (k : ℕ) (hk : k < 2000) : twinAt k ≤ 182027 ∧ (twinAt k).Prime ∧ (twinAt k + 2).Prime := by
  have h : chkTwin k = true := by
    by_cases h1 : k < 1024
    · exact checkPow2_spec chkTwin 10 0 twin_0 k (by omega) (by omega)
    · exact checkPow2_spec chkTwin 10 1024 twin_1 k (by omega) (by omega)
  simp only [chkTwin, if_pos hk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, isTwin_of_isTwinFastB h.1 h.2⟩

private lemma witAt_spec (n : ℕ) (hn3 : 3 ≤ n) (hn2000 : n ≤ 2000) :
    let p := witAt (n - 3)
    1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < n ∧ twinAt (p.1 - 1) + twinAt (p.2 - 1) + 1 = twinAt (n - 1) := by
  have h : chkWit (n - 3) = true := by
    by_cases h1 : n - 3 < 1024
    · exact checkPow2_spec chkWit 10 0 wit_0 (n - 3) (by omega) (by omega)
    · exact checkPow2_spec chkWit 10 1024 wit_1 (n - 3) (by omega) (by omega)
  simp only [chkWit, if_pos (show n - 3 < 1998 by omega), decide_eq_true_eq, show n - 3 + 3 = n by omega] at h
  exact h

open Classical in
private lemma twin_image_eq :
    Finset.univ.image (fun k : Fin 2000 => twinAt k.val) =
      (Finset.range 182028).filter (fun m => m.Prime ∧ (m + 2).Prime) := by
  apply Finset.eq_of_subset_of_card_le
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, -, rfl⟩
    have ⟨hle, hp, hp2⟩ := twinAt_props k.val k.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2⟩
  · rw [Finset.card_image_of_injective _ twinAt_strictMono.injective, Finset.card_univ, Fintype.card_fin, card_twins_le]

private lemma nth_twin_eq (k : ℕ) (hk : k < 2000) :
    Nat.nth (fun p : ℕ => p.Prime ∧ (p + 2).Prime) k = twinAt k := by
  classical
  let P : ℕ → Prop := fun p => p.Prime ∧ (p + 2).Prime
  have hP : P (twinAt k) := (twinAt_props k hk).2
  have hcount : Nat.count P (twinAt k) = k := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range (twinAt k)).filter (fun m => P m) =
        (Finset.univ.filter (fun j : Fin 2000 => j.val < k)).image (fun j : Fin 2000 => twinAt j.val) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hmlt, hmP⟩
        have hmle : m ≤ 182027 := by have := (twinAt_props k hk).1; omega
        have hmem : m ∈ (Finset.range 182028).filter (fun x => x.Prime ∧ (x + 2).Prime) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmP⟩
        rw [← twin_image_eq] at hmem
        rcases Finset.mem_image.mp hmem with ⟨j, -, rfl⟩
        refine ⟨j, ?_, rfl⟩
        exact twinAt_strictMono.lt_iff_lt.mp (show twinAt j.val < twinAt (⟨k, hk⟩ : Fin 2000).val from hmlt)
      · rintro ⟨j, hjk, rfl⟩
        have hlt : twinAt j.val < twinAt k := twinAt_strictMono (show j < ⟨k, hk⟩ from hjk)
        exact ⟨hlt, (twinAt_props j.val j.isLt).2⟩
    rw [hfilt, Finset.card_image_of_injective _ twinAt_strictMono.injective]
    have hsub : (Finset.univ.filter (fun j : Fin 2000 => j.val < k)).card = (Finset.range k).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro m hm; refine ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩
    rw [hsub, Finset.card_range]
  simpa [hcount] using Nat.nth_count hP

private lemma twinPrimeSum_eq (n : ℕ) (hn1 : 1 ≤ n) (hn2000 : n ≤ 2000) :
    twinPrimeSum n = 2 * twinAt (n - 1) + 2 := by
  unfold twinPrimeSum
  dsimp only
  rw [nth_twin_eq (n - 1) (by omega)]
  omega

lemma main_H1 : OMA.R_oeis_a134143_R1.H1 := by
  intro n hn3 hn2000
  unfold countRepresentations
  obtain ⟨hi1, hij, hjn, hsum⟩ := witAt_spec n hn3 hn2000
  set i := (witAt (n - 3)).1
  set j := (witAt (n - 3)).2
  refine Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hij, ?_⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, hjn⟩⟩
  · rw [twinPrimeSum_eq i hi1 (by omega), twinPrimeSum_eq j (by omega) (by omega),
      twinPrimeSum_eq n (by omega) hn2000]
    omega

end OMA_A134143_H1

theorem OMA.solution : OMA.R_oeis_a134143_R1.H1 := OMA_A134143_H1.main_H1
