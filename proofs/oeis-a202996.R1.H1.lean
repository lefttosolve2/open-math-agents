import OMAReductions.R_oeis_a202996_R1

-- Step oeis-a202996.R1.H1: hypothesis H1 of reduction oeis-a202996.R1
-- Credit: @58trgrgy2s-oss
-- H1: for 6 < n ≤ 100 a prime q with prime(n)² − q² − 1 and prime(n)² − q² + 1 both prime (q ≤ 173).
-- The first 100 primes are pinned by a kernel-checked certificate for every m < 542; trial division for the rest.

namespace OMA.P_oeis_a202996_R1_H1

/-- Trial division: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- `w` is a proper divisor of `n` -/
def divB (n w : ℕ) : Bool := decide (1 < w) && decide (w < n) && n % w == 0

theorem not_prime_of_divB {n w : ℕ} (h : divB n w = true) : ¬ n.Prime := by
  simp only [divB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  intro hp
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h.2) with h' | h' <;> omega


/-- If `L` is strictly increasing, below `B`, and lists exactly the `m < B` with `P m`, then the
`i`-th element of `P` is `L[i]`. -/
theorem nth_of_list (P : ℕ → Prop) (L : List ℕ) (B : ℕ) (hs : L.Pairwise (· < ·))
    (hB : ∀ x ∈ L, x < B) (hiff : ∀ m < B, P m ↔ m ∈ L) (i : ℕ) (hi : i < L.length) :
    Nat.nth P i = L[i] := by
  classical
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hx : P (L[i]) := (hiff _ (hB _ hmem)).2 hmem
  have hcount : Nat.count P (L[i]) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (L[i])).filter P = (L.take i).toFinset := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hm, hp⟩
        have hmL := (hiff m (lt_trans hm (hB _ hmem))).1 hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmL
        rw [List.mem_take_iff_getElem]
        refine ⟨j, by
          refine lt_min ?_ hj
          by_contra hc
          push Not at hc
          rcases Nat.eq_or_lt_of_le hc with h | h
          · subst h; omega
          · exact absurd hm (not_lt.2 (le_of_lt (List.pairwise_iff_getElem.1 hs _ _ hi hj h))), by
          simp⟩
      · intro hm
        rw [List.mem_take_iff_getElem] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
        have hji : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        refine ⟨List.pairwise_iff_getElem.1 hs _ _ hjl hi hji, ?_⟩
        exact (hiff _ (hB _ (List.getElem_mem hjl))).2 (List.getElem_mem hjl)
    have hnd : L.Nodup := hs.imp ne_of_lt
    rw [hset, List.card_toFinset, List.Nodup.dedup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have h := Nat.nth_count hx
  rw [hcount] at h
  exact h


set_option maxRecDepth 200000 in
def L : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

set_option maxRecDepth 200000 in
def certs : List ℕ := [
  0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3,
  2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0,
  2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7,
  2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3,
  2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0,
  2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
  2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3,
  2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11,
  2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
  2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3,
  2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 19, 2, 0,
  2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0,
  2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3,
  2, 0, 2, 0, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0]

def certOK (m d : ℕ) : Bool := if L.contains m then ptest m else decide (m < 2) || divB m d

def allCert : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: l, m => certOK m d && allCert l (m + 1)

theorem allCert_spec : ∀ (l : List ℕ) (m i : ℕ) (hi : i < l.length),
    allCert l m = true → certOK (m + i) (l[i]) = true := by
  intro l
  induction l with
  | nil => intro m i hi; simp at hi
  | cons c l ih =>
    intro m i hi h
    simp only [allCert, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (m + 1) i (by simpa using hi) h.2
      simpa [show m + (i + 1) = m + 1 + i by omega] using this

theorem certs_length : certs.length = 542 := by decide +kernel
theorem certs_ok : allCert certs 0 = true := by decide +kernel
theorem L_sorted : L.Pairwise (· < ·) := by decide +kernel
theorem L_lt : ∀ x ∈ L, x < 542 := by decide +kernel
theorem L_length : L.length = 100 := by decide +kernel

theorem prime_iff : ∀ m < 542, m.Prime ↔ m ∈ L := by
  intro m hm
  have h := allCert_spec certs 0 m (by rw [certs_length]; exact hm) certs_ok
  rw [zero_add] at h
  unfold certOK at h
  by_cases hL : L.contains m = true
  · rw [if_pos hL] at h
    exact ⟨fun _ => List.contains_iff_mem.1 hL, fun _ => ptest_sound _ h⟩
  · rw [if_neg hL] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨fun hp => ?_, fun hmem => absurd (List.contains_iff_mem.2 hmem) hL⟩
    rcases h with h | h
    · exact absurd hp.two_le (by omega)
    · exact absurd hp (not_prime_of_divB h)

theorem nth_eq (i : ℕ) (hi : i < 100) : Nat.nth Nat.Prime i = L[i]'(by rw [L_length]; exact hi) :=
  nth_of_list _ L 542 L_sorted L_lt prime_iff i (by rw [L_length]; exact hi)


set_option maxRecDepth 200000 in
def qs : List ℕ := [
  7, 7, 17, 23, 19, 7, 19, 19, 11, 11, 11, 7, 19, 37, 7, 19, 23, 19, 13, 31, 29, 17, 7, 23, 29,
  23, 59, 113, 19, 23, 31, 151, 19, 7, 23, 37, 73, 7, 19, 19, 41, 19, 7, 31, 53, 41, 17, 43, 11, 17,
  59, 73, 19, 173, 23, 47, 19, 53, 11, 31, 19, 23, 19, 13, 19, 7, 17, 59, 23, 13, 19, 7, 7, 151, 13,
  23, 89, 19, 23, 149, 43, 37, 37, 19, 23, 23, 17, 37, 19, 83, 37, 37, 23, 47]

def rowOK (n q : ℕ) : Bool :=
  decide (1 ≤ n) && decide (n ≤ 100) && ptest q &&
    ptest (L.getD (n - 1) 0 ^ 2 - q ^ 2 - 1) && ptest (L.getD (n - 1) 0 ^ 2 - q ^ 2 + 1)

def allOK : List ℕ → ℕ → Bool
  | [], _ => true
  | r :: l, n => rowOK n r && allOK l (n + 1)

theorem allOK_spec : ∀ (l : List ℕ) (n i : ℕ) (hi : i < l.length), allOK l n = true →
    rowOK (n + i) (l[i]) = true := by
  intro l
  induction l with
  | nil => intro n i hi; simp at hi
  | cons k l ih =>
    intro n i hi h
    simp only [allOK, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 1) i (by simpa using hi) h.2
      simpa [show n + (i + 1) = n + 1 + i by omega] using this

theorem qs_length : qs.length = 94 := by decide +kernel
theorem qs_ok : allOK qs 7 = true := by decide +kernel

theorem main_H1 : ∀ n : ℕ, 6 < n → n ≤ 100 → ∃ q : ℕ, q.Prime ∧
    ((Nat.nth Nat.Prime (n - 1)) ^ 2 - q ^ 2 - 1).Prime ∧ ((Nat.nth Nat.Prime (n - 1)) ^ 2 - q ^ 2 + 1).Prime := by
  intro n h1 h2
  have hr := allOK_spec qs 7 (n - 7) (by rw [qs_length]; omega) qs_ok
  rw [show 7 + (n - 7) = n by omega] at hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨_, _⟩, hq⟩, ha⟩, hb⟩ := hr
  have hp : Nat.nth Nat.Prime (n - 1) = L.getD (n - 1) 0 := by
    rw [nth_eq (n - 1) (by omega), List.getD_eq_getElem L 0 (by rw [L_length]; omega)]
  refine ⟨_, ptest_sound _ hq, ?_, ?_⟩
  · rw [hp]; exact ptest_sound _ ha
  · rw [hp]; exact ptest_sound _ hb

end OMA.P_oeis_a202996_R1_H1

theorem OMA.solution : OMA.R_oeis_a202996_R1.H1 := by
  intro n h1 h2
  exact OMA.P_oeis_a202996_R1_H1.main_H1 n h1 h2
