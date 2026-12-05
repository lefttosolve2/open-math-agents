import OMAReductions.R_oeis_a308411_R1

-- Step oeis-a308411.R1.H1: hypothesis H1 of reduction oeis-a308411.R1
-- Credit: @58trgrgy2s-oss
-- The first 57 primes are pinned (kernel trial-division certificates for all m < 270), so s k is
-- computable for k <= 57; then a table of witnesses (i, j, k) for every 1 < n <= 225.

namespace OMA.P_oeis_a308411_R1_H1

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

/-- First `d ≥ 2` dividing `n` within the fuel (only used as a witness, checked by `divB`). -/
def sf (n : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | f + 1, d => if n % d == 0 then d else sf n f (d + 1)

/-- The first 57 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]

def chk (m : ℕ) : Bool :=
  if L.contains m then ptest m else (decide (m < 2) || divB m (sf m m 2))

def allB : ℕ → Bool
  | 0 => true
  | k + 1 => chk k && allB k

theorem allB_spec : ∀ k, allB k = true → ∀ m < k, chk m = true := by
  intro k
  induction k with
  | zero => intro _ m hm; omega
  | succ k ih =>
    intro h m hm
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact ih h.2 m hm
    · exact h.1

theorem chk_iff (m : ℕ) (h : chk m = true) : m.Prime ↔ m ∈ L := by
  unfold chk at h
  by_cases hm : L.contains m = true
  · rw [if_pos hm] at h
    exact ⟨fun _ => List.contains_iff_mem.mp hm, fun _ => ptest_sound m h⟩
  · rw [if_neg hm] at h
    have hnm : m ∉ L := fun h' => hm (List.contains_iff_mem.mpr h')
    simp only [hnm, iff_false]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact fun hp => by have := hp.two_le; omega
    · exact not_prime_of_divB h

theorem allB_ok : allB 270 = true := by decide +kernel

theorem L_sorted : L.Pairwise (· < ·) := by decide +kernel

theorem L_lt : ∀ x ∈ L, x < 270 := by decide +kernel

theorem L_len : L.length = 57 := by decide +kernel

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

theorem nthP (i : ℕ) (hi : i < 57) : Nat.nth Nat.Prime i = L.getD i 0 := by
  have hi' : i < L.length := by rw [L_len]; exact hi
  rw [nth_of_list Nat.Prime L 270 L_sorted L_lt
    (fun m hm => chk_iff m (allB_spec 270 allB_ok m hm)) i hi']
  rw [List.getD_eq_getElem _ _ hi']

def ss (k : ℕ) : ℤ := ∑ m ∈ Finset.Icc 1 k, (-1) ^ (k - m) * ((L.getD (m - 1) 0 : ℕ) : ℤ)

theorem s_eq (k : ℕ) (hk : k ≤ 57) : OMA.S_oeis_a308411.s k = ss k := by
  unfold OMA.S_oeis_a308411.s ss OMA.S_oeis_a308411.pr
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mem_Icc] at hm
  rw [nthP (m - 1) (by omega)]

/-- Witness `(i, j, k)` for each `n` (index `n`). -/
def W : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (0, 0, 0), (0, 0, 2), (0, 0, 1), (1, 0, 1), (0, 1, 1), (2, 0, 1), (1, 1, 2), (1, 1, 1), (3, 0, 2), (3, 0, 1), (0, 2, 1), (3, 0, 3), (2, 1, 2), (2, 1, 1), (2, 1, 4), (2, 1, 3), (4, 0, 2), (4, 0, 1), (1, 2, 2), (1, 2, 1), (1, 2, 4), (1, 2, 3), (1, 2, 6), (4, 0, 5), (3, 1, 2), (3, 1, 1), (3, 1, 4), (0, 3, 2), (0, 3, 1), (0, 3, 4), (0, 3, 3), (3, 1, 5), (5, 0, 2), (5, 0, 1), (5, 0, 4), (5, 0, 3), (2, 2, 2), (2, 2, 1), (2, 2, 4), (2, 2, 3), (2, 2, 6), (3, 1, 11), (2, 2, 8), (2, 2, 5), (5, 0, 10), (0, 3, 12), (1, 2, 18), (2, 2, 7), (4, 1, 2), (4, 1, 1), (4, 1, 4), (4, 1, 3), (4, 1, 6), (2, 2, 11), (1, 3, 2), (1, 3, 1), (1, 3, 4), (1, 3, 3), (1, 3, 6), (4, 1, 7), (1, 3, 8), (1, 3, 5), (2, 2, 16), (4, 1, 9), (6, 0, 2), (6, 0, 1), (6, 0, 4), (6, 0, 3), (6, 0, 6), (1, 3, 9), (6, 0, 8), (6, 0, 5), (3, 2, 2), (3, 2, 1), (3, 2, 4), (3, 2, 3), (3, 2, 6), (3, 1, 27), (3, 2, 8), (3, 2, 5), (1, 3, 16), (0, 4, 2), (0, 4, 1), (0, 4, 4), (0, 4, 3), (0, 4, 6), (1, 3, 20), (0, 4, 8), (0, 4, 5), (3, 2, 11), (3, 2, 12), (1, 3, 19), (0, 4, 7), (0, 4, 10), (5, 0, 34), (6, 0, 17), (5, 1, 2), (5, 1, 1), (5, 1, 4), (5, 1, 3), (5, 1, 6), (0, 4, 14), (5, 1, 8), (5, 1, 5), (3, 2, 20), (1, 3, 25), (0, 4, 15), (5, 1, 7), (2, 3, 2), (2, 3, 1), (2, 3, 4), (2, 3, 3), (2, 3, 6), (5, 1, 11), (2, 3, 8), (2, 3, 5), (5, 1, 14), (5, 1, 13), (0, 4, 19), (2, 3, 7), (2, 3, 10), (5, 1, 15), (5, 1, 16), (2, 3, 9), (5, 1, 18), (2, 3, 11), (2, 3, 12), (5, 1, 17), (7, 0, 2), (7, 0, 1), (7, 0, 4), (7, 0, 3), (7, 0, 6), (2, 3, 15), (7, 0, 8), (7, 0, 5), (2, 3, 18), (0, 4, 30), (0, 3, 43), (7, 0, 7), (7, 0, 10), (3, 2, 31), (3, 2, 38), (7, 0, 9), (4, 2, 2), (4, 2, 1), (4, 2, 4), (4, 2, 3), (4, 2, 6), (7, 0, 13), (4, 2, 8), (4, 2, 5), (2, 3, 24), (7, 0, 15), (7, 0, 16), (4, 2, 7), (4, 2, 10), (3, 2, 35), (5, 1, 34), (4, 2, 9), (7, 0, 20), (4, 2, 11), (1, 4, 2), (1, 4, 1), (1, 4, 4), (1, 4, 3), (1, 4, 6), (7, 0, 21), (1, 4, 8), (1, 4, 5), (4, 2, 16), (7, 0, 23), (4, 2, 18), (1, 4, 7), (1, 4, 10), (4, 2, 17), (4, 2, 20), (1, 4, 9), (2, 3, 38), (1, 4, 11), (1, 4, 12), (4, 2, 19), (1, 4, 14), (1, 4, 13), (7, 0, 30), (1, 3, 49), (2, 3, 42), (1, 4, 15), (1, 4, 16), (1, 3, 51), (1, 4, 18), (5, 1, 39), (6, 1, 2), (6, 1, 1), (6, 1, 4), (6, 1, 3), (6, 1, 6), (4, 2, 27), (6, 1, 8), (6, 1, 5), (1, 4, 22), (1, 4, 21), (2, 3, 48), (6, 1, 7), (6, 1, 10), (1, 4, 23), (1, 4, 24), (6, 1, 9), (4, 2, 36), (6, 1, 11), (6, 1, 12), (5, 1, 45), (6, 1, 14), (6, 1, 13), (1, 4, 28), (1, 4, 27), (3, 3, 2), (3, 3, 1), (3, 3, 4), (3, 3, 3), (3, 3, 6), (3, 2, 57), (3, 3, 8), (3, 3, 5), (6, 1, 20)]

def ok (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < w.2.2) && decide (w.2.2 ≤ 57) && ((n : ℤ) == 2 ^ w.1 * 3 ^ w.2.1 + ss w.2.2)

theorem table : ∀ n < 226, 1 < n → ok n (W.getD n (0, 0, 0)) = true := by decide +kernel

end OMA.P_oeis_a308411_R1_H1

theorem OMA.solution : OMA.R_oeis_a308411_R1.H1 := by
  intro n h1 h2
  have h := OMA.P_oeis_a308411_R1_H1.table n (by omega) h1
  simp only [OMA.P_oeis_a308411_R1_H1.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨(OMA.P_oeis_a308411_R1_H1.W.getD n (0, 0, 0)).1,
    (OMA.P_oeis_a308411_R1_H1.W.getD n (0, 0, 0)).2.1, _, h.1.1, ?_⟩
  rw [OMA.P_oeis_a308411_R1_H1.s_eq _ h.1.2]
  exact h.2

