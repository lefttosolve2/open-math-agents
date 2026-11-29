import OMAReductions.R_OeisA109671_conjecture_R1
import Mathlib

/-!
# A109671, values not divisible by 3: closure under 5 and 7

main proves that the value set is closed under multiplication by 5 and by 7 (scaling blocks:
a (2268 * 2^K + j) = 5 * a j and a (20340 * 2^K + j) = 7 * a j for 0 < j < 2^K, from a
kernel-checked focus test of the blocks before 2268 and 20340; Larsen 2020, Lemma 3.13 in seed
form). So every m with 3 ∤ m occurs once its part coprime to 105 occurs.

H1 and H2 are the remaining hard cases; main proves every m with 5 ∣ m or 7 ∣ m from them.
* H1: every m > 0 coprime to 105 with m ≡ 1 (mod 3) occurs.
* H2: every m > 0 coprime to 105 with m ≡ 2 (mod 3) occurs.
Tested range: every m ≤ 14731 with 3 ∤ m occurs among a(1..2^30) (compute/a109671.c on the
research branch oma/OeisA109671.conjecture.R1.H2-research), the same range as the step itself.
-/


namespace A109671R2

open Finset OeisA109671


lemma a_even (n : ℕ) : a (2 * n) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [OeisA109671.a.eq_def, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * n / 2 = n by omega]

lemma a_odd (n : ℕ) (hn : 0 < n) :
    a (2 * n + 1) =
      if a (2 * n - 1) > a n then a (2 * n - 1) - a n else a (2 * n - 1) + a n := by
  rw [OeisA109671.a.eq_def, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega]

lemma a_dyadic (n k : ℕ) : a (2 ^ k * n) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, a_even, ih]

lemma a_block_scale (seed : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1) :
    ∀ k j : ℕ, 0 < j → j < 2 ^ k → a (3 * 2 ^ k + j) = 3 * a j := by
  have one : a 1 = 1 := by rw [OeisA109671.a.eq_def]; decide
  have three : a 3 = 2 := by
    change a (2 * 1 + 1) = 2
    rw [a_odd 1 (by decide), show 2 * 1 - 1 = 1 by decide, one]
    decide
  intro k
  induction k with
  | zero =>
    intro j hj hlt
    simp at hlt
    omega
  | succ k ih =>
    have hb : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ']; ring
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    intro j
    induction j using Nat.strong_induction_on with
    | _ j smaller =>
      intro hj hjk
      obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
      · calc
          a (3 * 2 ^ (k + 1) + 2 * q) = a (3 * 2 ^ k + q) := by
            rw [show 3 * 2 ^ (k + 1) + 2 * q = 2 * (3 * 2 ^ k + q) by omega, a_even]
          _ = 3 * a q := ih q (by omega) (by omega)
          _ = 3 * a (2 * q) := by rw [a_even]
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [show 2 * 0 + 1 = 1 by decide, hb, a_odd _ (by positivity), ← hb,
            seed (k + 1) (by omega), mul_comm 3 (2 ^ k), a_dyadic, three, one]
          decide
        · rw [show 3 * 2 ^ (k + 1) + (2 * q + 1) = 2 * (3 * 2 ^ k + q) + 1 by omega,
            a_odd _ (by positivity), a_odd q hq,
            show 2 * (3 * 2 ^ k + q) - 1 = 3 * 2 ^ (k + 1) + (2 * q - 1) by omega,
            smaller (2 * q - 1) (by omega) (by omega) (by omega), ih q hq (by omega)]
          split <;> split <;> omega

theorem firstValue : a 1 = 1 := by rw [OeisA109671.a.eq_def]; decide

theorem parity (n : ℕ) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [OeisA109671.a.eq_def]
        decide
      rw [a_even, ih k (by omega)]
      split <;> split <;> omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [firstValue]
      have hp := ih (2 * k - 1) (by omega)
      have hq := ih k (by omega)
      rw [a_odd k hk]
      generalize hx : a (2 * k - 1) = x at hp ⊢
      generalize hy : a k = y at hq ⊢
      have hshift : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
      have hprev : (2 * k - 1) % 3 = (2 * (k % 3) + 2) % 3 := by omega
      have hnext : (2 * k + 1) % 3 = (2 * (k % 3) + 1) % 3 := by omega
      rw [hprev] at hp
      rw [hnext]
      have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hc with h | h | h <;> simp [h] at hp hq ⊢ <;> split <;> omega

theorem oddSumLe (s t : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < k, s i = t (2 * i + 1)) :
    ∑ i ∈ range k, s i ≤ ∑ i ∈ range (2 * k), t i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, h k (by omega)]
    have hle := ih fun i hi => h i (by omega)
    omega

theorem focusInterleave {s t : ℕ → ℕ} {m n : ℕ}
    (hs : ∀ i < m, 2 * s i ≤ ∑ j ∈ range i, s j + 2) (hn : n ≤ 2 * m + 1)
    (hseed : t 0 = 1) (heven : ∀ j < m, s j = t (2 * j + 1))
    (hstep : ∀ j, 2 * j + 2 < n → t (2 * j + 2) ≤ t (2 * j) + t (2 * j + 1)) :
    ∀ i < n, 2 * t i ≤ ∑ j ∈ range i, t j + 2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp [hseed]
      | succ k =>
        have hi' : 2 * k + 2 < n := by omega
        have hk : k < m := by omega
        have hf := ih (2 * k) (by omega) (by omega)
        have hg := hs k hk
        rw [heven k hk] at hg
        have hle := oddSumLe s t k fun j hj => heven j (by omega)
        have ht := hstep k hi'
        rw [Nat.mul_succ, sum_range_succ t (2 * k + 1), sum_range_succ t (2 * k)]
        omega
    · have hk : k < m := by omega
      have hf := hs k hk
      have ht := oddSumLe s t k fun j hj => heven j (by omega)
      rw [heven k hk] at hf
      rw [sum_range_succ]
      omega

-- Reading the old block backward bounds the new odd terms by the remaining budget.
theorem firstDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hfocus : ∀ i < n - 1, 2 * a (n - (i + 1)) ≤ ∑ j ∈ range i, a (n - (j + 1)) + 2) :
    a (2 * n - (0 + 1)) = 1 := by
  have bound (j : ℕ) (hj : j < n) :
      a (2 * j + 1) ≤ ∑ i ∈ range (n - 1 - j), a (n - (i + 1)) + 2 := by
    induction j with
    | zero =>
      simpa only [Nat.mul_zero, Nat.zero_add, firstValue] using
        (show 1 ≤ ∑ i ∈ range (n - 1 - 0), a (n - (i + 1)) + 2 by omega)
    | succ j ih =>
      have hj' : j < n := by omega
      obtain ⟨k, hkdef⟩ : ∃ k, k = n - 1 - (j + 1) := ⟨_, rfl⟩
      have eq : n - 1 - j = k + 1 := by omega
      have hk : k < n - 1 := by omega
      have ha : a (n - (k + 1)) = a (j + 1) := by
        congr 1
        omega
      have hb := ih hj'
      rw [eq, sum_range_succ, ha] at hb
      have hc := hfocus k hk
      rw [ha] at hc
      rw [a_odd (j + 1) (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
        show n - 1 - (j + 1) = k by omega]
      change (if a (2 * j + 1) > a (j + 1) then a (2 * j + 1) - a (j + 1)
        else a (2 * j + 1) + a (j + 1)) ≤ ∑ i ∈ range k, a (n - (i + 1)) + 2
      split <;> omega
  have hlast := bound (n - 1) (by omega)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, Nat.sub_self] at hlast
  simp only [sum_range_zero, Nat.zero_add] at hlast
  have hmod : (2 * n - 1) % 3 ≠ 0 := by
    obtain ⟨q, hq⟩ := hm
    omega
  have hp := parity (2 * n - 1)
  rw [if_neg hmod] at hp
  change a (2 * n - 1) = 1
  omega

theorem focusDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hfocus : ∀ i < n - 1, 2 * a (n - (i + 1)) ≤ ∑ j ∈ range i, a (n - (j + 1)) + 2) :
    ∀ i < 2 * n - 1, 2 * a (2 * n - (i + 1)) ≤ ∑ j ∈ range i, a (2 * n - (j + 1)) + 2 := by
  refine focusInterleave (s := fun i => a (n - (i + 1))) (t := fun i => a (2 * n - (i + 1)))
    hfocus (by omega) (firstDouble hn hm hfocus) ?_ ?_
  · intro j hj
    show a (n - (j + 1)) = a (2 * n - (2 * j + 1 + 1))
    rw [show 2 * n - (2 * j + 1 + 1) = 2 * (n - (j + 1)) by omega, a_even]
  · intro j hj
    obtain ⟨k, hkdef⟩ : ∃ k, k = n - (j + 1) := ⟨_, rfl⟩
    have hk : 0 < k := by omega
    show a (2 * n - (2 * j + 2 + 1)) ≤ a (2 * n - (2 * j + 1)) + a (2 * n - (2 * j + 1 + 1))
    rw [show 2 * n - (2 * j + 2 + 1) = 2 * k - 1 by omega,
      show 2 * n - (2 * j + 1) = 2 * k + 1 by omega,
      show 2 * n - (2 * j + 1 + 1) = 2 * k by omega,
      a_even, a_odd k hk]
    split <;> omega

theorem a_one : a 1 = 1 := by rw [OeisA109671.a.eq_def]; decide

/-- General scaling block: if `a (c * 2 ^ k + 1) = v` for every `k > 0`, the block after
`c * 2 ^ k` is `v` times the sequence. (Larsen 2020, Lemma 3.13, in seed form.) -/
theorem similar (c v : ℕ) (seed : ∀ k : ℕ, 0 < k → a (c * 2 ^ k + 1) = v) :
    ∀ k j : ℕ, 0 < j → j < 2 ^ k → a (c * 2 ^ k + j) = v * a j := by
  intro k
  induction k with
  | zero =>
    intro j hj hlt
    simp at hlt
    omega
  | succ k ih =>
    have hb : c * 2 ^ (k + 1) = 2 * (c * 2 ^ k) := by rw [pow_succ']; ring
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    intro j
    induction j using Nat.strong_induction_on with
    | _ j smaller =>
      intro hj hjk
      obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
      · calc
          a (c * 2 ^ (k + 1) + 2 * q) = a (c * 2 ^ k + q) := by
            rw [show c * 2 ^ (k + 1) + 2 * q = 2 * (c * 2 ^ k + q) by omega, a_even]
          _ = v * a q := ih q (by omega) (by omega)
          _ = v * a (2 * q) := by rw [a_even]
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [show 2 * 0 + 1 = 1 by decide, seed (k + 1) (by omega), a_one, mul_one]
        · have h1 : a (c * 2 ^ (k + 1) + (2 * q - 1)) = v * a (2 * q - 1) :=
            smaller (2 * q - 1) (by omega) (by omega) (by omega)
          have h2 : a (c * 2 ^ k + q) = v * a q := ih q hq (by omega)
          rw [show c * 2 ^ (k + 1) + (2 * q + 1) = 2 * (c * 2 ^ k + q) + 1 by omega,
            a_odd _ (by omega), a_odd q hq,
            show 2 * (c * 2 ^ k + q) - 1 = c * 2 ^ (k + 1) + (2 * q - 1) by omega, h1, h2]
          rcases Nat.eq_zero_or_pos v with rfl | hv
          · simp
          · by_cases h : a (2 * q - 1) > a q
            · rw [if_pos (Nat.mul_lt_mul_of_pos_left h hv), if_pos h, Nat.mul_sub]
            · rw [if_neg (by intro h'; exact h (Nat.lt_of_mul_lt_mul_left h')), if_neg h,
                Nat.mul_add]

/-- Focus is inherited by every dyadic multiple (Larsen 2020, Thm 3.5). -/
theorem focus_pow {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hf : ∀ i < n - 1, 2 * a (n - (i + 1)) ≤ ∑ j ∈ range i, a (n - (j + 1)) + 2) (k : ℕ) :
    ∀ i < n * 2 ^ k - 1,
      2 * a (n * 2 ^ k - (i + 1)) ≤ ∑ j ∈ range i, a (n * 2 ^ k - (j + 1)) + 2 := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ, show n * (2 ^ k * 2) = 2 * (n * 2 ^ k) by ring]
    exact focusDouble (by positivity) (Dvd.dvd.mul_right hm _) ih

theorem focus_seed {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hf : ∀ i < n - 1, 2 * a (n - (i + 1)) ≤ ∑ j ∈ range i, a (n - (j + 1)) + 2) :
    ∀ k : ℕ, 0 < k → a (n * 2 ^ k + 1) = a n + 1 := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h1' : a (2 * (n * 2 ^ j) - 1) = 1 :=
    firstDouble (by positivity) (Dvd.dvd.mul_right hm _) (focus_pow hn hm hf j)
  have h2 : a (n * 2 ^ j) = a n := by rw [mul_comm, a_dyadic]
  rw [pow_succ, show n * (2 ^ j * 2) + 1 = 2 * (n * 2 ^ j) + 1 by ring,
    a_odd _ (by positivity), h1', h2]
  split <;> omega

theorem focus_similar {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hf : ∀ i < n - 1, 2 * a (n - (i + 1)) ≤ ∑ j ∈ range i, a (n - (j + 1)) + 2) :
    ∀ k j : ℕ, 0 < j → j < 2 ^ k → a (n * 2 ^ k + j) = (a n + 1) * a j :=
  similar n (a n + 1) (focus_seed hn hm hf)

-- Forcing, block step, table, forward check (as hypotheses on functions).

/-- The forcing recursor: evaluates its argument before calling `f`. -/
theorem strict_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) n = f n := by
  cases n <;> rfl

theorem blk_cons' (B : ℕ → List ℕ → List ℕ)
    (hcons : ∀ p x xs, B p (x :: xs) = Nat.rec (motive := fun _ => List ℕ)
      (x :: 0 :: B 0 xs) (fun m _ => x :: (m + 1) :: B (m + 1) xs)
      (if p > x then p - x else p + x))
    (p x : ℕ) (xs : List ℕ) : B p (x :: xs) =
    x :: (if p > x then p - x else p + x) :: B (if p > x then p - x else p + x) xs := by
  rw [hcons, strict_eq _ (fun y => x :: y :: B y xs)]

theorem blk_len (B : ℕ → List ℕ → List ℕ) (hnil : ∀ p, B p [] = [])
    (hcons : ∀ p x xs, B p (x :: xs) = Nat.rec (motive := fun _ => List ℕ)
      (x :: 0 :: B 0 xs) (fun m _ => x :: (m + 1) :: B (m + 1) xs)
      (if p > x then p - x else p + x)) :
    ∀ (l : List ℕ) (p : ℕ), (B p l).length = 2 * l.length := by
  intro l
  induction l with
  | nil => intro p; rw [hnil]; rfl
  | cons x xs ih => intro p; rw [blk_cons' B hcons]; simp [ih]; omega

theorem blk_spec (B : ℕ → List ℕ → List ℕ)
    (hcons : ∀ p x xs, B p (x :: xs) = Nat.rec (motive := fun _ => List ℕ)
      (x :: 0 :: B 0 xs) (fun m _ => x :: (m + 1) :: B (m + 1) xs)
      (if p > x then p - x else p + x)) :
    ∀ (l : List ℕ) (Q p : ℕ), 0 < Q → p = a (2 * Q - 1) →
    (∀ i < l.length, l.getD i 0 = a (Q + i)) →
    ∀ i < 2 * l.length, (B p l).getD i 0 = a (2 * Q + i) := by
  intro l
  induction l with
  | nil => intro Q p _ _ _ i hi; simp at hi
  | cons x xs ih =>
    intro Q p hQ hp hl i hi
    have hx : x = a Q := by simpa using hl 0 (by simp)
    have hy : (if p > x then p - x else p + x) = a (2 * Q + 1) := by
      rw [a_odd Q hQ, ← hp, ← hx]
    rw [blk_cons' B hcons, hy]
    match i, hi with
    | 0, _ => rw [List.getD_cons_zero, hx, Nat.add_zero, a_even]
    | 1, _ => rw [List.getD_cons_succ, List.getD_cons_zero]
    | i + 2, hi =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      have hlen : i < 2 * xs.length := by simp at hi; omega
      have h := ih (Q + 1) (a (2 * Q + 1)) (by omega)
        (by rw [show 2 * (Q + 1) - 1 = 2 * Q + 1 by omega])
        (fun j hj => by
          have := hl (j + 1) (by simpa using hj)
          rw [List.getD_cons_succ] at this
          rw [this, show Q + (j + 1) = Q + 1 + j by omega]) i hlen
      rw [h, show 2 * (Q + 1) + i = 2 * Q + (i + 2) by omega]

theorem G_spec (B : ℕ → List ℕ → List ℕ) (hnil : ∀ p, B p [] = [])
    (hcons : ∀ p x xs, B p (x :: xs) = Nat.rec (motive := fun _ => List ℕ)
      (x :: 0 :: B 0 xs) (fun m _ => x :: (m + 1) :: B (m + 1) xs)
      (if p > x then p - x else p + x))
    (G : ℕ → List ℕ) (h0 : G 0 = [1]) (hs : ∀ k, G (k + 1) = 1 :: B 1 (G k)) :
    ∀ k : ℕ, ∀ i < (G k).length, (G k).getD i 0 = a (i + 1) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [h0] at hi ⊢
    have : i = 0 := by simpa using hi
    subst this
    rw [Nat.zero_add, a_one]; rfl
  | succ k ih =>
    intro i hi
    rw [hs] at hi ⊢
    match i, hi with
    | 0, _ => rw [List.getD_cons_zero, Nat.zero_add, a_one]
    | i + 1, hi =>
      rw [List.getD_cons_succ]
      have hlen : i < 2 * (G k).length := by
        simp [blk_len B hnil hcons] at hi; omega
      have h := blk_spec B hcons (G k) 1 1 (by norm_num)
        (by rw [show 2 * 1 - 1 = 1 by norm_num, a_one])
        (fun j hj => by rw [ih j hj, add_comm]) i hlen
      rw [h, show 2 * 1 + i = i + 1 + 1 by omega]

theorem fchk_spec (F : ℕ → List ℕ → ℕ → ℕ → Bool)
    (h0 : ∀ l acc tot, F 0 l acc tot = (acc == tot))
    (hnil : ∀ c acc tot, F (c + 1) [] acc tot = false)
    (hcons : ∀ c x xs acc tot, F (c + 1) (x :: xs) acc tot = Nat.rec (motive := fun _ => Bool)
      (decide (2 * x + 0 ≤ tot + 2) && F c xs 0 tot)
      (fun m _ => decide (2 * x + (m + 1) ≤ tot + 2) && F c xs (m + 1) tot) (acc + x)) :
    ∀ (c : ℕ) (l : List ℕ) (acc tot : ℕ), F c l acc tot = true →
    c ≤ l.length ∧ acc + ∑ j ∈ range c, l.getD j 0 = tot ∧
    ∀ i < c, 2 * l.getD i 0 + (acc + ∑ j ∈ range (i + 1), l.getD j 0) ≤ tot + 2 := by
  intro c
  induction c with
  | zero =>
    intro l acc tot h
    rw [h0] at h
    have h' : acc = tot := by simpa using h
    exact ⟨by omega, by simp [h'], by intro i hi; omega⟩
  | succ c ih =>
    intro l acc tot h
    cases l with
    | nil => rw [hnil] at h; exact absurd h (by decide)
    | cons x xs =>
      rw [hcons, strict_eq (acc + x) (fun s => decide (2 * x + s ≤ tot + 2) && F c xs s tot)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2, h3⟩ := ih xs (acc + x) tot h.2
      have hsh : ∀ m, ∑ j ∈ range (m + 1), (x :: xs).getD j 0
          = x + ∑ j ∈ range m, xs.getD j 0 := by
        intro m
        rw [Finset.sum_range_succ']
        simp [add_comm]
      refine ⟨by simp; omega, by rw [hsh]; omega, ?_⟩
      intro i hi
      cases i with
      | zero =>
        rw [hsh 0, List.getD_cons_zero]
        have : ∑ j ∈ range 0, xs.getD j 0 = 0 := by simp
        omega
      | succ i =>
        rw [hsh (i + 1), List.getD_cons_succ]
        have := h3 i (by omega)
        omega

theorem rev_sum (n : ℕ) : ∀ i : ℕ, i ≤ n - 1 →
    ∑ j ∈ range i, a (n - (j + 1)) + ∑ j ∈ range (n - 1 - i), a (j + 1)
      = ∑ j ∈ range (n - 1), a (j + 1) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : ∑ j ∈ range (n - 1 - i), a (j + 1)
        = ∑ j ∈ range (n - 1 - (i + 1)), a (j + 1) + a (n - (i + 1)) := by
      rw [show n - 1 - i = (n - 1 - (i + 1)) + 1 by omega, sum_range_succ]
      rw [show n - 1 - (i + 1) + 1 = n - (i + 1) by omega]
    rw [sum_range_succ]
    omega

theorem scale_of_fchk (B : ℕ → List ℕ → List ℕ) (hnil : ∀ p, B p [] = [])
    (hcons : ∀ p x xs, B p (x :: xs) = Nat.rec (motive := fun _ => List ℕ)
      (x :: 0 :: B 0 xs) (fun m _ => x :: (m + 1) :: B (m + 1) xs)
      (if p > x then p - x else p + x))
    (G : ℕ → List ℕ) (hG0 : G 0 = [1]) (hGs : ∀ k, G (k + 1) = 1 :: B 1 (G k))
    (F : ℕ → List ℕ → ℕ → ℕ → Bool)
    (hF0 : ∀ l acc tot, F 0 l acc tot = (acc == tot))
    (hFnil : ∀ c acc tot, F (c + 1) [] acc tot = false)
    (hFcons : ∀ c x xs acc tot, F (c + 1) (x :: xs) acc tot = Nat.rec (motive := fun _ => Bool)
      (decide (2 * x + 0 ≤ tot + 2) && F c xs 0 tot)
      (fun m _ => decide (2 * x + (m + 1) ≤ tot + 2) && F c xs (m + 1) tot) (acc + x))
    (k n tot e c s : ℕ) (hn : n = 2 ^ s * c) (hc : 0 < c) (hcn : c < n)
    (h3 : 3 ∣ n) (h : F (n - 1) (G k) 0 tot = true) (he : (G k).getD (c - 1) 0 = e) :
    ∀ K j : ℕ, 0 < j → j < 2 ^ K → a (n * 2 ^ K + j) = (e + 1) * a j := by
  obtain ⟨hlen, htot, hall⟩ := fchk_spec F hF0 hFnil hFcons _ _ _ _ h
  have hg : ∀ j, j < n - 1 → (G k).getD j 0 = a (j + 1) :=
    fun j hj => G_spec B hnil hcons G hG0 hGs k j (by omega)
  have hps : ∀ m, m ≤ n - 1 →
      ∑ j ∈ range m, (G k).getD j 0 = ∑ j ∈ range m, a (j + 1) := by
    intro m hm
    exact Finset.sum_congr rfl (fun j hj => hg j (by have := Finset.mem_range.mp hj; omega))
  have hfoc : ∀ i < n - 1, 2 * a (n - (i + 1)) ≤ ∑ j ∈ range i, a (n - (j + 1)) + 2 := by
    intro i hi
    have h1 := hall (n - 1 - (i + 1)) (by omega)
    rw [hg _ (by omega), hps _ (by omega), show n - 1 - (i + 1) + 1 = n - 1 - i by omega] at h1
    rw [hps _ (le_refl _)] at htot
    have h2 := rev_sum n i (by omega)
    rw [show n - (i + 1) = n - 1 - i by omega]
    omega
  have hac : a c = e := by
    rw [← he, G_spec B hnil hcons G hG0 hGs k (c - 1) (by omega), show c - 1 + 1 = c by omega]
  have han : a n = e := by rw [hn, a_dyadic, hac]
  have hsim := focus_similar (n := n) (by omega) h3 hfoc
  rw [han] at hsim
  exact hsim

/-- The concrete instance: block step, table and forward check as explicit recursors. -/
theorem scale_concrete (k n tot e c s : ℕ) (hn : n = 2 ^ s * c) (hc : 0 < c) (hcn : c < n)
    (h3 : 3 ∣ n)
    (h : Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool)
      (fun _ acc tot => acc == tot)
      (fun _ ih l acc tot => List.rec (motive := fun _ => Bool) false
        (fun x xs _ => Nat.rec (motive := fun _ => Bool)
          (decide (2 * x + 0 ≤ tot + 2) && ih xs 0 tot)
          (fun m _ => decide (2 * x + (m + 1) ≤ tot + 2) && ih xs (m + 1) tot) (acc + x)) l)
      (n - 1)
      (Nat.rec (motive := fun _ => List ℕ) [1]
        (fun _ g => 1 :: List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
          (fun x _ ih q => Nat.rec (motive := fun _ => List ℕ) (x :: 0 :: ih 0)
            (fun m _ => x :: (m + 1) :: ih (m + 1)) (if q > x then q - x else q + x)) g 1) k)
      0 tot = true)
    (he : (Nat.rec (motive := fun _ => List ℕ) [1]
        (fun _ g => 1 :: List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
          (fun x _ ih q => Nat.rec (motive := fun _ => List ℕ) (x :: 0 :: ih 0)
            (fun m _ => x :: (m + 1) :: ih (m + 1)) (if q > x then q - x else q + x)) g 1) k :
        List ℕ).getD (c - 1) 0 = e) :
    ∀ K j : ℕ, 0 < j → j < 2 ^ K → a (n * 2 ^ K + j) = (e + 1) * a j :=
  scale_of_fchk
    (fun p l => List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
      (fun x _ ih q => Nat.rec (motive := fun _ => List ℕ) (x :: 0 :: ih 0)
        (fun m _ => x :: (m + 1) :: ih (m + 1)) (if q > x then q - x else q + x)) l p)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun k => Nat.rec (motive := fun _ => List ℕ) [1]
      (fun _ g => 1 :: List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
        (fun x _ ih q => Nat.rec (motive := fun _ => List ℕ) (x :: 0 :: ih 0)
          (fun m _ => x :: (m + 1) :: ih (m + 1)) (if q > x then q - x else q + x)) g 1) k)
    rfl (fun _ => rfl)
    (fun c => Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → Bool)
      (fun _ acc tot => acc == tot)
      (fun _ ih l acc tot => List.rec (motive := fun _ => Bool) false
        (fun x xs _ => Nat.rec (motive := fun _ => Bool)
          (decide (2 * x + 0 ≤ tot + 2) && ih xs 0 tot)
          (fun m _ => decide (2 * x + (m + 1) ≤ tot + 2) && ih xs (m + 1) tot) (acc + x)) l) c)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    k n tot e c s hn hc hcn h3 h he

set_option maxRecDepth 1000000 in
theorem five_similar : ∀ K j : ℕ, 0 < j → j < 2 ^ K → a (2268 * 2 ^ K + j) = 5 * a j :=
  scale_concrete 11 2268 27300 4 567 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000000 in
theorem seven_similar : ∀ K j : ℕ, 0 < j → j < 2 ^ K → a (20340 * 2 ^ K + j) = 7 * a j :=
  scale_concrete 14 20340 461052 6 5085 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- A scaling block makes the value set closed under multiplication by its factor. -/
theorem closed_of_similar (N v : ℕ)
    (hs : ∀ K j : ℕ, 0 < j → j < 2 ^ K → a (N * 2 ^ K + j) = v * a j)
    (m : ℕ) (h : ∃ n : ℕ, 0 < n ∧ a n = m) : ∃ n : ℕ, 0 < n ∧ a n = v * m := by
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨N * 2 ^ n + n, by omega, hs n n hn Nat.lt_two_pow_self⟩

theorem closed_5 (m : ℕ) (h : ∃ n : ℕ, 0 < n ∧ OeisA109671.a n = m) :
    ∃ n : ℕ, 0 < n ∧ OeisA109671.a n = 5 * m :=
  closed_of_similar _ _ five_similar m h

theorem closed_7 (m : ℕ) (h : ∃ n : ℕ, 0 < n ∧ OeisA109671.a n = m) :
    ∃ n : ℕ, 0 < n ∧ OeisA109671.a n = 7 * m :=
  closed_of_similar _ _ seven_similar m h

end A109671R2

namespace OMA.R_OeisA109671_conjecture_R1_H2_R2

open OeisA109671

/-- Values coprime to 105 that are 1 mod 3 occur. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Nat.Coprime m 105 → m % 3 = 1 → ∃ n : ℕ, 0 < n ∧ a n = m

/-- Values coprime to 105 that are 2 mod 3 occur. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Nat.Coprime m 105 → m % 3 = 2 → ∃ n : ℕ, 0 < n ∧ a n = m

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R1.H2 := by
  intro h1 h2 m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm h3
    by_cases d5 : 5 ∣ m
    · obtain ⟨q, rfl⟩ := d5
      exact A109671R2.closed_5 q (ih q (by omega) (by omega) (by omega))
    by_cases d7 : 7 ∣ m
    · obtain ⟨q, rfl⟩ := d7
      exact A109671R2.closed_7 q (ih q (by omega) (by omega) (by omega))
    have hc : Nat.Coprime m 105 := by
      have e : (105 : ℕ) = 3 * 5 * 7 := by norm_num
      rw [e, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3))
      · exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr d5))
      · exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr d7))
    have : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with h | h
    · exact h1 m hm hc h
    · exact h2 m hm hc h

end OMA.R_OeisA109671_conjecture_R1_H2_R2
