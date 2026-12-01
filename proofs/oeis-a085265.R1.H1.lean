import OMAReductions.R_oeis_a085265_R1
import Mathlib

/-! Verify that each integer in the finite range is a positive square plus a positive
squarefree number. The bit sieve marks zero and multiples of squares of primes below
one thousand. Intersecting the shifted masks for the first fourteen positive squares
leaves no uncovered integer in the range. The kernel checks the resulting bit mask.
This builds on the proof by @MartinFoxy in pull request 66275. -/

namespace A085265H1

def rep (m c : ℕ) : ℕ := (2 ^ (m * c) - 1) / (2 ^ m - 1)

def N : ℕ := 10 ^ 6

def mask : ℕ :=
  ((List.range 1000).filter fun p => decide p.Prime).foldl
    (fun acc p => acc ||| rep (p * p) (N / (p * p) + 1)) 1

def badk (k : ℕ) : ℕ := (mask <<< (k*k)) ||| (2 ^ (k*k) - 1)

def allBad : ℕ := (List.range 14).foldl (fun acc k => acc &&& badk (k+1)) (2 ^ N - 1)

set_option maxRecDepth 100000 in
theorem allBad_eq : allBad >>> 14 = 0 := by decide +kernel

lemma two_le_pow (m : ℕ) (hm : 1 ≤ m) : 2 ≤ 2 ^ m := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm

theorem rep_eq_sum (m c : ℕ) (hm : 1 ≤ m) : rep m c = ∑ k ∈ Finset.range c, (2 ^ m) ^ k := by
  rw [Nat.geomSum_eq (two_le_pow m hm), rep, pow_mul]

theorem testBit_sum (m : ℕ) (hm : 1 ≤ m) (c j : ℕ) (hj : j < c) :
    (∑ k ∈ Finset.range c, (2 ^ m) ^ k).testBit (m * j) = true := by
  induction c with
  | zero => omega
  | succ c ih =>
    rw [Finset.sum_range_succ, add_comm, ← pow_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [Nat.testBit_two_pow_add_gt (Nat.mul_lt_mul_of_pos_left h hm)]
      exact ih h
    · subst h
      rw [Nat.testBit_two_pow_add_eq]
      have hsum := Nat.geomSum_lt (m := 2 ^ m) (s := Finset.range j)
        (two_le_pow m hm) (fun _ hk => Finset.mem_range.mp hk)
      rw [← pow_mul] at hsum
      rw [Nat.testBit_lt_two_pow hsum]
      rfl

theorem testBit_rep (m c s : ℕ) (hm : 1 ≤ m) (hd : m ∣ s) (hs : s < m * c) :
    (rep m c).testBit s = true := by
  obtain ⟨j, rfl⟩ := hd
  rw [rep_eq_sum m c hm]
  exact testBit_sum m hm c j (Nat.lt_of_mul_lt_mul_left hs)

theorem testBit_foldl_or {α : Type} (f : α → ℕ) (L : List α) (a s : ℕ) :
    (L.foldl (fun acc d => acc ||| f d) a).testBit s = (a.testBit s || L.any (fun d => (f d).testBit s)) := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp [ih, Bool.or_assoc]

theorem testBit_foldl_and {α : Type} (f : α → ℕ) (L : List α) (a s : ℕ) :
    (L.foldl (fun acc d => acc &&& f d) a).testBit s = (a.testBit s && L.all (fun d => (f d).testBit s)) := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp [ih, Bool.and_assoc]

theorem mask_spec (s : ℕ) (hs : s < N) (h : ¬ Squarefree s) : mask.testBit s = true := by
  by_cases hz : s = 0
  · subst s
    rw [mask, testBit_foldl_or]
    simp
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p, hp, hdvd⟩ := h
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdvd
  have hpN : p < 1000 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    norm_num [N] at hs
    omega
  rw [mask, testBit_foldl_or, Bool.or_eq_true, List.any_eq_true]
  refine Or.inr ⟨p, by simp [hp, hpN], ?_⟩
  have hpos := Nat.mul_pos hp.pos hp.pos
  apply testBit_rep _ _ _ hpos hdvd
  have hdiv := Nat.div_add_mod N (p * p)
  have hmod := Nat.mod_lt N hpos
  rw [Nat.mul_add, mul_one]
  omega

theorem cover_lemma (f : ℕ → ℕ) (L : List ℕ) (M n : ℕ) (hn : n < M)
    (h : (L.foldl (fun acc k => acc &&& f k) (2 ^ M - 1)).testBit n = false) :
    ∃ k ∈ L, (f k).testBit n = false := by
  rw [testBit_foldl_and, Nat.testBit_two_pow_sub_one] at h
  simp only [hn, decide_true, Bool.true_and] at h
  rw [List.all_eq_false] at h
  obtain ⟨k, hk, hk2⟩ := h
  exact ⟨k, hk, by simpa using hk2⟩

theorem bad_lemma (mk j n : ℕ) (h : ((mk <<< j) ||| (2 ^ j - 1)).testBit n = false) :
    j ≤ n ∧ mk.testBit (n - j) = false := by
  rw [Nat.testBit_lor, Bool.or_eq_false_iff, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one] at h
  obtain ⟨h1, h2⟩ := h
  have hge : j ≤ n := by simpa using h2
  simp only [ge_iff_le, hge, decide_true, Bool.true_and] at h1
  exact ⟨hge, h1⟩

theorem H1' : ∀ n : ℕ, 14 ≤ n → n < 10 ^ 6 →
    ∃ s k : ℕ, 1 ≤ s ∧ Squarefree s ∧ 1 ≤ k ∧ s + k ^ 2 = n := by
  intro n h14 hn
  have hnN : n < N := hn
  have h0 : allBad.testBit n = false := by
    have := congrArg (fun x => x.testBit (n - 14)) allBad_eq
    simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
    rwa [show 14 + (n - 14) = n by omega] at this
  obtain ⟨k, -, hk⟩ := cover_lemma (fun k => badk (k+1)) (List.range 14) N n hnN h0
  obtain ⟨hge, h1⟩ := bad_lemma mask ((k+1)*(k+1)) n hk
  have hsN : n - (k+1)*(k+1) < N := by omega
  have hsf : Squarefree (n - (k+1)*(k+1)) := by
    by_contra h
    simp [mask_spec _ hsN h] at h1
  exact ⟨n - (k+1)*(k+1), k+1, Nat.pos_of_ne_zero hsf.ne_zero, hsf, by omega,
    by rw [pow_two]; omega⟩


end A085265H1

theorem OMA.solution : OMA.R_oeis_a085265_R1.H1 := by
  intro n h14 hn
  exact A085265H1.H1' n h14 hn
