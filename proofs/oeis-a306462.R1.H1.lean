import OMAReductions.R_oeis_a306462_R1
import Mathlib

/-!
# oeis-a306462.R1.H1: the range 0 < n ≤ 10000

Shortened from the proof on main (credit: the authors of the merged proof; the finiteness
argument and the binomial encoding `C` are theirs). The sieve is the one of our proof for
oeis-a306471.R1.H1.

Method: a sieve with bit sets. `H` has bit `C(2w,2)` for each `0 < w ≤ 71`. For a triple
`t = (x, y, z)` with base value `B t`, the bit set `H <<< B t` holds every `n` that has a
representation with this triple. A fold over all triples keeps the set `S1` of `n` hit once
and the set `S2` of `n` hit by two different triples. The kernel checks that every `n` in
`1..10000` is in `S1`, and is in `S2` or in the exception set `{1, 4, 5, 14, 19}`
(the bits of `540722`).
-/

namespace A306462S

def C (k m : ℕ) : ℕ := m.descFactorial k / k.factorial

def H : ℕ := (List.range 71).foldr (fun w a => 2 ^ C 2 (2 * w + 2) ||| a) 0

def B (t : ℕ × ℕ × ℕ) : ℕ := C 3 (t.1 + 2) + C 4 (t.2.1 + 3) + C 5 (t.2.2 + 4)

def G (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  l.foldr (fun t p => (p.1 ||| H <<< B t, p.2 ||| p.1 &&& H <<< B t)) (0, 0)

def L : List (ℕ × ℕ × ℕ) := List.range 39 ×ˢ List.range 21 ×ˢ List.range 15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk : ((G L).1 &&& ((G L).2 ||| 540722)) >>> 1 % 2 ^ 10000 = 2 ^ 10000 - 1 := by
  decide +kernel

theorem hH (m : ℕ) (h : H.testBit m) : ∃ w, C 2 (2 * w + 2) = m := by
  unfold H at h
  generalize List.range 71 = l at h
  induction l with
  | nil => simp at h
  | cons w l ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    exact h.elim (⟨w, ·⟩) ih

theorem inv (n : ℕ) : ∀ l : List (ℕ × ℕ × ℕ), l.Nodup →
    ((G l).1.testBit n → ∃ t ∈ l, (H <<< B t).testBit n) ∧
    ((G l).2.testBit n → ∃ t ∈ l, ∃ s ∈ l, t ≠ s ∧ (H <<< B t).testBit n ∧
      (H <<< B s).testBit n)
  | [], _ => by simp [G]
  | t :: l, hl => by
    obtain ⟨hn, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i1, i2⟩ := inv n l hl
    simp only [G, List.foldr_cons, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
      Bool.and_eq_true] at *
    refine ⟨fun h => h.elim (fun h => ?_) (fun h => ⟨t, by simp, h⟩),
      fun h => h.elim (fun h => ?_) (fun ⟨h1, h2⟩ => ?_)⟩
    · obtain ⟨s, hs, h⟩ := i1 h; exact ⟨s, by simp [hs], h⟩
    · obtain ⟨a, ha, b, hb, h⟩ := i2 h; exact ⟨a, by simp [ha], b, by simp [hb], h⟩
    · obtain ⟨s, hs, h1⟩ := i1 h1
      exact ⟨t, by simp, s, by simp [hs], fun e => hn (e ▸ hs), h2, h1⟩

theorem hM (n : ℕ) (t : ℕ × ℕ × ℕ) (h : (H <<< B t).testBit n) :
    ∃ w, OMA.S_oeis_a306462.P n w t.1 t.2.1 t.2.2 := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨w, hw⟩ := hH _ h.2
  refine ⟨w + 1, ?_⟩
  simp only [C, B, ← Nat.choose_eq_descFactorial_div_factorial] at hw h
  unfold OMA.S_oeis_a306462.P
  rw [Nat.mul_succ]
  omega

theorem lc (k x : ℕ) : x ≤ (x + k).choose (k + 1) := by
  induction x with
  | zero => exact Nat.zero_le _
  | succ x ih =>
    rw [show x + 1 + k = (x + k) + 1 by omega, Nat.choose_succ_succ']
    have := Nat.choose_pos (show k ≤ x + k by omega)
    omega

theorem fin (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a306462.P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
  rintro ⟨a, b, c, d⟩ hs
  simp only [Set.mem_ofPred_eq, OMA.S_oeis_a306462.P] at hs
  have h3 : 2 * a - 1 ≤ (2 * a - 1 + 1).choose 2 := lc 1 (2 * a - 1)
  rw [show 2 * a - 1 + 1 = 2 * a by omega] at h3
  have h4 : b ≤ (b + 2).choose 3 := lc 2 b
  have h5 : c ≤ (c + 3).choose 4 := lc 3 c
  have h6 : d ≤ (d + 4).choose 5 := lc 4 d
  show a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n
  omega

theorem nd : L.Nodup := List.nodup_range.product (List.nodup_range.product List.nodup_range)

end A306462S

open A306462S in
theorem OMA.solution : OMA.R_oeis_a306462_R1.H1 := by
  intro n h1 h2
  have h := congrArg (·.testBit (n - 1)) chk
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.testBit_and, Nat.testBit_or, show 1 + (n - 1) = n by omega,
    show n - 1 < 10000 by omega, decide_true, Bool.true_and, Bool.and_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨t, -, ht⟩ := (inv n L nd).1 h.1
  obtain ⟨u, hu⟩ := hM n t ht
  unfold OMA.S_oeis_a306462.a
  refine ⟨(Set.ncard_pos (fin n)).2 ⟨(u, t), hu⟩, fun e => h.2.elim (fun h => ?_) (fun h => ?_)⟩
  · obtain ⟨t, -, s, -, hts, ht, hs⟩ := (inv n L nd).2 h
    obtain ⟨u, hu⟩ := hM n t ht
    obtain ⟨v, hv⟩ := hM n s hs
    have := (Set.one_lt_ncard (fin n)).2 ⟨(u, t), hu, (v, s), hv, fun e => hts (Prod.ext_iff.1 e).2⟩
    omega
  · have := Nat.ge_two_pow_of_testBit h
    have : n < 20 := (Nat.pow_lt_pow_iff_right (by omega)).1 (this.trans_lt (by decide))
    exact (by decide : ∀ k < 20, Nat.testBit 540722 k = true →
      k ∈ ({1, 4, 5, 14, 19} : Finset ℕ)) n this h
