import OMAReductions.R_oeis_a273108_R1
import Mathlib

/-!
# oeis-a273108.R1.H1: the range 0 < n ≤ 10000

Shortened from the proof on main (credit: the authors of the merged proof; the finiteness
argument is theirs). The sieve is the one of our proofs for oeis-a306471.R1.H1 and
oeis-a306462.R1.H1.

Method: a sieve with bit sets. `Q k` has bit `c * c` for each `c < k`. `L` lists every triple
`(x, y, z)` with `x ≤ y`, `z < y` and `(x + y)^2 + (4z)^2` a square (the square test is a bit of
`Q 314`). For a triple `t`, the bit set `Q 101 <<< B t` holds every `n = B t + w^2`. A fold over
`L` keeps the set `S1` of `n` hit once and the set `S2` of `n` hit by two different triples.
The kernel checks that every `n` in `1..10000` is in `S1`, and is in `S2` or in the bit set `E`
of the exceptions. `L` is strictly sorted by `key`, so it has no duplicates.
-/

namespace A273108S

theorem hF {α : Type} (f : α → ℕ) (b n : ℕ) : ∀ l : List α,
    (l.foldr (fun p a => 2 ^ f p ||| a) b).testBit n → (∃ p ∈ l, f p = n) ∨ b.testBit n
  | [], h => .inr h
  | p :: l, h => by
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    refine h.elim (fun h => .inl ⟨p, by simp, h⟩) fun h => ?_
    obtain ⟨q, hq, e⟩ | h := hF f b n l h
    · exact .inl ⟨q, by simp [hq], e⟩
    · exact .inr h

def Q (k : ℕ) : ℕ := (List.range k).foldr (fun c a => 2 ^ (c * c) ||| a) 0

theorem hQ {k m : ℕ} (h : (Q k).testBit m) : ∃ c, c * c = m := by
  obtain ⟨c, -, e⟩ | h := hF _ 0 m _ h
  · exact ⟨c, e⟩
  · simp at h

def L : List (ℕ × ℕ × ℕ) :=
  ((List.range 142 ×ˢ List.range 71).filter fun p => (Q 314).testBit (p.1 ^ 2 + (4 * p.2) ^ 2)).flatMap
    fun p => ((List.range 71).filter fun x => 2 * x ≤ p.1 ∧ p.2 + x < p.1).map fun x => (x, p.1 - x, p.2)

def key (t : ℕ × ℕ × ℕ) : ℕ := ((t.1 + t.2.1) * 128 + t.2.2) * 128 + t.1

def B (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2

def G (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  l.foldr (fun t p => (p.1 ||| Q 101 <<< B t, p.2 ||| p.1 &&& Q 101 <<< B t)) (0, 0)

def E : ℕ := (List.range 7 ×ˢ [1, 3, 7, 15, 23, 135, 183]).foldr
  (fun p a => 2 ^ (4 ^ p.1 * p.2) ||| a) (2 ^ 39 ||| 2 ^ 47 ||| 2 ^ 95 ||| 2 ^ 543)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chk : ((G L).1 &&& ((G L).2 ||| E)) >>> 1 % 2 ^ 10000 = 2 ^ 10000 - 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem srt : (L.map key).IsChain (· < ·) := by decide +kernel

theorem nd : L.Nodup :=
  (List.pairwise_map.1 srt.pairwise).imp fun h e => by subst e; omega

theorem inv (n : ℕ) : ∀ l : List (ℕ × ℕ × ℕ), l.Nodup →
    ((G l).1.testBit n → ∃ t ∈ l, (Q 101 <<< B t).testBit n) ∧
    ((G l).2.testBit n → ∃ t ∈ l, ∃ s ∈ l, t ≠ s ∧ (Q 101 <<< B t).testBit n ∧
      (Q 101 <<< B s).testBit n)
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

theorem hM (n : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ L) (h : (Q 101 <<< B t).testBit n) :
    ∃ w, OMA.S_oeis_a273108.P n t.1 t.2.1 t.2.2 w := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨w, hw⟩ := hQ h.2
  simp only [L, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
    decide_eq_true_eq] at ht
  obtain ⟨⟨s, z⟩, ⟨-, hs⟩, x, ⟨-, h1, h2⟩, rfl⟩ := ht
  obtain ⟨c, hc⟩ := hQ hs
  simp only [B] at h hw hc h1 h2 ⊢
  refine ⟨w, by omega, by omega, ⟨c, ?_⟩, ?_⟩
  · rw [show x + (s - x) = s by omega]; exact hc.symm
  · rw [sq w]; omega

theorem fin (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a273108.P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
  rintro ⟨x, y, z, w⟩ ⟨_, _, _, hsum⟩
  dsimp only at hsum
  have h2 : ∀ u : ℕ, u ^ 2 ≤ n → u ≤ n := fun u hu =>
    Nat.le_trans (Nat.le_self_pow (by decide) u) hu
  exact ⟨h2 x (by omega), h2 y (by omega), h2 z (by omega), h2 w (by omega)⟩

end A273108S

open A273108S in
theorem OMA.solution : OMA.R_oeis_a273108_R1.H1 := by
  intro n h1 h2
  have h := congrArg (·.testBit (n - 1)) chk
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.testBit_and, Nat.testBit_or, show 1 + (n - 1) = n by omega,
    show n - 1 < 10000 by omega, decide_true, Bool.true_and, Bool.and_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨t, ht, ht'⟩ := (inv n L nd).1 h.1
  obtain ⟨u, hu⟩ := hM n t ht ht'
  unfold OMA.S_oeis_a273108.a
  refine ⟨(Set.ncard_pos (fin n)).2 ⟨(t.1, t.2.1, t.2.2, u), hu⟩,
    fun e => h.2.elim (fun h => ?_) (fun h => ?_)⟩
  · obtain ⟨t, ht, s, hs, hts, ht', hs'⟩ := (inv n L nd).2 h
    obtain ⟨u, hu⟩ := hM n t ht ht'
    obtain ⟨v, hv⟩ := hM n s hs hs'
    have := (Set.one_lt_ncard (fin n)).2 ⟨(t.1, t.2.1, t.2.2, u), hu, (s.1, s.2.1, s.2.2, v), hv,
      fun e => hts (by simp only [Prod.mk.injEq] at e; exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2.1))⟩
    omega
  · obtain ⟨⟨k, m⟩, hp, rfl⟩ | h := hF _ _ n _ h
    · simp only [List.mem_product, List.mem_range] at hp
      exact .inr ⟨k, m, by simpa using hp.2, rfl⟩
    · simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
      left
      rcases h with ((rfl | rfl) | rfl) | rfl <;> decide
