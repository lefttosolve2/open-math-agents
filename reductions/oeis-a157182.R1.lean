import OMAStatements.S_oeis_a157182
import Mathlib

-- Reduction oeis-a157182.R1 of A157182: Square array such that horizontal and vertical neighbors add to a prime, read by antidiagonals, filled the greedy way using positi
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves that the greedy array never gets stuck and never repeats a value, assuming Polignac's
conjecture, and leaves only the claim that every positive integer occurs.

* Reading order. `pos` enumerates the antidiagonals: the cell `(r, c)` is
  `pos ((r + c) * (r + c + 1) / 2 + r)` (`pos_index`, `index_pos`), so `pos` is injective, and the
  up and left neighbours of `pos n` are `pos k` with `k < n` (`up_earlier`, `left_earlier`).
* Persistence. Once written, a cell keeps its value: `grid n (pos k) = a k` for `k < n`, and each
  `grid n` is bounded.
* Parity. A chosen value plus a filled neighbour is a prime, at least `3` because the value is new.
  So the parity of `a n` is that of `a 0 + r + c` at the cell `(r, c)`, and the two earlier
  neighbours of an interior cell have the same parity.
* Candidates exist. At the corner any large number works. On the borders, `p - u` works for a large
  prime `p`, where `u` is the one neighbour. Inside, with neighbours `u < l` (or `l < u`), `p - u`
  works for a large prime `p` with `p + (l - u)` prime: this is `H1` for the even gap `l - u`.
* So every chosen value is positive and differs from all earlier values, which gives injectivity
  and `0 < a n`. `H2` gives the remaining inclusion.
-/

namespace OMA.R_oeis_a157182_R1

open OMA.S_oeis_a157182

/-- Polignac's conjecture: for every even `d > 0` there are infinitely many primes `p` with
`p + d` prime. -/
def H1 : Prop := ∀ d : ℕ, 0 < d → Even d → {p : ℕ | p.Prime ∧ (p + d).Prime}.Infinite

/-- Every positive integer occurs in the array. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∃ n, a n = m

/-- One more step along the antidiagonals. -/
theorem pos_succ (n : ℕ) : pos (n + 1) = nextPos (pos n) := by
  simp only [pos, Function.iterate_succ_apply']

theorem tri_succ (t : ℕ) : (t + 1) * (t + 1 + 1) / 2 = t * (t + 1) / 2 + (t + 1) := by
  have e : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by ring
  rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- The index of the cell `pos n` is `n`. -/
theorem index_pos (n : ℕ) :
    ((pos n).1 + (pos n).2) * ((pos n).1 + (pos n).2 + 1) / 2 + (pos n).1 = n := by
  induction n with
  | zero => simp [pos]
  | succ n ih =>
    rw [pos_succ]
    rcases h : pos n with ⟨r, c⟩
    rw [h] at ih
    simp only at ih
    by_cases hc : c = 0
    · subst hc
      have hn : nextPos (r, 0) = (0, r + 1) := by simp [nextPos]
      rw [hn]
      show (0 + (r + 1)) * (0 + (r + 1) + 1) / 2 + 0 = n + 1
      rw [zero_add, add_zero, tri_succ]
      simp only [add_zero] at ih
      omega
    · simp only [nextPos, if_neg hc]
      have e : r + 1 + (c - 1) = r + c := by omega
      rw [e]
      omega

/-- The cell with index `s * (s + 1) / 2 + r` is `(r, s - r)`. -/
theorem pos_index (s : ℕ) : ∀ r, r ≤ s → pos (s * (s + 1) / 2 + r) = (r, s - r) := by
  induction s with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [pos]
  | succ s ih =>
    intro r hr
    induction r with
    | zero =>
      rw [add_zero, tri_succ, ← add_assoc, pos_succ, ih s le_rfl]
      simp [nextPos]
    | succ r ihr =>
      rw [← add_assoc, pos_succ, ihr (by omega)]
      have hne : s + 1 - r ≠ 0 := by omega
      simp only [nextPos, if_neg hne]
      ext
      · rfl
      · simp only
        omega

theorem pos_injective : Function.Injective pos := by
  intro i j h
  have hi := index_pos i
  rw [h, index_pos j] at hi
  exact hi.symm

/-- The cell above `pos n` comes earlier. -/
theorem up_earlier (n : ℕ) (h : 0 < (pos n).1) :
    ∃ k < n, pos k = ((pos n).1 - 1, (pos n).2) := by
  have hn := index_pos n
  rcases hpos : pos n with ⟨r, c⟩
  rw [hpos] at hn h
  simp only at hn h ⊢
  refine ⟨(r - 1 + c) * (r - 1 + c + 1) / 2 + (r - 1), ?_, ?_⟩
  · have hmono : (r - 1 + c) * (r - 1 + c + 1) / 2 ≤ (r + c) * (r + c + 1) / 2 := by
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul <;> omega
    omega
  · rw [pos_index (r - 1 + c) (r - 1) (by omega)]
    ext
    · rfl
    · simp only
      omega

/-- The cell to the left of `pos n` comes earlier. -/
theorem left_earlier (n : ℕ) (h : 0 < (pos n).2) :
    ∃ k < n, pos k = ((pos n).1, (pos n).2 - 1) := by
  have hn := index_pos n
  rcases hpos : pos n with ⟨r, c⟩
  rw [hpos] at hn h
  simp only at hn h ⊢
  refine ⟨(r + c - 1) * (r + c - 1 + 1) / 2 + r, ?_, ?_⟩
  · have hlt : (r + c - 1) * (r + c - 1 + 1) / 2 < (r + c) * (r + c + 1) / 2 := by
      obtain ⟨t, ht⟩ : ∃ t, r + c = t + 1 := ⟨r + c - 1, by omega⟩
      rw [ht, Nat.add_sub_cancel, tri_succ]
      omega
    omega
  · rw [pos_index (r + c - 1) r (by omega)]
    ext
    · rfl
    · simp only
      omega

/-- The array after `n + 1` cells is the array after `n` cells with `a n` written at `pos n`. -/
theorem grid_succ (n : ℕ) : grid (n + 1) = Function.update (grid n) (pos n) (a n) := by
  funext q
  by_cases hq : q = pos n
  · subst hq
    simp only [a, Function.update_self]
  · rw [Function.update_of_ne hq]
    simp only [grid, Function.update_of_ne hq]

/-- Written cells keep their values. -/
theorem grid_pos (n k : ℕ) (hk : k < n) : grid n (pos k) = a k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [grid_succ]
    by_cases hkn : k = n
    · subst hkn
      simp only [Function.update_self]
    · rw [Function.update_of_ne (pos_injective.ne hkn)]
      exact ih (by omega)

theorem grid_bound (n : ℕ) : ∃ M, ∀ q, grid n q ≤ M := by
  induction n with
  | zero => exact ⟨0, fun q => by simp [grid]⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (a n), fun q => ?_⟩
    rw [grid_succ]
    by_cases hq : q = pos n
    · subst hq
      simp
    · rw [Function.update_of_ne hq]
      exact le_max_of_le_left (hM q)

/-- If some candidate exists, the chosen value is a candidate. -/
theorem a_spec (n : ℕ) (h : Set.Nonempty {m : ℕ | 0 < m ∧ (∀ q, grid n q ≠ m) ∧
      (0 < (pos n).1 → ((grid n) ((pos n).1 - 1, (pos n).2) + m).Prime) ∧
      (0 < (pos n).2 → ((grid n) ((pos n).1, (pos n).2 - 1) + m).Prime)}) :
    0 < a n ∧ (∀ q, grid n q ≠ a n) ∧
      (0 < (pos n).1 → ((grid n) ((pos n).1 - 1, (pos n).2) + a n).Prime) ∧
      (0 < (pos n).2 → ((grid n) ((pos n).1, (pos n).2 - 1) + a n).Prime) := by
  have ha : a n = sInf {m : ℕ | 0 < m ∧ (∀ q, grid n q ≠ m) ∧
      (0 < (pos n).1 → ((grid n) ((pos n).1 - 1, (pos n).2) + m).Prime) ∧
      (0 < (pos n).2 → ((grid n) ((pos n).1, (pos n).2 - 1) + m).Prime)} := by
    simp only [a, grid, Function.update_self]
  rw [ha]
  exact Nat.sInf_mem h

/-- A candidate exists when the two earlier neighbours (if both exist) have the same parity. -/
theorem exists_cand (h1 : ∀ d : ℕ, 0 < d → Even d → {p : ℕ | p.Prime ∧ (p + d).Prime}.Infinite)
    (n : ℕ) (hpar : 0 < (pos n).1 → 0 < (pos n).2 →
      grid n ((pos n).1 - 1, (pos n).2) % 2 = grid n ((pos n).1, (pos n).2 - 1) % 2) :
    Set.Nonempty {m : ℕ | 0 < m ∧ (∀ q, grid n q ≠ m) ∧
      (0 < (pos n).1 → ((grid n) ((pos n).1 - 1, (pos n).2) + m).Prime) ∧
      (0 < (pos n).2 → ((grid n) ((pos n).1, (pos n).2 - 1) + m).Prime)} := by
  obtain ⟨M, hM⟩ := grid_bound n
  set u := grid n ((pos n).1 - 1, (pos n).2) with hu
  set l := grid n ((pos n).1, (pos n).2 - 1) with hl
  by_cases hr : 0 < (pos n).1
  · by_cases hc : 0 < (pos n).2
    · have hul := hpar hr hc
      rcases lt_trichotomy u l with hlt | heq | hgt
      · obtain ⟨p, ⟨hp, hpd⟩, hpM⟩ :=
          (h1 (l - u) (by omega) (by rw [Nat.even_iff]; omega)).exists_gt (M + u)
        refine ⟨p - u, by omega, fun q hq => ?_, fun _ => ?_, fun _ => ?_⟩
        · have := hM q
          omega
        · rwa [show u + (p - u) = p by omega]
        · rwa [show l + (p - u) = p + (l - u) by omega]
      · obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + u + 1)
        refine ⟨p - u, by omega, fun q hq => ?_, fun _ => ?_, fun _ => ?_⟩
        · have := hM q
          omega
        · rwa [show u + (p - u) = p by omega]
        · rwa [show l + (p - u) = p by omega]
      · obtain ⟨p, ⟨hp, hpd⟩, hpM⟩ :=
          (h1 (u - l) (by omega) (by rw [Nat.even_iff]; omega)).exists_gt (M + l)
        refine ⟨p - l, by omega, fun q hq => ?_, fun _ => ?_, fun _ => ?_⟩
        · have := hM q
          omega
        · rwa [show u + (p - l) = p + (u - l) by omega]
        · rwa [show l + (p - l) = p by omega]
    · obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + u + 1)
      refine ⟨p - u, by omega, fun q hq => ?_, fun _ => ?_, fun h => absurd h hc⟩
      · have := hM q
        omega
      · rwa [show u + (p - u) = p by omega]
  · by_cases hc : 0 < (pos n).2
    · obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + l + 1)
      refine ⟨p - l, by omega, fun q hq => ?_, fun h => absurd h hr, fun _ => ?_⟩
      · have := hM q
        omega
      · rwa [show l + (p - l) = p by omega]
    · refine ⟨M + 1, by omega, fun q hq => ?_, fun h => absurd h hr, fun h => absurd h hc⟩
      have := hM q
      omega

/-- A new value plus a filled neighbour value is an odd prime. -/
theorem parity_of_prime {u m : ℕ} (hu : 0 < u) (hm : 0 < m) (hne : u ≠ m)
    (hp : (u + m).Prime) : (u + m) % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact h

/-- Under Polignac's conjecture every chosen value is a new positive candidate, with the
checkerboard parity. -/
theorem key (h1 : ∀ d : ℕ, 0 < d → Even d → {p : ℕ | p.Prime ∧ (p + d).Prime}.Infinite)
    (n : ℕ) : 0 < a n ∧ (∀ q, grid n q ≠ a n) ∧
      a n % 2 = (a 0 + (pos n).1 + (pos n).2) % 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hup : 0 < (pos n).1 → 0 < grid n ((pos n).1 - 1, (pos n).2) ∧
      grid n ((pos n).1 - 1, (pos n).2) % 2 = (a 0 + (pos n).1 + (pos n).2 + 1) % 2 := by
    intro hr
    obtain ⟨k, hk, hpk⟩ := up_earlier n hr
    rw [← hpk, grid_pos n k hk]
    obtain ⟨h0, -, h2⟩ := ih k hk
    refine ⟨h0, ?_⟩
    rw [h2, hpk]
    simp only
    omega
  have hleft : 0 < (pos n).2 → 0 < grid n ((pos n).1, (pos n).2 - 1) ∧
      grid n ((pos n).1, (pos n).2 - 1) % 2 = (a 0 + (pos n).1 + (pos n).2 + 1) % 2 := by
    intro hc
    obtain ⟨k, hk, hpk⟩ := left_earlier n hc
    rw [← hpk, grid_pos n k hk]
    obtain ⟨h0, -, h2⟩ := ih k hk
    refine ⟨h0, ?_⟩
    rw [h2, hpk]
    simp only
    omega
  have hex := exists_cand h1 n (fun hr hc => by rw [(hup hr).2, (hleft hc).2])
  obtain ⟨hpos, hne, hpu, hpl⟩ := a_spec n hex
  refine ⟨hpos, hne, ?_⟩
  by_cases hr : 0 < (pos n).1
  · obtain ⟨hu0, hupar⟩ := hup hr
    have := parity_of_prime hu0 hpos (hne _) (hpu hr)
    omega
  · by_cases hc : 0 < (pos n).2
    · obtain ⟨hl0, hlpar⟩ := hleft hc
      have := parity_of_prime hl0 hpos (hne _) (hpl hc)
      omega
    · have hi := index_pos n
      have hr0 : (pos n).1 = 0 := by omega
      have hc0 : (pos n).2 = 0 := by omega
      rw [hr0, hc0] at hi
      norm_num at hi
      subst hi
      rw [hr0, hc0]
      simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157182.main := by
  intro h1 h2
  refine ⟨fun i j hij => ?_, ?_⟩
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hs := (key h1 j).2.1 (pos i)
      rw [grid_pos j i h] at hs
      exact hs hij
    · have hs := (key h1 i).2.1 (pos j)
      rw [grid_pos i j h] at hs
      exact hs hij.symm
  · ext m
    constructor
    · rintro ⟨n, rfl⟩
      exact (key h1 n).1
    · intro hm
      exact h2 m hm

end OMA.R_oeis_a157182_R1
