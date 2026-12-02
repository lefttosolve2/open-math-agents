import OMAReductions.R_oeis_a393028_R1

-- Credit: @kez999

-- A bit records the existence of a representation. The second mask records hits from two different final squares.
namespace A393028Bits

def hits (rows : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 =>
    let previous := hits rows i
    let next := rows i
    (previous.1 ||| next, previous.2 ||| (previous.1 &&& next))

theorem hits_spec (rows : ℕ → ℕ) (count n : ℕ) :
    ((hits rows count).1.testBit n = true → ∃ i < count, (rows i).testBit n = true) ∧
    ((hits rows count).2.testBit n = true →
      ∃ i j, i < j ∧ j < count ∧ (rows i).testBit n = true ∧ (rows j).testBit n = true) := by
  induction count with
  | zero => simp [hits]
  | succ k ih =>
    simp only [hits, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (old | new)
      · obtain ⟨i, hi, bit⟩ := ih.1 old
        exact ⟨i, by omega, bit⟩
      · exact ⟨k, by omega, new⟩
    · rintro (old | ⟨one, new⟩)
      · obtain ⟨i, j, hij, hj, bi, bj⟩ := ih.2 old
        exact ⟨i, j, hij, by omega, bi, bj⟩
      · obtain ⟨i, hi, bit⟩ := ih.1 one
        exact ⟨i, k, hi, by omega, bit, new⟩

theorem of_shift {bits offset n : ℕ} (h : (bits <<< offset).testBit n = true) :
    offset ≤ n ∧ bits.testBit (n - offset) = true := by
  simpa [Nat.testBit_shiftLeft] using h

def intervalBits (lo hi : ℕ) : ℕ := ((1 <<< (hi-lo)) - 1) <<< lo

theorem intervalBit {lo hi n : ℕ} (hl : lo ≤ n) (hh : n < hi) :
    (intervalBits lo hi).testBit n = true := by
  rw [intervalBits, Nat.testBit_shiftLeft]
  simp [Nat.shiftLeft_eq, hl, show n-lo < hi-lo by omega]

theorem covered {bits lo hi : ℕ} (h : bits &&& intervalBits lo hi = intervalBits lo hi)
    {n : ℕ} (hl : lo ≤ n) (hh : n < hi) : bits.testBit n = true := by
  have hn := congrArg (fun k : ℕ => k.testBit n) h
  simpa [Nat.testBit_and, intervalBit hl hh] using hn

end A393028Bits

-- Before appending a square, the bases start at two and the exponents are at least three.
namespace A393028Prefix

open OMA.S_oeis_a393028

abbrev Pairs := List (ℕ × ℕ)

structure Good (base exponent value : ℕ) (l : Pairs) : Prop where
  bounds : ∀ p ∈ l, 2 ≤ p.1 ∧ p.1 ≤ base ∧ exponent ≤ p.2
  ordered : l.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)
  sum_eq : (l.map fun p => p.1 ^ p.2).sum = value

theorem empty_good (b e : ℕ) : Good b e 0 [] := by
  constructor <;> simp

theorem weaken {b e b' e' n : ℕ} {l : Pairs} (h : Good b e n l)
    (hb : b ≤ b') (he : e' ≤ e) : Good b' e' n l := by
  refine ⟨?_, h.ordered, h.sum_eq⟩
  intro p hp
  obtain ⟨lo, hi, exp⟩ := h.bounds p hp
  exact ⟨lo, hi.trans hb, he.trans exp⟩

theorem append_power {b e n : ℕ} {l : Pairs} (hb : 2 ≤ b)
    (h : Good (b - 1) (e + 1) n l) :
    Good b e (n + b ^ e) (l ++ [(b,e)]) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, c, d⟩ := h.bounds p hp
      exact ⟨a, by omega, by omega⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨hb, le_rfl, le_rfl⟩
  · apply List.pairwise_append.mpr
    refine ⟨h.ordered, by simp, ?_⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨_, c, d⟩ := h.bounds p hp
    exact ⟨by dsimp; omega, by dsimp; omega⟩
  · simp [h.sum_eq]

theorem as_rep {b n : ℕ} {l : Pairs} (hn : l ≠ []) (h : Good b 2 n l) :
    IsRep n l := by
  refine ⟨hn, ?_, h.ordered, h.sum_eq, ?_⟩
  · intro p hp
    obtain ⟨lo, _, exp⟩ := h.bounds p hp
    exact ⟨by omega, exp⟩
  · cases l with
    | nil => contradiction
    | cons p tail =>
      have lo := (h.bounds p (by simp)).1
      simp [show p.1 ≠ 1 by omega]

theorem square_witness {b n : ℕ} {l : Pairs} (hb : 2 ≤ b)
    (h : Good (b - 1) 3 n l) :
    IsRep (n + b ^ 2) (l ++ [(b,2)]) := by
  exact as_rep (by simp) (append_power hb h)

theorem prepend_one {n : ℕ} {p : ℕ × ℕ} {tail : Pairs} (h : IsRep n (p :: tail))
    (hp : ∀ q ∈ p :: tail, 2 ≤ q.1) :
    IsRep (n + 1) ((1,p.2+1) :: p :: tail) := by
  obtain ⟨_, bound, order, eqn, _⟩ := h
  refine ⟨by simp, ?_, ?_, ?_, by simp⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hm
    · have := (bound p (by simp)).2
      exact ⟨le_rfl, by dsimp; omega⟩
    · exact bound q hm
  · apply List.pairwise_cons.mpr
    refine ⟨?_, order⟩
    intro q hq
    refine ⟨lt_of_lt_of_le (by decide : 1 < 2) (hp q hq), ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Nat.lt_succ_self _
    · exact ((List.pairwise_cons.mp order).1 q hq).2.trans (Nat.lt_succ_self _)
  · simpa only [List.map_cons, List.sum_cons, one_pow] using (congrArg (1 + ·) eqn).trans (Nat.add_comm 1 n)

end A393028Prefix

-- For each base and exponent threshold, keep the attainable sums in a bitset. A left shift appends a power to the sum.
namespace A393028Prefix

def Sound (b e mask : ℕ) : Prop :=
  ∀ n, mask.testBit n = true → ∃ l, Good b e n l

theorem one_sound (b e : ℕ) : Sound b e 1 := by
  intro n hn
  obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn
  exact ⟨[], empty_good _ _⟩

theorem sound_weaken {b e b' e' mask : ℕ} (h : Sound b e mask)
    (hb : b ≤ b') (he : e' ≤ e) : Sound b' e' mask := by
  intro n hn
  obtain ⟨l, hl⟩ := h n hn
  exact ⟨l, weaken hl hb he⟩

def SoundRow (b : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | e, mask :: rest => Sound b e mask ∧ SoundRow b (e + 1) rest

theorem sound_head {b e : ℕ} {row : List ℕ} (h : SoundRow b e row) :
    Sound b e (row.headD 1) := by
  cases row with
  | nil => exact one_sound b e
  | cons x xs => exact h.1

def capMask (k : ℕ) := (1 <<< (k + 1)) - 1

def grow (cap b : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | e, mask :: tail =>
    let rest := grow cap b (e+1) tail
    let w := b ^ e
    let new := if w ≤ cap then ((tail.headD 1 <<< w) &&& capMask cap) else 0
    (mask ||| rest.headD 1 ||| new) :: rest

theorem grow_sound (cap b : ℕ) (hb : 2 ≤ b) (e : ℕ) (row : List ℕ)
    (h : SoundRow (b - 1) e row) : SoundRow b e (grow cap b e row) := by
  induction row generalizing e with
  | nil => trivial
  | cons mask tail ih =>
    have rest := ih (e+1) h.2
    refine ⟨?_, rest⟩
    intro n hn
    simp only [Nat.testBit_or, Bool.or_eq_true] at hn
    rcases hn with (old | upper) | fresh
    · exact sound_weaken h.1 (Nat.sub_le _ _) le_rfl n old
    · exact sound_weaken (sound_head rest) le_rfl (Nat.le_succ _) n upper
    · split at fresh
      next small =>
        rw [Nat.testBit_and, Bool.and_eq_true] at fresh
        obtain ⟨le, bit⟩ := A393028Bits.of_shift fresh.1
        obtain ⟨l, hl⟩ := sound_head h.2 _ bit
        exact ⟨_, (Nat.sub_add_cancel le) ▸ append_power hb hl⟩
      next => simp at fresh

def prefixRows (cap depth : ℕ) : ℕ → List ℕ
  | 0 => List.replicate depth 1
  | b + 1 =>
      if 2 ≤ b+1 then grow cap (b+1) 3 (prefixRows cap depth b)
      else List.replicate depth 1

theorem initial_sound (b e depth : ℕ) : SoundRow b e (List.replicate depth 1) := by
  induction depth generalizing e with
  | zero => trivial
  | succ k ih => exact ⟨one_sound _ _, ih (e+1)⟩

theorem prefix_sound (cap depth b : ℕ) : SoundRow b 3 (prefixRows cap depth b) := by
  induction b with
  | zero => exact initial_sound _ _ _
  | succ b ih =>
    simp only [prefixRows]
    split
    next hb => exact grow_sound cap (b+1) hb 3 _ ih
    next => exact initial_sound _ _ _

end A393028Prefix

-- A prefix uses bases at most twelve. A final square has larger base, and a leading one can be added with its prescribed exponent.
namespace A393028Prefix

open OMA.S_oeis_a393028

def prefixMask : ℕ := (prefixRows 65000 13 12).headD 1

theorem prefixMask_sound {b : ℕ} (hb : 13 ≤ b) : Sound (b-1) 3 prefixMask :=
  sound_weaken (sound_head (prefix_sound 65000 13 12)) (by omega) le_rfl

def squareRow (b : ℕ) : ℕ :=
  if 13 ≤ b then
    let mask := prefixMask
    (mask ||| (mask <<< 1)) <<< (b ^ 2)
  else 0

theorem squareRow_sound {b n : ℕ} (h : (squareRow b).testBit n = true) :
    ∃ l, l.getLast? = some (b, 2) ∧ IsRep n l := by
  unfold squareRow at h
  split at h
  next hb =>
    obtain ⟨hs, bit⟩ := A393028Bits.of_shift h
    rw [Nat.testBit_or, Bool.or_eq_true] at bit
    rcases bit with bit | bit
    · obtain ⟨l, hl⟩ := prefixMask_sound hb _ bit
      exact ⟨l ++ [(b,2)], by simp, (Nat.sub_add_cancel hs) ▸ square_witness (by omega) hl⟩
    · obtain ⟨hone, bit⟩ := A393028Bits.of_shift bit
      obtain ⟨l, hl⟩ := prefixMask_sound hb _ bit
      have eq : n - b^2 - 1 + b^2 + 1 = n := by omega
      have hrep := square_witness (by omega) hl
      have hall := (append_power (by omega) hl).bounds
      generalize he : l ++ [(b,2)] = w at hrep hall
      have last : w.getLast? = some (b,2) := by simp [←he]
      cases w with
      | nil => simp at last
      | cons p tail =>
        refine ⟨(1,p.2+1) :: p :: tail, ?_, eq ▸ prepend_one hrep (fun q hq => (hall q hq).1)⟩
        simpa using last
  next => simp at h

end A393028Prefix

namespace A393028Final

open OMA.S_oeis_a393028

theorem from_rows (rows : ℕ → ℕ)
    (sound : ∀ {b n : ℕ}, (rows b).testBit n = true →
      ∃ l, l.getLast? = some (b, 2) ∧ IsRep n l)
    {lo hi count : ℕ}
    (cert : (A393028Bits.hits rows count).2 &&& A393028Bits.intervalBits lo hi =
      A393028Bits.intervalBits lo hi) {n : ℕ} (hl : lo ≤ n) (hh : n < hi) : InSeq n := by
  obtain ⟨i, j, hij, _, bi, bj⟩ :=
    (A393028Bits.hits_spec rows count n).2 (A393028Bits.covered cert hl hh)
  obtain ⟨l, li, lrep⟩ := sound bi
  obtain ⟨r, rj, rrep⟩ := sound bj
  refine ⟨l, r, ?_, lrep, rrep⟩
  intro equal
  subst r
  rw [li] at rj
  have : i = j := by
    simpa using congrArg (fun x : Option (ℕ × ℕ) => (x.map Prod.fst).getD 0) rj
  omega

end A393028Final

-- The target mask covers the entire half-open interval in one checked integer equality.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem prefix_coverage :
    (A393028Bits.hits A393028Prefix.squareRow 861).2 &&&
      A393028Bits.intervalBits 1544 739602 = A393028Bits.intervalBits 1544 739602 := by
  decide

theorem OMA.solution : OMA.R_oeis_a393028_R1.H1 := by
  intro n hn hhi
  exact A393028Final.from_rows A393028Prefix.squareRow A393028Prefix.squareRow_sound
    prefix_coverage hn hhi
