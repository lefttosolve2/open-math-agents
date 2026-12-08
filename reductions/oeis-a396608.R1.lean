import OMAStatements.S_oeis_a396608
import Mathlib

-- Reduction oeis-a396608.R1 of A396608: Lexicographically earliest sequence of distinct positive integers whose binary values, when written on a square spiral, one bit pe
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` constructs the greedy sequence, and the conjecture is reduced to its surjectivity, split at 10.

* Spiral geometry. One step along the spiral never decreases the Chebyshev norm `max |x| |y|`
  (`norm_step`), and the spiral reaches `(m + 1, m)` at index `(2m + 1)^2` (`position_odd_sq`, by
  following the four sides of each ring). Diagonally adjacent cells have Chebyshev norms within 1,
  so far enough along the spiral no cell is diagonally adjacent to any cell of index at most `s`
  (`far`).
* Existence. Suppose the written 1-cells together with the cell of the next leading bit have no
  diagonal pair. Then a large power of two `2^k` is eligible (`exists_eligible`): its only 1-bit is
  that leading cell, and its provisional cell `start + k + 1` lies two rings beyond every earlier
  cell. The invariant holds after the first term `1` (`inv_one`), and every eligible choice
  preserves it (`inv_succ`). `Eligible a n v` only reads `a` below `n` (`eligible_congr`). So the
  prefixes defined by `sInf` build a sequence with `a 0 = 1` that is least-eligible at every step.
* Surjectivity is split at 10. `H1`: every `v` in `[1, 10]` occurs; the greedy sequence
  `1, 8, 16, 2, 3, 10, 4, 5, 6, 128, 32, 256, 17, 9, 18, 7, …` contains them by index 15. `H2`: every
  `v > 10` occurs, which is the open conjecture of the entry. Both quantify over every greedy
  sequence; it is unique, since each term is the least eligible value.
-/

namespace OMA.R_oeis_a396608_R1

open OMA.S_oeis_a396608

/-- The finite range of the conjecture: every value in `[1, 10]` occurs in the greedy sequence. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 0 < v → v ≤ 10 → ∃ n : ℕ, a n = v

/-- The open tail of the conjecture: every value above 10 occurs in the greedy sequence. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ v : ℕ, 10 < v → ∃ n : ℕ, a n = v

theorem position_succ (n : ℕ) :
    position (n + 1) = nextPosition (position n).1 (position n).2 := rfl

/-- One step along the spiral never decreases the Chebyshev norm. -/
theorem norm_step (x y : ℤ) :
    max x.natAbs y.natAbs ≤
      max (nextPosition x y).1.natAbs (nextPosition x y).2.natAbs := by
  unfold nextPosition
  split_ifs <;> simp only <;> omega

theorem norm_mono {i j : ℕ} (h : i ≤ j) :
    max (position i).1.natAbs (position i).2.natAbs ≤
      max (position j).1.natAbs (position j).2.natAbs := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [position_succ]; exact norm_step _ _)

theorem leg_down (m : ℕ) (r : ℤ) (hr : 0 ≤ r) (hm : position m = (r + 1, r)) :
    ∀ j : ℕ, (j : ℤ) ≤ 2 * r + 1 → position (m + j) = (r + 1, r - j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hm
  | succ j ih =>
    intro hj
    rw [← add_assoc, position_succ, ih (by omega)]
    show nextPosition (r + 1) (r - j) = _
    unfold nextPosition
    rw [if_pos (by omega)]
    push_cast
    ring_nf

theorem leg_left (m : ℕ) (r : ℤ) (hr : 0 ≤ r) (hm : position m = (r + 1, -(r + 1))) :
    ∀ j : ℕ, (j : ℤ) ≤ 2 * r + 2 → position (m + j) = (r + 1 - j, -(r + 1)) := by
  intro j
  induction j with
  | zero => intro _; simpa using hm
  | succ j ih =>
    intro hj
    rw [← add_assoc, position_succ, ih (by omega)]
    show nextPosition (r + 1 - j) (-(r + 1)) = _
    unfold nextPosition
    rw [if_neg (by omega), if_pos (by omega)]
    push_cast
    ring_nf

theorem leg_up (m : ℕ) (r : ℤ) (hr : 0 ≤ r) (hm : position m = (-(r + 1), -(r + 1))) :
    ∀ j : ℕ, (j : ℤ) ≤ 2 * r + 2 → position (m + j) = (-(r + 1), -(r + 1) + j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hm
  | succ j ih =>
    intro hj
    rw [← add_assoc, position_succ, ih (by omega)]
    show nextPosition (-(r + 1)) (-(r + 1) + j) = _
    unfold nextPosition
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    push_cast
    ring_nf

theorem leg_right (m : ℕ) (r : ℤ) (hr : 0 ≤ r) (hm : position m = (-(r + 1), r + 1)) :
    ∀ j : ℕ, (j : ℤ) ≤ 2 * r + 3 → position (m + j) = (-(r + 1) + j, r + 1) := by
  intro j
  induction j with
  | zero => intro _; simpa using hm
  | succ j ih =>
    intro hj
    rw [← add_assoc, position_succ, ih (by omega)]
    show nextPosition (-(r + 1) + j) (r + 1) = _
    unfold nextPosition
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    push_cast
    ring_nf

/-- The spiral reaches `(m + 1, m)` at index `(2m + 1)^2`. -/
theorem position_odd_sq (m : ℕ) : position ((2 * m + 1) ^ 2) = ((m : ℤ) + 1, (m : ℤ)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : (0 : ℤ) ≤ m := by positivity
    have h1 := leg_down _ (m : ℤ) h0 ih (2 * m + 1) (by push_cast; omega)
    have h1' : position ((2 * m + 1) ^ 2 + (2 * m + 1)) = ((m : ℤ) + 1, -((m : ℤ) + 1)) := by
      rw [h1]; push_cast; ring_nf
    have h2 := leg_left _ (m : ℤ) h0 h1' (2 * m + 2) (by push_cast; omega)
    have h2' : position ((2 * m + 1) ^ 2 + (2 * m + 1) + (2 * m + 2)) =
        (-((m : ℤ) + 1), -((m : ℤ) + 1)) := by
      rw [h2]; push_cast; ring_nf
    have h3 := leg_up _ (m : ℤ) h0 h2' (2 * m + 2) (by push_cast; omega)
    have h3' : position ((2 * m + 1) ^ 2 + (2 * m + 1) + (2 * m + 2) + (2 * m + 2)) =
        (-((m : ℤ) + 1), (m : ℤ) + 1) := by
      rw [h3]; push_cast; ring_nf
    have h4 := leg_right _ (m : ℤ) h0 h3' (2 * m + 3) (by push_cast; omega)
    have e : (2 * (m + 1) + 1) ^ 2 =
        (2 * m + 1) ^ 2 + (2 * m + 1) + (2 * m + 2) + (2 * m + 2) + (2 * m + 3) := by ring
    rw [e, h4]
    push_cast
    ring_nf

theorem norm_large (m j : ℕ) (h : (2 * m + 1) ^ 2 ≤ j) :
    m + 1 ≤ max (position j).1.natAbs (position j).2.natAbs := by
  have hm := norm_mono h
  rw [position_odd_sq] at hm
  simp only at hm
  omega

/-- Far enough along the spiral, no cell is diagonally adjacent to a cell of index at most `s`. -/
theorem far (s : ℕ) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ i, i ≤ s →
    ¬ DiagonallyAdjacent (position i) (position (s + k + 1)) ∧
      ¬ DiagonallyAdjacent (position (s + k + 1)) (position i) := by
  refine ⟨(2 * (max (position s).1.natAbs (position s).2.natAbs + 1) + 1) ^ 2, ?_⟩
  intro k hk i hi
  have h1 := norm_mono hi
  have h2 := norm_large (max (position s).1.natAbs (position s).2.natAbs + 1) (s + k + 1)
    (by omega)
  constructor
  · intro hd
    obtain ⟨hx, hy⟩ := hd
    omega
  · intro hd
    obtain ⟨hx, hy⟩ := hd
    omega


theorem bitLength_two_pow (k : ℕ) : bitLength (2 ^ k) = k + 1 := by
  unfold bitLength
  rw [Nat.log2_two_pow]

/-- The only 1-bit of `2^k` is its leading bit. -/
theorem oneAt_two_pow {s k i : ℕ} (h : OneAt s (2 ^ k) i) : i = s := by
  obtain ⟨k', hk', rfl, hb⟩ := h
  rw [bitLength_two_pow] at hk' hb
  rw [Nat.testBit_two_pow] at hb
  have : k = k + 1 - 1 - k' := by simpa using hb
  omega

theorem oneAt_lt {s v i : ℕ} (h : OneAt s v i) : i < s + bitLength v := by
  obtain ⟨k', hk', rfl, -⟩ := h
  omega

theorem bitOffset_mono (a : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : bitOffset a m ≤ bitOffset a n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem bitOffset_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, a j = b j) :
    ∀ m, m ≤ n → bitOffset a m = bitOffset b m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    show bitOffset a m + bitLength (a m) = bitOffset b m + bitLength (b m)
    rw [ih (by omega), h m (by omega)]

/-- `Eligible a n v` only reads `a` below `n`. -/
theorem eligible_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, a j = b j)
    (he : Eligible a n v) : Eligible b n v := by
  have hoff := bitOffset_congr h
  simp only [Eligible, Set.mem_ofPred_eq] at he ⊢
  obtain ⟨hv, hd, hdiag⟩ := he
  have conv : ∀ i, ((∃ j, j < n ∧ OneAt (bitOffset b j) (b j) i) ∨ OneAt (bitOffset b n) v i ∨
      i = bitOffset b n + bitLength v) →
      ((∃ j, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨ OneAt (bitOffset a n) v i ∨
      i = bitOffset a n + bitLength v) := by
    rw [hoff n le_rfl]
    rintro i (⟨j, hj, hi⟩ | hi | hi)
    · refine Or.inl ⟨j, hj, ?_⟩
      rw [hoff j hj.le, h j hj]
      exact hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  refine ⟨hv, fun j hj => by rw [← h j hj]; exact hd j hj, ?_⟩
  intro i hi i' hi'
  exact hdiag i (conv i hi) i' (conv i' hi')

/-- If the written 1-cells and the cell of the next leading bit have no diagonal pair, then a
large power of two is eligible: its only new 1-cell lies two rings further out. -/
theorem exists_eligible (b : ℕ → ℕ) (n : ℕ)
    (hinv : ∀ i i', ((∃ j, j < n ∧ OneAt (bitOffset b j) (b j) i) ∨ i = bitOffset b n) →
      ((∃ j, j < n ∧ OneAt (bitOffset b j) (b j) i') ∨ i' = bitOffset b n) →
      ¬ DiagonallyAdjacent (position i) (position i')) :
    ∃ v, Eligible b n v := by
  obtain ⟨k₀, hk₀⟩ := far (bitOffset b n)
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ j ∈ Finset.range n, b j := ⟨_, rfl⟩
  refine ⟨2 ^ (k₀ + M), ?_⟩
  have hbig : ∀ j < n, b j < 2 ^ (k₀ + M) := by
    intro j hj
    have h1 : b j ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) (Finset.mem_range.mpr hj)
    have h2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h3 : 2 ^ M ≤ 2 ^ (k₀ + M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hold : ∀ i, (∃ j, j < n ∧ OneAt (bitOffset b j) (b j) i) → i < bitOffset b n := by
    rintro i ⟨j, hj, hi⟩
    have h1 := oneAt_lt hi
    have h2 : bitOffset b (j + 1) ≤ bitOffset b n := bitOffset_mono b (by omega)
    have h3 : bitOffset b (j + 1) = bitOffset b j + bitLength (b j) := rfl
    omega
  simp only [Eligible, Set.mem_ofPred_eq]
  refine ⟨by positivity, fun j hj => (hbig j hj).ne, ?_⟩
  rw [bitLength_two_pow]
  -- every 1-cell is an old one, the start, or the new provisional cell
  have cls : ∀ i, ((∃ j, j < n ∧ OneAt (bitOffset b j) (b j) i) ∨
      OneAt (bitOffset b n) (2 ^ (k₀ + M)) i ∨ i = bitOffset b n + (k₀ + M + 1)) →
      (((∃ j, j < n ∧ OneAt (bitOffset b j) (b j) i) ∨ i = bitOffset b n) ∧ i ≤ bitOffset b n) ∨
        i = bitOffset b n + (k₀ + M) + 1 := by
    rintro i (hi | hi | hi)
    · exact Or.inl ⟨Or.inl hi, (hold i hi).le⟩
    · have := oneAt_two_pow hi
      exact Or.inl ⟨Or.inr this, this.le⟩
    · exact Or.inr (by omega)
  have hself : ∀ p : ℤ × ℤ, ¬ DiagonallyAdjacent p p := by
    intro p hp
    obtain ⟨h1, -⟩ := hp
    simp at h1
  intro i hi i' hi'
  rcases cls i hi with ⟨hi1, hi2⟩ | rfl <;> rcases cls i' hi' with ⟨hi1', hi2'⟩ | rfl
  · exact hinv i i' hi1 hi1'
  · exact (hk₀ (k₀ + M) (by omega) i hi2).1
  · exact (hk₀ (k₀ + M) (by omega) i' hi2').2
  · exact hself _

/-- The written 1-cells after step `n` and the next leading cell form a diagonal-free set. -/
theorem inv_succ (b : ℕ → ℕ) (n : ℕ) (h : Eligible b n (b n)) :
    ∀ i i', ((∃ j, j < n + 1 ∧ OneAt (bitOffset b j) (b j) i) ∨ i = bitOffset b (n + 1)) →
      ((∃ j, j < n + 1 ∧ OneAt (bitOffset b j) (b j) i') ∨ i' = bitOffset b (n + 1)) →
      ¬ DiagonallyAdjacent (position i) (position i') := by
  simp only [Eligible, Set.mem_ofPred_eq] at h
  obtain ⟨-, -, h⟩ := h
  have conv : ∀ i, ((∃ j, j < n + 1 ∧ OneAt (bitOffset b j) (b j) i) ∨
      i = bitOffset b (n + 1)) →
      (∃ j, j < n ∧ OneAt (bitOffset b j) (b j) i) ∨ OneAt (bitOffset b n) (b n) i ∨
        i = bitOffset b n + bitLength (b n) := by
    rintro i (⟨j, hj, hi⟩ | rfl)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inl ⟨j, hj, hi⟩
      · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr rfl)
  intro i i' hi hi'
  exact h i (conv i hi) i' (conv i' hi')

/-- The base case: after the first term `1`, the cells `0` and `1` are not diagonal. -/
theorem inv_one (b : ℕ → ℕ) (hb : b 0 = 1) :
    ∀ i i', ((∃ j, j < 1 ∧ OneAt (bitOffset b j) (b j) i) ∨ i = bitOffset b 1) →
      ((∃ j, j < 1 ∧ OneAt (bitOffset b j) (b j) i') ∨ i' = bitOffset b 1) →
      ¬ DiagonallyAdjacent (position i) (position i') := by
  have h1 : bitOffset b 1 = 1 := by
    show 0 + bitLength (b 0) = 1
    rw [hb]
    rfl
  have cls : ∀ i, ((∃ j, j < 1 ∧ OneAt (bitOffset b j) (b j) i) ∨ i = bitOffset b 1) →
      i = 0 ∨ i = 1 := by
    rintro i (⟨j, hj, hi⟩ | rfl)
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [hb, show (1 : ℕ) = 2 ^ 0 by norm_num] at hi
      exact Or.inl (oneAt_two_pow hi)
    · exact Or.inr h1
  have p0 : position 0 = (0, 0) := rfl
  have p1 : position 1 = (1, 0) := rfl
  intro i i' hi hi' hd
  obtain ⟨-, hy⟩ := hd
  rcases cls i hi with rfl | rfl <;> rcases cls i' hi' with rfl | rfl <;>
    simp [p0, p1] at hy

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396608.main := by
  intro h1 h2
  -- the prefixes of the greedy sequence
  obtain ⟨pre, hpre0, hpreS⟩ : ∃ pre : ℕ → List ℕ, pre 0 = [1] ∧ ∀ m, pre (m + 1) =
      pre m ++ [sInf {v : ℕ | Eligible (fun j => (pre m).getD j 0) (m + 1) v}] :=
    ⟨fun n => Nat.rec (motive := fun _ => List ℕ) [1]
      (fun m l => l ++ [sInf {v : ℕ | Eligible (fun j => l.getD j 0) (m + 1) v}]) n,
      rfl, fun _ => rfl⟩
  have hlen : ∀ m, (pre m).length = m + 1 := by
    intro m
    induction m with
    | zero => rw [hpre0]; rfl
    | succ m ih => rw [hpreS, List.length_append, ih]; rfl
  -- prefix stability
  have hstab : ∀ j m, j ≤ m → (pre m).getD j 0 = (pre j).getD j 0 := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => rfl
    | succ m hjm ih =>
      rw [hpreS, List.getD_append _ _ _ _ (by rw [hlen]; omega), ih]
  have hlast : ∀ m, (pre (m + 1)).getD (m + 1) 0 =
      sInf {v : ℕ | Eligible (fun j => (pre m).getD j 0) (m + 1) v} := by
    intro m
    rw [hpreS, List.getD_append_right _ _ _ _ (by rw [hlen])]
    simp [hlen]
  -- the greedy sequence
  have ha0 : (fun j => (pre j).getD j 0) 0 = 1 := by
    show (pre 0).getD 0 0 = 1
    rw [hpre0]
    rfl
  -- agreement of `a` with the prefix function below `m + 1`
  have agree : ∀ m, ∀ j < m + 1,
      (fun j => (pre j).getD j 0) j = (fun j => (pre m).getD j 0) j :=
    fun m j hj => (hstab j m (by omega)).symm
  have greedy : ∀ m, IsLeast {v : ℕ | Eligible (fun j => (pre j).getD j 0) (m + 1) v}
      ((pre (m + 1)).getD (m + 1) 0) := by
    intro m
    induction m with
    | zero =>
      have hne : ({v : ℕ | Eligible (fun j => (pre 0).getD j 0) (0 + 1) v} : Set ℕ).Nonempty :=
        exists_eligible _ _ (inv_one _ (by show (pre 0).getD 0 0 = 1; rw [hpre0]; rfl))
      rw [hlast]
      refine ⟨eligible_congr (fun j hj => (agree 0 j hj).symm) (Nat.sInf_mem hne), ?_⟩
      intro v hv
      exact Nat.sInf_le (eligible_congr (agree 0) hv)
    | succ m ih =>
      have hprev : Eligible (fun j => (pre (m + 1)).getD j 0) (m + 1)
          ((fun j => (pre (m + 1)).getD j 0) (m + 1)) :=
        eligible_congr (fun j hj => agree (m + 1) j (by omega)) ih.1
      have hne : ({v : ℕ | Eligible (fun j => (pre (m + 1)).getD j 0) (m + 1 + 1) v} :
          Set ℕ).Nonempty :=
        exists_eligible _ _ (inv_succ _ _ hprev)
      rw [hlast]
      refine ⟨eligible_congr (fun j hj => (agree (m + 1) j hj).symm) (Nat.sInf_mem hne), ?_⟩
      intro v hv
      exact Nat.sInf_le (eligible_congr (agree (m + 1)) hv)
  have hgreedy : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible (fun j => (pre j).getD j 0) n v}
      ((fun j => (pre j).getD j 0) n) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact greedy m
  refine ⟨fun j => (pre j).getD j 0, ha0, hgreedy, ?_⟩
  intro v hv
  rcases Nat.lt_or_ge 10 v with hv' | hv'
  · exact h2 (fun j => (pre j).getD j 0) ha0 hgreedy v hv'
  · exact h1 (fun j => (pre j).getD j 0) ha0 hgreedy v hv hv'

end OMA.R_oeis_a396608_R1
