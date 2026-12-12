import OMAStatements.S_oeis_a288932

-- Proof idea (from the first proof): write words as blocks A = 10 and B = 1 followed by the final
-- letters 00 (blkFlat; true is A, false is B). If the block list ends with A, the mapping acts
-- blockwise: A -> A A B, B -> B and the final 00 -> A 00 (blkMu). The block lengths 2, 1 and the
-- end 2 satisfy L(mu^2) = 3 L(mu) - 2 L + 1 block by block, so the k-th image has 3 * 2^k - k - 1
-- letters, which is A123720(k+1).

namespace P1A288932

open OMA.S_oeis_a288932

def blkFlat : List Bool → List Bool
  | [] => [false, false]
  | true :: bs => true :: false :: blkFlat bs
  | false :: bs => true :: blkFlat bs

def blkMu : List Bool → List Bool
  | [] => [true]
  | true :: bs => true :: true :: false :: blkMu bs
  | false :: bs => false :: blkMu bs

theorem flat_head (bs : List Bool) : ∃ z, blkFlat (bs ++ [true]) = true :: z := by
  cases bs with
  | nil => exact ⟨_, rfl⟩
  | cons b bs =>
    cases b with
    | true => exact ⟨_, rfl⟩
    | false => exact ⟨_, rfl⟩

theorem mu_end (cs : List Bool) : ∃ bs, blkMu cs = bs ++ [true] := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨bs, hbs⟩ := ih
    cases c with
    | true =>
      refine ⟨true :: true :: false :: bs, ?_⟩
      show true :: true :: false :: blkMu cs = true :: true :: false :: (bs ++ [true])
      rw [hbs]
    | false =>
      refine ⟨false :: bs, ?_⟩
      show false :: blkMu cs = false :: (bs ++ [true])
      rw [hbs]

theorem key (bs : List Bool) :
    step (blkFlat (bs ++ [true])) = blkFlat (blkMu (bs ++ [true])) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true =>
      show step (true :: false :: blkFlat (bs ++ [true])) =
        blkFlat (true :: true :: false :: blkMu (bs ++ [true]))
      rw [show step (true :: false :: blkFlat (bs ++ [true])) =
        true :: false :: true :: false :: true :: step (blkFlat (bs ++ [true])) from rfl, ih]
      rfl
    | false =>
      obtain ⟨z, hz⟩ := flat_head bs
      show step (true :: blkFlat (bs ++ [true])) = blkFlat (false :: blkMu (bs ++ [true]))
      rw [hz, show step (true :: true :: z) = true :: step (true :: z) from rfl, ← hz, ih]
      rfl

theorem iter_flat (k : ℕ) : step^[k] [false, false] = blkFlat (blkMu^[k] []) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rcases k with _ | k
    · rfl
    · rw [Function.iterate_succ_apply']
      obtain ⟨bs, hbs⟩ := mu_end (blkMu^[k] [])
      rw [hbs, key]

theorem rec2 (bs : List Bool) : ((blkFlat (blkMu (blkMu bs))).length : ℤ) =
    3 * (blkFlat (blkMu bs)).length - 2 * (blkFlat bs).length + 1 := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [blkFlat, blkMu] <;> omega

theorem cl : ∀ k, ((blkFlat (blkMu^[k] [])).length : ℤ) = 3 * 2 ^ k - k - 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have a := cl (k + 1)
    simp only [Function.iterate_succ_apply'] at a ⊢
    rw [rec2, a, cl k]
    push_cast
    ring

end P1A288932

open OMA.S_oeis_a288932 P1A288932 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288932.main := by
  rintro (_ | k) h
  · omega
  · simp only [iter, A123720, Nat.add_sub_cancel, iter_flat, cl]
    push_cast
    ring
