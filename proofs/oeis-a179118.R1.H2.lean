import OMAReductions.R_oeis_a179118_R1

-- Step oeis-a179118.R1.H2: hypothesis H2 of reduction oeis-a179118.R1
-- Credit: @manolosake
-- H2 := hasHeight 34266 245897

open OMA.S_oeis_a179118

-- Separate the proof of iteration from evaluation on the large initial integer.
private theorem iter_add (a b x : Nat) :
    repeatCollatz (a + b) x = repeatCollatz a (repeatCollatz b x) := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih => exact ih (collatzStep x)

private def step (x : Nat) : Nat :=
  bif Nat.beq (Nat.land x 1) 0 then Nat.shiftRight x 1 else Nat.succ (Nat.mul 3 x)

private theorem step_eq (x : Nat) : step x = repeatCollatz 1 x := by
  change (bif Nat.beq (x &&& 1) 0 then x >>> 1 else 3 * x + 1) = collatzStep x
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  unfold collatzStep
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl

private def block (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) step (fun _ f x => f (f x)) k

private theorem block_eq (k x : Nat) : block k x = repeatCollatz (2 ^ k) x := by
  induction k generalizing x with
  | zero => exact step_eq x
  | succ k ih =>
    change block k (block k x) = _
    rw [ih, ih, Nat.pow_succ, Nat.mul_two, iter_add]

-- Every 128 steps, force the intermediate numeral before the next block.
-- The evaluator thus needs only a bounded block and logarithmic nesting
-- between blocks, even for orbits with hundreds of thousands of steps.
private def jump (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (block 7)
    (fun _ f x => Nat.casesOn (motive := fun _ => Nat) (f x) (f 0) (fun y => f (y+1))) k

private theorem jump_eq (k x : Nat) : jump k x = repeatCollatz (2 ^ (7 + k)) x := by
  induction k generalizing x with
  | zero => exact block_eq 7 x
  | succ k ih =>
    have comp : jump (k+1) x = jump k (jump k x) := by
      change Nat.casesOn (motive := fun _ => Nat) (jump k x) (jump k 0)
        (fun y => jump k (y+1)) = _
      cases jump k x <;> rfl
    rw [comp, ih, ih, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_two, iter_add]

private theorem cycle (k : Nat) :
    repeatCollatz k 1 = 1 ∨ repeatCollatz k 1 = 2 ∨ repeatCollatz k 1 = 4 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Nat.add_comm, iter_add]
    rcases ih with h | h | h
    · rw [h]; exact Or.inr (Or.inr rfl)
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (Or.inl rfl)

private theorem first_hit (x t : Nat) (h : repeatCollatz t x = 16) :
    repeatCollatz (4+t) x = 1 ∧ ∀ i < 4+t, repeatCollatz i x ≠ 1 := by
  constructor
  · rw [iter_add, h]; rfl
  intro i hi hit
  by_cases before : i ≤ t
  · have he := iter_add (t-i) i x
    rw [Nat.sub_add_cancel before, hit, h] at he
    have hc := cycle (t-i)
    omega
  · have he := iter_add (i-t) t x
    rw [Nat.sub_add_cancel (by omega), hit, h] at he
    have small : i-t = 1 ∨ i-t = 2 ∨ i-t = 3 := by omega
    rcases small with e | e | e <;> rw [e] at he <;> revert he <;> decide

private theorem at_sixteen (x : Nat)
    (h : jump 10 (jump 9 (jump 8 (jump 7 (jump 0 (block 2 (step x)))))) = 16) :
    repeatCollatz 245893 x = 16 := by
  simp only [jump_eq, block_eq, step_eq, ← iter_add] at h
  exact h

-- At time 245893 the orbit is at 16, outside the 1, 4, 2 cycle.
-- The remaining four steps are 16, 8, 4, 2, 1.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a179118_R1.H2 := by
  apply first_hit (2 ^ 34266 + 1) 245893
  apply at_sixteen
  decide +kernel
