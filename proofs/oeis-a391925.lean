import OMAStatements.S_oeis_a391925

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a391925

private lemma product_zero (n : ℕ) : product n 0 = 0 := by
  simp [product]

private lemma product_bit (n : ℕ) (b : Bool) (q : ℕ) :
    product n (Nat.bit b q) = (if b then n else 0) ^^^ (2 * product n q) := by
  unfold product
  rw [Nat.binaryRec_eq]
  simp

-- Equality is determined by the low bit and the quotient by two.
private lemma xor_two_mul_eq_iff (u v c d : ℕ) :
    u ^^^ (2 * v) = 2 * c + d ↔ u % 2 = d % 2 ∧ (u / 2) ^^^ v = c + d / 2 := by
  have hm := Nat.xor_mod_two_eq (m := u) (n := 2*v)
  have hd : (u ^^^ (2*v)) / 2 = u / 2 ^^^ v := by simp [Nat.xor_div_two]
  omega

private abbrev State := Option (ℕ × ℕ)

private def step (n a : ℕ) (b : Bool) : State → State
  | none => none
  | some (mask, carry) =>
    let m' := (if b then n else 0) ^^^ mask
    let c' := (if b then a else 0) + carry
    if m' % 2 = c' % 2 then some (m' / 2, c' / 2) else none

private def accept : State → Bool
  | none => false
  | some (mask, carry) => decide (mask = carry)

private def eval (n a : ℕ) : State → ℕ → Prop
  | none, _ => False
  | some (mask, carry), i => product n i ^^^ mask = a * i + carry

private lemma eval_zero (n a : ℕ) (s : State) :
    eval n a s 0 ↔ accept s = true := by
  cases s with
  | none => simp [eval, accept]
  | some mc =>
    rcases mc with ⟨m, c⟩
    simp [eval, accept, product_zero]

private lemma eval_bit (n a : ℕ) (s : State) (b : Bool) (q : ℕ) :
    eval n a s (Nat.bit b q) ↔ eval n a (step n a b s) q := by
  cases s with
  | none => simp [eval, step]
  | some mc =>
    rcases mc with ⟨m, c⟩
    simp only [eval, step, product_bit]
    have hlhs : ((if b then n else 0) ^^^ (2 * product n q)) ^^^ m =
        ((if b then n else 0) ^^^ m) ^^^ (2 * product n q) := by
      rw [Nat.xor_assoc, Nat.xor_comm (2 * product n q) m, ← Nat.xor_assoc]
    have hrhs : a * Nat.bit b q + c = 2 * (a * q) + ((if b then a else 0) + c) := by
      cases b
      · simp [Nat.mul_left_comm]
      · simp [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]
    rw [hlhs, hrhs, xor_two_mul_eq_iff]
    set m' := (if b then n else 0) ^^^ m
    set c' := (if b then a else 0) + c
    by_cases h : m' % 2 = c' % 2
    · simp [h, Nat.xor_comm]
    · simp [h]

private lemma equiv_of_bisim (n₁ a₁ n₂ a₂ : ℕ) (R : List (State × State))
    (h0 : (some (0, 0), some (0, 0)) ∈ R)
    (hall : ∀ p ∈ R, accept p.1 = accept p.2 ∧
      (step n₁ a₁ false p.1, step n₂ a₂ false p.2) ∈ R ∧
      (step n₁ a₁ true p.1, step n₂ a₂ true p.2) ∈ R)
    (i : ℕ) :
    product n₁ i = a₁ * i ↔ product n₂ i = a₂ * i := by
  have hmain : ∀ k : ℕ, ∀ p ∈ R, eval n₁ a₁ p.1 k ↔ eval n₂ a₂ p.2 k := by
    intro k
    refine Nat.binaryRec (motive := fun k => ∀ p ∈ R, eval n₁ a₁ p.1 k ↔ eval n₂ a₂ p.2 k) ?_ ?_ k
    · intro p hp
      rw [eval_zero, eval_zero, (hall p hp).1]
    · intro b q ih p hp
      rw [eval_bit, eval_bit]
      cases b
      · exact ih _ (hall p hp).2.1
      · exact ih _ (hall p hp).2.2
  have hi := hmain i _ h0
  simpa [eval] using hi

-- Generate a finite relation by following bit transitions from the common start.
private abbrev Pair := State × State
private def start : Pair := (some (0, 0), some (0, 0))

private def reachable (n a m c : ℕ) : ℕ → List Pair → List Pair
  | 0, ps => ps
  | k + 1, ps =>
    let next (b : Bool) (p : Pair) := (step n a b p.1, step m c b p.2)
    reachable n a m c k ((ps ++ ps.map (next false) ++ ps.map (next true)).eraseDups)

end OMA.S_oeis_a391925

open OMA.S_oeis_a391925 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a391925.main := by
  intro i
  refine ⟨equiv_of_bisim _ _ _ _ (reachable 11 7 13 5 11 [start]) ?_ ?_ i,
    equiv_of_bisim _ _ _ _ (reachable 25 9 19 15 11 [start]) ?_ ?_ i,
    equiv_of_bisim _ _ _ _ (reachable 29 13 23 19 11 [start]) ?_ ?_ i,
    equiv_of_bisim _ _ _ _ (reachable 23 15 29 21 11 [start]) ?_ ?_ i,
    equiv_of_bisim _ _ _ _ (reachable 49 17 61 21 11 [start]) ?_ ?_ i⟩ <;> decide +kernel
