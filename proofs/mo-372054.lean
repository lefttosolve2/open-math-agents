import OMAStatements.S_mo_372054

namespace OMA.X_mo_372054
open OMA.S_mo_372054

private theorem sinkWitness (b : ℕ) (source : Bool) (hb : 0 < b) :
    blockWitness b true source ↔ 2 ≤ b ∨ source = true := by
  unfold blockWitness
  constructor
  · rintro ⟨d, hd, hdb, hds, hi⟩
    rcases hds with h | h
    · left
      simp only [true_and] at hdb
      omega
    · exact Or.inr h
  · intro h
    exact ⟨b, hb, Or.inr ⟨rfl, rfl⟩, h, by omega⟩

private theorem otherWitness (b : ℕ) (source : Bool) :
    blockWitness b false source ↔ 3 ≤ b := by
  unfold blockWitness
  constructor
  · rintro ⟨d, hd, hdb, _, hi⟩
    simp only [Bool.false_eq_true, false_and, or_false] at hdb
    omega
  · intro h
    exact ⟨b - 1, by omega, Or.inl (by omega), Or.inl (by omega), by omega⟩

private theorem noOther (v : List ℕ) :
    ¬hasWitness false v ↔ ∀ a ∈ v, a ≤ 1 := by
  induction v with
  | nil => simp [hasWitness]
  | cons a v ih =>
    simp only [hasWitness, otherWitness, not_or, ih, List.forall_mem_cons]
    constructor <;> intro h <;> exact ⟨by have := h.1; omega, h.2⟩

private def good (w : List Bool) : Prop := w.IsChain (fun a b => a = true ∨ b = true)

private theorem good_true (w : List Bool) : good (true :: w) ↔ good w := by
  cases w with
  | nil => simp [good]
  | cons b w => simp [good, List.isChain_cons_cons]

private theorem good_false_true (w : List Bool) : good (false :: true :: w) ↔ good w := by
  rw [good, List.isChain_cons_cons]
  simp only [Bool.false_eq_true, false_or, true_and]
  exact good_true w

private theorem good_false_false (w : List Bool) : ¬good (false :: false :: w) := by
  simp [good, List.isChain_cons_cons]

private theorem good_reverse (w : List Bool) : good w.reverse ↔ good w := by
  rw [good, List.isChain_reverse, good]
  simp only [or_comm]

private theorem good_append_true (w : List Bool) : good (w ++ [true]) ↔ good w := by
  rw [← good_reverse, ← good_reverse w]
  simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using
    good_true w.reverse

private theorem blocks_good (w : List Bool) :
    ((blocks w).1 ≤ 1 ∧ ∀ a ∈ (blocks w).2, a ≤ 1) ↔ good w := by
  induction w with
  | nil => simp [blocks, good]
  | cons b w ih =>
    cases b with
    | true => simpa [blocks, good_true] using ih
    | false =>
      cases w with
      | nil => simp [blocks, good]
      | cons c w =>
        cases c with
        | true =>
          rw [good_false_true]
          simpa [blocks, good_true] using ih
        | false =>
          rw [iff_false_intro (good_false_false w)]
          simp only [blocks, iff_false]
          omega

private def starts (w : List Bool) : Prop := w.head? = some true

private theorem right_fail {w : List Bool} (hw : w ≠ []) :
    ¬rightUC w ↔ starts w ∧ good w := by
  cases w with
  | nil => contradiction
  | cons b w =>
    unfold rightUC
    rw [hasWitness, sinkWitness _ _ (by omega), not_or, noOther]
    cases b <;> simp [blocks, starts, ← blocks_good]

private theorem sum_congr {n : ℕ} {f g : List Bool → ℕ}
    (h : ∀ w, w.length = n → f w = g w) : wordSum n f = wordSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [wordSum, wordSum, ih (fun w hw => h (true :: w) (by simpa)),
      ih (fun w hw => h (false :: w) (by simpa))]

private theorem sum_add (n : ℕ) (f g : List Bool → ℕ) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [wordSum, ih]; omega

private theorem sum_const (n c : ℕ) : wordSum n (fun _ => c) = 2 ^ n * c := by
  induction n with
  | zero => simp [wordSum]
  | succ n ih => simp only [wordSum, ih, pow_succ, Nat.mul_assoc, two_mul, Nat.mul_add]

private theorem sum_snoc (n : ℕ) (f : List Bool → ℕ) :
    wordSum (n+1) f = wordSum n (fun w => f (w ++ [true])) +
      wordSum n (fun w => f (w ++ [false])) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change wordSum (n+1) (fun w => f (true :: w)) + wordSum (n+1) (fun w => f (false :: w)) = _
    rw [ih (fun w => f (true :: w)), ih (fun w => f (false :: w)), wordSum, wordSum]
    simp only [List.cons_append]
    omega

private theorem sum_reverse (n : ℕ) (f : List Bool → ℕ) :
    wordSum n (fun w => f w.reverse) = wordSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [wordSum, sum_snoc]
    simp only [List.reverse_cons, ih (fun w => f (w ++ [true])), ih (fun w => f (w ++ [false]))]

private theorem count_good (n : ℕ) : wordSum n (fun w => indicator (good w)) = Nat.fib (n+2) := by
  classical
  induction n using Nat.twoStepInduction with
  | zero => simp [wordSum, good, indicator, Nat.fib]
  | one => simp [wordSum, good, indicator, Nat.fib]
  | more n ih0 ih1 =>
    change wordSum (n+1) (fun w => indicator (good (true :: w))) +
      wordSum (n+1) (fun w => indicator (good (false :: w))) = Nat.fib (n+2+2)
    rw [show (fun w => indicator (good (true :: w))) = (fun w => indicator (good w)) by
      funext w; rw [propext (good_true w)], ih1]
    rw [wordSum]
    simp only [good_false_true, indicator, good_false_false, if_false]
    change Nat.fib (n + 1 + 2) + (wordSum n (fun w => indicator (good w)) + _) = _
    rw [ih0, sum_const, Nat.mul_zero, Nat.add_zero, (Nat.fib_add_two : Nat.fib (n+2+2) = Nat.fib (n+2) + Nat.fib (n+2+1))]
    rw [show n+2+1 = n+1+2 by omega, Nat.add_comm, Nat.add_zero]

private theorem count_fail (n : ℕ) :
    wordSum (n+1) (fun w => indicator (¬rightUC w)) = Nat.fib (n+2) := by
  classical
  simp only [wordSum, right_fail (List.cons_ne_nil _ _), starts, List.head?_cons, Option.some.injEq,
    true_and, Bool.false_eq_true, false_and, indicator, if_false]
  simp only [good_true]
  change wordSum n (fun w => indicator (good w)) + wordSum n (fun _ => 0) = _
  rw [count_good, sum_const, Nat.mul_zero, Nat.add_zero]

private theorem count_double_fail (n : ℕ) :
    wordSum (n+2) (fun w => indicator (¬rightUC w ∧ ¬rightUC w.reverse)) = Nat.fib (n+2) := by
  classical
  rw [wordSum]
  have hf : wordSum (n+1) (fun w => indicator (¬rightUC (false :: w) ∧
      ¬rightUC (false :: w).reverse)) = 0 := by
    simp [right_fail (List.cons_ne_nil _ _), starts, indicator, sum_const]
  rw [hf, Nat.add_zero, sum_snoc]
  have hl (b : Bool) (w : List Bool) :
      (¬rightUC (true :: (w ++ [b])) ∧ ¬rightUC (true :: (w ++ [b])).reverse) ↔
        b = true ∧ good w := by
    have hn : (true :: (w ++ [b])).reverse ≠ [] := by simp
    rw [right_fail (List.cons_ne_nil _ _), right_fail hn, good_reverse, good_true]
    cases b <;> simp [starts, good_append_true]
  simp only [hl, true_and, Bool.false_eq_true, false_and, indicator, if_false]
  rw [sum_const, Nat.mul_zero, Nat.add_zero]
  exact count_good n

private theorem firstFormula (n : ℕ) :
    wordSum (n+1) (fun w => indicator (rightUC w)) + Nat.fib (n+2) = 2 ^ (n+1) := by
  classical
  rw [← count_fail, ← sum_add]
  rw [sum_congr (g := fun _ => 1) (fun w _ => by by_cases h : rightUC w <;> simp [indicator, h])]
  simp [sum_const]

private theorem secondFormula (n : ℕ) :
    wordSum (n+2) (fun w => indicator (bothUC w)) + Nat.fib (n+1) + Nat.fib (n+3) = 2 ^ (n+2) := by
  classical
  have h := sum_congr (n := n+2)
    (f := fun w => indicator (bothUC w) + indicator (¬rightUC w) + indicator (¬rightUC w.reverse))
    (g := fun w => 1 + indicator (¬rightUC w ∧ ¬rightUC w.reverse))
    (fun w _ => by by_cases h₁ : rightUC w <;> by_cases h₂ : rightUC w.reverse <;>
      simp [bothUC, indicator, h₁, h₂])
  rw [sum_add, sum_add, sum_add, sum_reverse _ (fun w => indicator (¬rightUC w)), count_fail, sum_const, Nat.mul_one,
    count_double_fail] at h
  have hrec : Nat.fib (n+3) = Nat.fib (n+1) + Nat.fib (n+2) := by
    simpa only [show n+1+2=n+3 by omega, show n+1+1=n+2 by omega] using
      (Nat.fib_add_two : Nat.fib (n+1+2) = Nat.fib (n+1) + Nat.fib (n+1+1))
  change wordSum (n+2) (fun w => indicator (bothUC w)) + Nat.fib (n+3) + Nat.fib (n+3) =
    2^(n+2) + Nat.fib (n+2) at h
  omega

end OMA.X_mo_372054

theorem OMA.solution : type_of% @OMA.S_mo_372054.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
    rw [show k+3-2=k+1 by omega, show k+3-1=k+2 by omega]
    exact OMA.X_mo_372054.firstFormula k
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n-4, by omega⟩
    rw [show k+4-2=k+2 by omega, show k+4-3=k+1 by omega, show k+4-1=k+3 by omega]
    exact OMA.X_mo_372054.secondFormula k
