import OMAStatements.S_mo_372054

namespace OMA.Mo372054

open OMA.S_mo_372054

def separated (w : List Bool) : Prop :=
  w.IsChain (fun a b => a = true ∨ b = true)

lemma separated_true (w : List Bool) : separated (true :: w) ↔ separated w := by
  simp [separated, List.isChain_cons]

lemma separated_false (w : List Bool) :
    separated (false :: w) ↔ (blocks w).1 = 0 ∧ separated w := by
  cases w with
  | nil => simp [separated, blocks]
  | cons a t => cases a <;> simp [separated, List.isChain_cons_cons, blocks]

lemma separated_false_true (w : List Bool) :
    separated (false :: true :: w) ↔ separated w := by
  simp [separated_false, separated_true, blocks]

lemma separated_false_false (w : List Bool) :
    ¬ separated (false :: false :: w) := by
  simp [separated_false, blocks]

lemma separated_reverse (w : List Bool) : separated w.reverse ↔ separated w := by
  simp only [separated, List.isChain_reverse, or_comm]

lemma separated_append_true (w : List Bool) :
    separated (w ++ [true]) ↔ separated w := by
  rw [← separated_reverse (w ++ [true]), List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, separated_true, separated_reverse]

lemma witnessAwayFromSink (b : ℕ) (source : Bool) :
    blockWitness b false source ↔ 3 ≤ b := by
  constructor
  · rintro ⟨d, _, hd, _, hdim⟩
    simp at hd
    omega
  · intro hb
    exact ⟨b - 1, by omega, Or.inl (by omega), Or.inl (by omega), by omega⟩

lemma witnessTail (h : ℕ) (t : List ℕ) :
    hasWitness false (h :: t) ↔ 2 ≤ h ∨ hasWitness false t := by
  rw [hasWitness, witnessAwayFromSink, show (3 ≤ h + 1) ↔ (2 ≤ h) by omega]

lemma noWitnessAwayFromSink (w : List Bool) :
    (¬ hasWitness false ((blocks w).1 :: (blocks w).2)) ↔ separated w := by
  induction w with
  | nil =>
    rw [blocks, witnessTail]
    simp [hasWitness, separated]
  | cons a w ih =>
    cases a
    · rw [separated_false]
      change (¬ hasWitness false (((blocks w).1 + 1) :: (blocks w).2)) ↔ _
      rw [witnessTail, not_or]
      constructor
      · rintro ⟨hshort, htail⟩
        have hzero : (blocks w).1 = 0 := by omega
        refine ⟨hzero, ih.mp ?_⟩
        intro hw
        exact ((witnessTail _ _).mp hw).elim (by omega) htail
      · rintro ⟨hzero, hclean⟩
        refine ⟨by omega, ?_⟩
        intro hw
        exact ih.mpr hclean ((witnessTail _ _).mpr (Or.inr hw))
    · change (¬ hasWitness false (0 :: (blocks w).1 :: (blocks w).2)) ↔ _
      simpa [witnessTail, separated_true] using ih

lemma failure_true (w : List Bool) :
    (¬ rightUC (true :: w)) ↔ separated w := by
  change (¬ (blockWitness 1 true false ∨
    hasWitness false ((blocks w).1 :: (blocks w).2))) ↔ _
  have h : ¬ blockWitness 1 true false := by
    rintro ⟨d, hd, hd', hsource, hdim⟩
    simp at hd' hsource
    omega
  simpa only [h, false_or] using noWitnessAwayFromSink w

lemma success_false (w : List Bool) : rightUC (false :: w) := by
  change blockWitness ((blocks w).1 + 1 + 1) true (blocks w).2.isEmpty ∨ _
  exact Or.inl ⟨(blocks w).1 + 1 + 1, by omega, Or.inr ⟨rfl, rfl⟩,
    Or.inl (by omega), by omega⟩

lemma indicator_false : indicator False = 0 := by
  simp [indicator]

lemma wordSum_zero (n : ℕ) : wordSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordSum, ih]

lemma wordSum_one (n : ℕ) : wordSum n (fun _ => 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordSum, ih, pow_succ, Nat.mul_two]

lemma wordSum_add (n : ℕ) (f g : List Bool → ℕ) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum, ih]
    ac_rfl

lemma wordSum_append (n : ℕ) (f : List Bool → ℕ) :
    wordSum (n + 1) f =
      wordSum n (fun w => f (w ++ [true])) + wordSum n (fun w => f (w ++ [false])) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [wordSum, ih (fun w => f (true :: w)), ih (fun w => f (false :: w))]
    simp only [wordSum, List.cons_append]
    ac_rfl

lemma countSeparated (n : ℕ) :
    wordSum n (fun w => indicator (separated w)) = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [wordSum, indicator, separated, Nat.fib_two]
  | one => norm_num [wordSum, indicator, separated, Nat.fib_add_two]
  | more n ih₀ ih₁ =>
    rw [wordSum]
    simp only [separated_true]
    rw [ih₁, wordSum]
    simp only [separated_false_true, separated_false_false, indicator_false, wordSum_zero,
      add_zero, ih₀]
    change Nat.fib (n + 3) + Nat.fib (n + 2) = Nat.fib (n + 4)
    exact (Nat.add_comm _ _).trans (Nat.fib_add_two (n := n + 2)).symm

lemma countRightFailure (n : ℕ) :
    wordSum (n + 1) (fun w => indicator (¬ rightUC w)) = Nat.fib (n + 2) := by
  simp only [wordSum, failure_true, success_false, not_true_eq_false, indicator_false,
    wordSum_zero, add_zero, countSeparated]

lemma countReverseFailure (n : ℕ) :
    wordSum (n + 1) (fun w => indicator (¬ rightUC w.reverse)) = Nat.fib (n + 2) := by
  rw [wordSum_append]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    failure_true, separated_reverse, success_false, not_true_eq_false,
    indicator_false, wordSum_zero, add_zero, countSeparated]

lemma countJointFailure (n : ℕ) :
    wordSum (n + 2) (fun w => indicator (¬ rightUC w ∧ ¬ rightUC w.reverse)) =
      Nat.fib (n + 2) := by
  rw [wordSum_append (n + 1)]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    failure_true, separated_reverse, success_false, not_true_eq_false, and_false,
    indicator_false, wordSum_zero, add_zero]
  rw [wordSum]
  simp only [List.cons_append, failure_true, success_false, not_true_eq_false, false_and,
    separated_append_true, separated_true, and_self, indicator_false, wordSum_zero,
    add_zero, countSeparated]

lemma indicator_complement (p : Prop) : indicator p + indicator (¬ p) = 1 := by
  classical
  by_cases hp : p <;> simp [indicator, hp]

lemma indicator_intersection (p q : Prop) :
    indicator (p ∧ q) + indicator (¬ p) + indicator (¬ q) =
      1 + indicator (¬ p ∧ ¬ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator, hp, hq]

end OMA.Mo372054

open OMA.S_mo_372054 OMA.Mo372054

theorem OMA.solution : type_of% @OMA.S_mo_372054.main := by
  constructor
  · intro n hn
    let k := n - 3
    have hlen : n - 2 = k + 1 := by dsimp [k]; omega
    have hfib : n - 1 = k + 2 := by dsimp [k]; omega
    rw [hlen, hfib]
    have h := congrArg (wordSum (k + 1))
      (funext fun w => indicator_complement (rightUC w))
    simpa only [wordSum_add, wordSum_one, countRightFailure] using h
  · intro n hn
    let k := n - 4
    have hlen : n - 2 = k + 2 := by dsimp [k]; omega
    have hfib₁ : n - 3 = k + 1 := by dsimp [k]; omega
    have hfib₂ : n - 1 = k + 3 := by dsimp [k]; omega
    rw [hlen, hfib₁, hfib₂]
    have h := congrArg (wordSum (k + 2))
      (funext fun w => indicator_intersection (rightUC w) (rightUC w.reverse))
    simp only [wordSum_add, wordSum_one, countRightFailure (k + 1),
      countReverseFailure (k + 1), countJointFailure] at h
    have hf : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) :=
      Nat.fib_add_two (n := k + 1)
    change wordSum (k + 2) (fun w => indicator (bothUC w)) +
      Nat.fib (k + 3) + Nat.fib (k + 3) = 2 ^ (k + 2) + Nat.fib (k + 2) at h
    omega
