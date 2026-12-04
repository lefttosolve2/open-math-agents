import OMAStatements.S_mo_372054

namespace OMA.P_mo_372054
open OMA.S_mo_372054

theorem ind_pos {p : Prop} (h : p) : indicator p = 1 := by
  simp only [indicator]; exact if_pos h

theorem ind_neg {p : Prop} (h : ¬p) : indicator p = 0 := by
  simp only [indicator]; exact if_neg h

@[simp] theorem ind_False : indicator False = 0 := ind_neg id

theorem ind_add_not (p : Prop) : indicator p + indicator (¬ p) = 1 := by
  by_cases hp : p
  · rw [ind_pos hp, ind_neg (not_not.mpr hp)]
  · rw [ind_neg hp, ind_pos hp]

theorem wordSum_succ (n : ℕ) (f : List Bool → ℕ) :
    wordSum (n + 1) f = wordSum n (fun w => f (true :: w)) + wordSum n (fun w => f (false :: w)) := rfl

theorem wordSum_add (n : ℕ) (f g : List Bool → ℕ) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [wordSum, ih]; ring

@[simp] theorem wordSum_const (n c : ℕ) : wordSum n (fun _ => c) = 2 ^ n * c := by
  induction n with
  | zero => simp [wordSum]
  | succ n ih => simp only [wordSum, ih]; ring

theorem wordSum_congr (n : ℕ) (f g : List Bool → ℕ) (h : ∀ w, w.length = n → f w = g w) :
    wordSum n f = wordSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [wordSum]
    rw [ih (fun w => f (true :: w)) (fun w => g (true :: w)) (fun w hw => h _ (by simp [hw])),
      ih (fun w => f (false :: w)) (fun w => g (false :: w)) (fun w hw => h _ (by simp [hw]))]

theorem wordSum_eq_sum (n : ℕ) (f : List Bool → ℕ) :
    wordSum n f = ∑ v : Fin n → Bool, f (List.ofFn v) := by
  induction n generalizing f with
  | zero => simp [wordSum]
  | succ n ih =>
    simp only [wordSum, ih]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
    simp [Fintype.sum_prod_type, List.ofFn_succ, Fin.consEquiv]

theorem rev_ofFn {n : ℕ} (v : Fin n → Bool) :
    (List.ofFn v).reverse = List.ofFn (fun i => v i.rev) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext
  simp [Fin.rev]
  omega

theorem wordSum_reverse (n : ℕ) (f : List Bool → ℕ) :
    wordSum n (fun w => f w.reverse) = wordSum n f := by
  rw [wordSum_eq_sum, wordSum_eq_sum]
  refine Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl Bool)) _ _ (fun v => ?_)
  rw [rev_ofFn]; rfl

def hasFF (w : List Bool) : Prop := [false, false] <:+: w

theorem hasFF_nil : ¬ hasFF [] := fun h => by simpa using h.length_le

theorem hasFF_single : ¬ hasFF [false] := fun h => by simpa using h.length_le

theorem hasFF_true (w : List Bool) : hasFF (true :: w) ↔ hasFF w := by
  simp [hasFF, List.infix_cons_iff]

theorem hasFF_false_true (w : List Bool) : hasFF (false :: true :: w) ↔ hasFF w := by
  simp [hasFF, List.infix_cons_iff]

theorem hasFF_false_false (w : List Bool) : hasFF (false :: false :: w) :=
  (List.prefix_append [false, false] w).isInfix

theorem hasFF_reverse (w : List Bool) : hasFF w.reverse ↔ hasFF w := by
  unfold hasFF
  simpa using (List.reverse_infix (l₁ := [false, false]) (l₂ := w))

theorem hasFF_blocks : ∀ w : List Bool,
    hasFF w ↔ 2 ≤ (blocks w).1 ∨ ∃ x ∈ (blocks w).2, 2 ≤ x
  | [] => by simp [hasFF_nil, blocks]
  | true :: w => by rw [hasFF_true, hasFF_blocks w]; simp [blocks]
  | [false] => by simp [blocks, hasFF_single]
  | false :: true :: w => by rw [hasFF_false_true, hasFF_blocks w]; simp [blocks]
  | false :: false :: w => by simp [blocks, hasFF_false_false]

theorem bw_false (h : ℕ) (s : Bool) : blockWitness (h + 1) false s ↔ 2 ≤ h := by
  constructor
  · rintro ⟨d, h0, h1 | ⟨h1, _⟩, h2, h3⟩
    · omega
    · exact absurd h1 (by decide)
  · intro hh; exact ⟨h, by omega, Or.inl (by omega), Or.inl hh, by omega⟩

theorem bw_true (h : ℕ) (s : Bool) : blockWitness (h + 1) true s ↔ 1 ≤ h ∨ s = true := by
  constructor
  · rintro ⟨d, h0, h1 | ⟨_, h1⟩, h2 | h2, h3⟩ <;> first | (left; omega) | (right; exact h2)
  · rintro (hh | hs)
    · exact ⟨h + 1, by omega, Or.inr ⟨rfl, rfl⟩, Or.inl (by omega), by omega⟩
    · exact ⟨h + 1, by omega, Or.inr ⟨rfl, rfl⟩, Or.inr hs, by omega⟩

theorem hw_false : ∀ l : List ℕ, hasWitness false l ↔ ∃ x ∈ l, 2 ≤ x
  | [] => by simp [hasWitness]
  | h :: t => by simp only [hasWitness, bw_false, hw_false t, List.mem_cons, exists_eq_or_imp]

theorem rightUC_iff (w : List Bool) :
    rightUC w ↔ 1 ≤ (blocks w).1 ∨ (blocks w).2 = [] ∨ ∃ x ∈ (blocks w).2, 2 ≤ x := by
  simp only [rightUC, hasWitness, bw_true, hw_false, List.isEmpty_iff]
  tauto

theorem notR (w : List Bool) : ¬ rightUC w ↔ w.head? = some true ∧ ¬ hasFF w := by
  rw [rightUC_iff]
  rcases w with _ | ⟨_ | _, w⟩
  · simp [blocks]
  · simp [blocks]
  · rw [hasFF_true, hasFF_blocks w]; simp [blocks]

theorem countF : ∀ k, wordSum k (fun w => indicator (¬ hasFF w)) = Nat.fib (k + 2)
  | 0 => by simp [wordSum, ind_pos hasFF_nil]
  | 1 => by simp [wordSum, ind_pos hasFF_nil, ind_pos hasFF_single, hasFF_true, Nat.fib_add_two]
  | k + 2 => by
    rw [wordSum_succ]
    have h1 : wordSum (k + 1) (fun w => indicator (¬ hasFF (true :: w))) = Nat.fib (k + 3) := by
      simp only [hasFF_true]; exact countF (k + 1)
    have h2 : wordSum (k + 1) (fun w => indicator (¬ hasFF (false :: w))) = Nat.fib (k + 2) := by
      rw [wordSum_succ]; simp [hasFF_false_true, hasFF_false_false, countF k]
    rw [h1, h2, Nat.fib_add_two (n := k + 2)]; ring

theorem countH (k : ℕ) :
    wordSum (k + 1) (fun w => indicator (w.head? = some true ∧ ¬ hasFF w)) = Nat.fib (k + 2) := by
  rw [wordSum_succ]
  simp [hasFF_true, countF]

theorem incl_excl (n : ℕ) (p q : List Bool → Prop) :
    wordSum n (fun w => indicator (p w ∧ q w)) + wordSum n (fun w => indicator (¬ p w))
      + wordSum n (fun w => indicator (¬ q w))
      = 2 ^ n + wordSum n (fun w => indicator (¬ p w ∧ ¬ q w)) := by
  have h1 := wordSum_add n (fun w => indicator (p w ∧ q w) + indicator (¬ p w))
    (fun w => indicator (¬ q w))
  have h2 := wordSum_add n (fun w => indicator (p w ∧ q w)) (fun w => indicator (¬ p w))
  have h3 := wordSum_add n (fun _ => 1) (fun w => indicator (¬ p w ∧ ¬ q w))
  have h4 : (fun w => indicator (p w ∧ q w) + indicator (¬ p w) + indicator (¬ q w))
      = (fun w => 1 + indicator (¬ p w ∧ ¬ q w)) := by
    funext w
    by_cases hp : p w <;> by_cases hq : q w <;> simp [hp, hq, ind_pos, ind_neg]
  rw [h4, h3, wordSum_const] at h1
  omega

theorem countBF (k : ℕ) :
    wordSum (k + 2) (fun w => indicator (¬ rightUC w ∧ ¬ rightUC w.reverse)) = Nat.fib (k + 2) := by
  have hg := wordSum_reverse (k + 1) (fun u => indicator (u.head? = some true ∧ ¬ hasFF u))
  rw [countH] at hg
  rw [← hg, wordSum_succ]
  have h0 : wordSum (k + 1)
      (fun w => indicator (¬ rightUC (false :: w) ∧ ¬ rightUC (false :: w).reverse)) = 0 := by
    simp [notR]
  rw [h0, add_zero]
  apply wordSum_congr
  intro w hw
  rcases w with _ | ⟨c, w⟩
  · simp at hw
  · have : (¬ rightUC (true :: c :: w) ∧ ¬ rightUC (true :: c :: w).reverse) ↔
        ((c :: w).reverse.head? = some true ∧ ¬ hasFF (c :: w).reverse) := by
      simp only [notR, hasFF_reverse, hasFF_true, List.head?_reverse, List.getLast?_cons_cons,
        List.head?_cons, true_and]
      tauto
    rw [this]

theorem part1 (n : ℕ) (hn : 3 ≤ n) :
    wordSum (n - 2) (fun w => indicator (rightUC w)) + Nat.fib (n - 1) = 2 ^ (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
  have hs := wordSum_add (k + 1) (fun w => indicator (rightUC w)) (fun w => indicator (¬ rightUC w))
  simp only [ind_add_not, wordSum_const] at hs
  have hH : wordSum (k + 1) (fun w => indicator (¬ rightUC w)) = Nat.fib (k + 2) := by
    simp only [notR]; exact countH k
  omega

theorem part2 (n : ℕ) (hn : 4 ≤ n) :
    wordSum (n - 2) (fun w => indicator (bothUC w)) + Nat.fib (n - 3) + Nat.fib (n - 1)
      = 2 ^ (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega,
    show k + 4 - 3 = k + 1 by omega]
  have hie := incl_excl (k + 2) rightUC (fun w => rightUC w.reverse)
  have hH : wordSum (k + 2) (fun w => indicator (¬ rightUC w)) = Nat.fib (k + 3) := by
    simp only [notR]; exact countH (k + 1)
  have hR : wordSum (k + 2) (fun w => indicator (¬ rightUC w.reverse)) = Nat.fib (k + 3) := by
    rw [← hH]; exact wordSum_reverse (k + 2) (fun w => indicator (¬ rightUC w))
  have hB := countBF k
  have hf : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  simp only [bothUC]
  omega

end OMA.P_mo_372054

theorem OMA.solution : type_of% @OMA.S_mo_372054.main := by
  exact ⟨OMA.P_mo_372054.part1, OMA.P_mo_372054.part2⟩
