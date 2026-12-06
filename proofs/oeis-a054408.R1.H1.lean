import OMAReductions.R_oeis_a054408_R1

open OMA.S_oeis_a054408 OMA.R_oeis_a054408_R1

private def candidate (U : Finset ℕ) (S m : ℕ) : Prop :=
  0 < m ∧ m ∉ U ∧ (S + m).Prime

private theorem candidate_exists (U : Finset ℕ) (S : ℕ) :
    ∃ m, candidate U S m := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (S + U.sum id + 1)
  refine ⟨p - S, ?_, ?_, ?_⟩
  · omega
  · intro hm
    have hbound : p - S ≤ U.sum id :=
      Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le (id i)) hm
    omega
  · rwa [Nat.add_sub_of_le (show S ≤ p by omega)]

open Classical in
private noncomputable def pick (U : Finset ℕ) (S : ℕ) : ℕ :=
  Nat.find (candidate_exists U S)

private theorem pick_spec (U : Finset ℕ) (S : ℕ) :
    candidate U S (pick U S) := by
  classical
  exact Nat.find_spec (candidate_exists U S)

private theorem pick_min (U : Finset ℕ) (S m : ℕ) (h : candidate U S m) :
    pick U S ≤ m := by
  classical
  exact Nat.find_min' (candidate_exists U S) h

private noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 0)
  | n + 1 =>
    let (U, S) := state n
    let m := pick U S
    (insert m U, S + m)

private noncomputable def seq (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => pick (state k).1 (state k).2

private theorem state_agrees (n : ℕ) :
    (state n).1 = used seq n ∧ (state n).2 = partialSum seq n := by
  induction n with
  | zero =>
    simp [state, used_zero, partialSum_zero]
  | succ n ih =>
    rcases ih with ⟨hU, hS⟩
    constructor
    · rw [used_succ]
      change insert (pick (state n).1 (state n).2) (state n).1 =
        insert (pick (state n).1 (state n).2) (used seq n)
      rw [hU]
    · rw [partialSum_succ]
      change (state n).2 + pick (state n).1 (state n).2 =
        partialSum seq n + pick (state n).1 (state n).2
      rw [hS]

theorem OMA.solution : OMA.R_oeis_a054408_R1.H1 := by
  refine ⟨seq, ?_⟩
  intro n
  rcases state_agrees n with ⟨hU, hS⟩
  change candidate (used seq n) (partialSum seq n) (pick (state n).1 (state n).2) ∧
    ∀ m, candidate (used seq n) (partialSum seq n) m →
      pick (state n).1 (state n).2 ≤ m
  rw [← hU, ← hS]
  exact ⟨pick_spec _ _, fun m hm => pick_min _ _ m hm⟩
