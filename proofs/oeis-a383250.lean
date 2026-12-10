import OMAStatements.S_oeis_a383250


namespace OMA.A383250

open OMA.S_oeis_a383250

private def conn (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate (k + 1) 2)

private lemma q0 (k : ℕ) :
    Nat.digits 10 (conn k) = List.replicate (k + 1) 2 := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx
    have hx' : x = 2 := (List.mem_replicate.mp hx).2
    omega
  · intro h
    simp

private lemma q4 : (Set.range conn).Infinite := by
  apply Set.infinite_range_of_injective
  intro i j hij
  have h := congrArg (fun x => (Nat.digits 10 x).length) hij
  simp only [q0, List.length_replicate] at h
  omega

private lemma q6 (n : ℕ) : lastDigit n = n % 10 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · rw [lastDigit, Nat.digits_def' (by norm_num) hn, List.headD_cons]

private lemma qe (k : ℕ) : 0 < conn k := by
  apply Nat.pos_of_ne_zero
  apply (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mp
  rw [q0, List.replicate_succ]
  simp

private lemma q2 (k : ℕ) : admissible (conn k) := by
  refine ⟨?_, ?_⟩
  · rw [← q6, lastDigit, q0, List.replicate_succ, List.headD_cons]
    norm_num
  · rw [q0, List.reverse_replicate]
    exact List.isChain_replicate_of_rel _ (by norm_num [digitStep] : digitStep 2 2)

private lemma q9 (previous k : ℕ) (hp : lastDigit previous ≠ 1) :
    follows previous (conn k) := by
  rw [follows, firstDigit, q0, List.reverse_replicate,
    List.replicate_succ, List.headD_cons]
  unfold digitStep
  omega

private lemma qg (k m : ℕ) : follows (conn k) m := by
  simp only [follows, lastDigit, q0, List.replicate_succ, List.headD_cons, digitStep]
  norm_num

private lemma q5 (n : ℕ) :
    state (n + 1) = (insert (a (n + 1)) (state n).1, a (n + 1)) := rfl

private lemma a_succ (n : ℕ) : a (n + 1) = next (state n).1 (a n) := rfl

private lemma qd (used : Finset ℕ) (previous : ℕ) (hp : lastDigit previous ≠ 1) :
    0 < next used previous ∧ admissible (next used previous) ∧ next used previous ∉ used ∧
      follows previous (next used previous) := by
  obtain ⟨_, ⟨k, rfl⟩, hfresh⟩ := q4.exists_notMem_finset used
  exact Nat.sInf_mem (s := {v | 0 < v ∧ admissible v ∧ v ∉ used ∧ follows previous v})
    ⟨conn k, qe k, q2 k, hfresh, q9 _ k hp⟩

private lemma qj : a 0 = 0 := rfl

private lemma qa : admissible 0 := by
  refine ⟨by norm_num, ?_⟩
  simp

private lemma q1 (n : ℕ) : admissible (a n) ∧ lastDigit (a n) ≠ 1 := by
  induction n with
  | zero => exact ⟨qa, by decide⟩
  | succ n ih =>
    rw [a_succ]
    have h := (qd (state n).1 (a n) ih.2).2.1
    exact ⟨h, by rw [q6]; exact h.1⟩

private lemma qi (n : ℕ) :
    a (n + 1) ∉ (state n).1 ∧ follows (a n) (a (n + 1)) := by
  have h := qd (state n).1 (a n) (q1 n).2
  exact ⟨h.2.2.1, h.2.2.2⟩

private lemma qh (n m : ℕ) (hm0 : 0 < m) (hm : admissible m) (hfresh : m ∉ (state n).1)
    (hfollow : follows (a n) m) : a (n + 1) ≤ m := by
  exact Nat.sInf_le (s := {v | 0 < v ∧ admissible v ∧ v ∉ (state n).1 ∧ follows (a n) v})
    ⟨hm0, hm, hfresh, hfollow⟩

private lemma qc : Monotone (fun n => (state n).1) := by
  apply monotone_nat_of_le_succ
  intro n m hm
  rw [q5]
  exact Finset.mem_insert_of_mem hm

private lemma qb (n : ℕ) : a n ∈ (state n).1 := by
  cases n with
  | zero => simp [a, state]
  | succ n => rw [q5]; exact Finset.mem_insert_self _ _

private lemma q8 {m : ℕ} (n : ℕ) (hm : m ∈ (state n).1) : ∃ i, a i = m := by
  induction n with
  | zero =>
    simp only [state, Finset.mem_singleton] at hm
    exact ⟨0, hm.symm⟩
  | succ n ih =>
    rw [q5, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact ⟨n + 1, h.symm⟩
    · exact ih h

private lemma q3 : Function.Injective a := by
  have distinct (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    intro h
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact (qi j').1 (h ▸ qc (by omega : i ≤ j') (qb i))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (distinct i j hij h)
  · exact hij
  · exact False.elim (distinct j i hij h.symm)

private lemma qf (k : ℕ) : ∃ i, a i = conn k := by
  by_contra h
  have hbound : Set.range a ⊆ Set.Iic (conn k) := by
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => rw [qj]; exact Nat.zero_le _
    | succ n =>
      exact qh n _ (qe k) (q2 k) (fun hf => h (q8 n hf))
        (q9 _ k (q1 n).2)
  exact (Set.infinite_range_of_injective q3) ((Set.finite_Iic _).subset hbound)

private lemma q7 (m : ℕ) (hm : admissible m) : ∃ i, a i = m := by
  by_contra h
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd ⟨0, qj⟩ h
    · exact hpos
  have hfinite : {i | a i ≤ m}.Finite :=
    (Set.finite_Iic m).preimage q3.injOn
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  obtain ⟨_, ⟨k, rfl⟩, hfresh⟩ := q4.exists_notMem_finset (state N).1
  obtain ⟨i, hi⟩ := qf k
  have hiN : N < i := by
    by_contra! hle
    apply hfresh
    rw [← hi]
    exact qc hle (qb i)
  have hle : a (i + 1) ≤ m :=
    qh i m hm0 hm (fun hf => h (q8 i hf)) (hi ▸ qg k m)
  have hindex : i + 1 ≤ N := hN hle
  omega

end OMA.A383250

theorem OMA.solution : type_of% @OMA.S_oeis_a383250.main := by
  refine ⟨A383250.q3, fun m => ⟨?_, A383250.q7 m⟩⟩
  rintro ⟨n, rfl⟩
  exact (A383250.q1 n).1
