import OMAStatements.S_oeis_a347298


namespace OMA.A347298

open OMA.S_oeis_a347298

private def q1 (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate (k + 1) 9)

private lemma q0 (k : ℕ) :
    Nat.digits 10 (q1 k) = List.replicate (k + 1) 9 := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx
    have hx' : x = 9 := (List.mem_replicate.mp hx).2
    omega
  · intro h
    simp

private lemma q3 : (Set.range q1).Infinite := by
  apply Set.infinite_range_of_injective
  intro i j hij
  have h := congrArg (fun x => (Nat.digits 10 x).length) hij
  simp only [q0, List.length_replicate] at h
  omega

private lemma q2 (k : ℕ) : admissible (q1 k) := by
  rw [admissible, q0, List.reverse_replicate]
  exact List.isChain_replicate_of_rel _ (by norm_num [digitStep] : digitStep 9 9)

private lemma qe (n : ℕ) : lastDigit n < 10 := by
  cases h : Nat.digits 10 n with
  | nil => simp [lastDigit, h]
  | cons d ds =>
    have hd : d < 10 := Nat.digits_lt_base (by norm_num) (by rw [h]; simp)
    simpa [lastDigit, h] using hd

private lemma q5 (previous k : ℕ) : follows previous (q1 k) := by
  have hp := qe previous
  rw [follows, firstDigit, q0, List.reverse_replicate,
    List.replicate_succ, List.headD_cons]
  unfold digitStep
  omega

private lemma qa (k m : ℕ) : follows (q1 k) m := by
  simp only [follows, lastDigit, q0, List.replicate_succ, List.headD_cons, digitStep]
  norm_num

private lemma q4 (n : ℕ) : state (n + 1) = (insert (a n) (state n).1, a n) := rfl

private lemma qg (used : Finset ℕ) (previous : ℕ) :
    admissible (next used previous) ∧ next used previous ∉ used ∧
      follows previous (next used previous) := by
  obtain ⟨_, ⟨k, rfl⟩, hfresh⟩ := q3.exists_notMem_finset used
  exact Nat.sInf_mem (s := {v | admissible v ∧ v ∉ used ∧ follows previous v})
    ⟨q1 k, q2 k, hfresh, q5 _ k⟩

private lemma qd (n : ℕ) :
    admissible (a n) ∧ a n ∉ (state n).1 ∧ follows (state n).2 (a n) :=
  qg _ _

private lemma qf (n m : ℕ) (hm : admissible m) (hfresh : m ∉ (state n).1)
    (hfollow : follows (state n).2 m) : a n ≤ m := by
  exact Nat.sInf_le (s := {v | admissible v ∧ v ∉ (state n).1 ∧ follows (state n).2 v})
    ⟨hm, hfresh, hfollow⟩

private lemma qc : Monotone (fun n => (state n).1) := by
  apply monotone_nat_of_le_succ
  intro n m hm
  rw [q4]
  exact Finset.mem_insert_of_mem hm

private lemma qb (n : ℕ) : a n ∈ (state (n + 1)).1 := by
  simp [q4]

private lemma q7 {m : ℕ} (n : ℕ) (hm : m ∈ (state n).1) : ∃ i, a i = m := by
  induction n with
  | zero => simp [state] at hm
  | succ n ih =>
    rw [q4, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact ⟨n, h.symm⟩
    · exact ih h

private lemma q8 : Function.Injective a := by
  have distinct (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    intro h
    exact (qd j).2.1 (h ▸ qc (Nat.succ_le_of_lt hij) (qb i))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (distinct i j hij h)
  · exact hij
  · exact False.elim (distinct j i hij h.symm)

private lemma q9 (k : ℕ) : ∃ i, a i = q1 k := by
  by_contra h
  have hbound : Set.range a ⊆ Set.Iic (q1 k) := by
    rintro _ ⟨n, rfl⟩
    exact qf n _ (q2 k) (fun hf => h (q7 n hf))
      (q5 _ k)
  exact (Set.infinite_range_of_injective q8) ((Set.finite_Iic _).subset hbound)

private lemma q6 (m : ℕ) (hm : admissible m) : ∃ i, a i = m := by
  by_contra h
  have hfinite : {i | a i ≤ m}.Finite :=
    (Set.finite_Iic m).preimage q8.injOn
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  obtain ⟨_, ⟨k, rfl⟩, hfresh⟩ := q3.exists_notMem_finset (state (N + 1)).1
  obtain ⟨i, hi⟩ := q9 k
  have hiN : N < i := by
    by_contra! hle
    apply hfresh
    rw [← hi]
    exact qc (Nat.succ_le_succ hle) (qb i)
  have hlast : (state (i + 1)).2 = q1 k := by rw [q4]; exact hi
  have hle : a (i + 1) ≤ m :=
    qf (i + 1) m hm (fun hf => h (q7 (i + 1) hf)) (hlast.symm ▸ qa k m)
  have hindex : i + 1 ≤ N := hN hle
  omega

end OMA.A347298

open OMA.S_oeis_a347298 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347298.main := by
  have key : ∀ m : ℕ, (∃ n : ℕ, a n = m) ↔ admissible m := fun m =>
    ⟨by rintro ⟨n, rfl⟩; exact (A347298.qd n).1, A347298.q6 m⟩
  intro m
  rw [key]
  simp only [admissible, inEntry, List.isChain_iff_forall_rel_of_append_cons_cons, digitStep]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h fun d e s t eq hd => h' d e ⟨s, t, by simp [eq]⟩ hd
  · rintro ⟨d, e, ⟨s, t, hst⟩, hd, hde⟩ hc
    have := hc (a := d) (b := e) (l₁ := s) (l₂ := t) (by rw [← hst]; simp) hd
    omega
