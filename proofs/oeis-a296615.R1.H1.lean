import OMAReductions.R_oeis_a296615_R1

open OMA.S_oeis_a296615

private theorem list_bound (l : List ℕ) :
    ∃ b : ℕ, ∀ x ∈ l, x < b := by
  induction l with
  | nil =>
    exact ⟨1, by simp⟩
  | cons y l ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max (y + 1) b, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact (Nat.lt_succ_self y).trans_le
        (le_max_left (y + 1) b)
    · exact (hb x h).trans_le (le_max_right (y + 1) b)

private theorem self_le_two_pow (n : ℕ) :
    n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    rw [pow_succ]
    omega

private theorem admissible_nonempty (l : List ℕ) :
    ({m : ℕ | 0 < m ∧ m ∉ l ∧
      ∃ j : ℕ, l.headD 0 ^^^ m = j ^ 3} :
      Set ℕ).Nonempty := by
  obtain ⟨b, hb⟩ := list_bound l
  let r := b + l.headD 0 + 1
  have hr := self_le_two_pow r
  have hh : l.headD 0 < (2 : ℕ) ^ r := by
    dsimp [r] at hr ⊢
    omega
  have hl : ∀ x ∈ l, x < (2 : ℕ) ^ r := by
    intro x hx
    have hx' := hb x hx
    dsimp [r] at hr ⊢
    omega
  have hc : (2 : ℕ) ^ r ≤ ((2 : ℕ) ^ r) ^ 3 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let m := l.headD 0 ^^^ ((2 : ℕ) ^ r) ^ 3
  have hm : (2 : ℕ) ^ r ≤ m := by
    by_contra! h
    have ht := Nat.xor_lt_two_pow hh h
    change l.headD 0 ^^^
      (l.headD 0 ^^^ ((2 : ℕ) ^ r) ^ 3) <
      2 ^ r at ht
    rw [Nat.xor_xor_cancel_left] at ht
    omega
  refine ⟨m, ?_⟩
  change 0 < m ∧ m ∉ l ∧
    ∃ j : ℕ, l.headD 0 ^^^ m = j ^ 3
  refine ⟨?_, ?_, 2 ^ r, ?_⟩
  · have hp : 0 < (2 : ℕ) ^ r := by positivity
    omega
  · intro h
    exact (not_lt_of_ge hm) (hl m h)
  · dsimp [m]
    rw [Nat.xor_xor_cancel_left]

private theorem next_spec (l : List ℕ) :
    0 < next l ∧ next l ∉ l ∧
      ∃ j : ℕ, l.headD 0 ^^^ next l = j ^ 3 := by
  exact Nat.sInf_mem (admissible_nonempty l)

private theorem getD_at_append (l : List ℕ) (x : ℕ) :
    (l ++ [x]).getD l.length 0 = x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    change
      (y :: (l ++ [x])).getD (l.length + 1) 0 = x
    rw [List.getD_cons_succ]
    exact ih

private theorem getD_append_prefix
    (l t : List ℕ) (i : ℕ) (hi : i < l.length) :
    (l ++ t).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change
        (x :: (l ++ t)).getD (i + 1) 0 =
        (x :: l).getD (i + 1) 0
      simp only [List.getD_cons_succ]
      exact ih i (by simpa using hi)

private theorem getD_reverse_head (l : List ℕ)
    (hl : l ≠ []) :
    l.reverse.getD (l.length - 1) 0 = l.headD 0 := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x l =>
    change
      (x :: l).reverse.getD (l.length + 1 - 1) 0 = x
    rw [List.reverse_cons]
    simpa using getD_at_append l.reverse x

private theorem terms_length (k : ℕ) :
    (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (next (terms k) :: terms k).length = k + 1 + 1
    simp only [List.length_cons, ih]

private theorem terms_nonempty (k : ℕ) :
    terms k ≠ [] := by
  intro h
  have hl := terms_length k
  rw [h] at hl
  simp at hl

private theorem a_head (k : ℕ) :
    a (k + 1) = (terms k).headD 0 := by
  rw [a, if_neg (by omega : k + 1 ≠ 0)]
  rw [show k + 1 - 1 = k by omega]
  change
    (next (terms k) :: terms k).reverse.getD k 0 =
      (terms k).headD 0
  rw [List.reverse_cons]
  have hk : k < (terms k).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  rw [getD_append_prefix _ _ _ hk]
  have h := getD_reverse_head (terms k) (terms_nonempty k)
  rw [terms_length] at h
  simpa using h

private theorem a_one : a 1 = 1 := by
  have h := a_head 0
  exact h

private theorem a_next (k : ℕ) :
    a (k + 2) = next (terms k) := by
  have h := a_head (k + 1)
  change a (k + 2) = next (terms k) at h
  exact h

private theorem a_mem_terms (i k : ℕ)
    (hi : 1 ≤ i) (hik : i ≤ k + 1) :
    a i ∈ terms k := by
  induction k with
  | zero =>
    have he : i = 1 := by omega
    subst i
    rw [a_one]
    simp [terms]
  | succ k ih =>
    change a i ∈ next (terms k) :: terms k
    by_cases h : i = k + 2
    · rw [h, a_next]
      exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (ih (by omega)))

private theorem terms_mem_range (k : ℕ) :
    ∀ x ∈ terms k, x ∈ Set.range a := by
  induction k with
  | zero =>
    intro x hx
    have h : x = 1 := by simpa [terms] using hx
    subst x
    exact ⟨1, a_one⟩
  | succ k ih =>
    intro x hx
    change x ∈ next (terms k) :: terms k at hx
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨k + 2, (a_next k).trans h.symm⟩
    · exact ih x h

private theorem a_positive (i : ℕ) (hi : 1 ≤ i) :
    0 < a i := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero =>
      change 0 < a 1
      rw [a_one]
      decide
    | succ i =>
      change 0 < a (i + 2)
      rw [a_next]
      exact (next_spec (terms i)).1

private theorem earlier_ne_later (i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) :
    a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => omega
    | succ j =>
      have hm := a_mem_terms i j hi (by omega)
      intro he
      change a i = a (j + 2) at he
      apply (next_spec (terms j)).2.1
      rw [← a_next j, ← he]
      exact hm

theorem OMA.solution : OMA.R_oeis_a296615_R1.H1 := by
  unfold OMA.R_oeis_a296615_R1.H1
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change 1 ≤ i at hi
    change 1 ≤ a i
    exact a_positive i hi
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact earlier_ne_later i j hi hlt he
    · exact earlier_ne_later j i hj hgt he.symm
  · intro n m hn hm hmissing hc
    cases n with
    | zero => omega
    | succ k =>
      change a (k + 2) ≤ m
      rw [a_next, next]
      apply Nat.sInf_le
      change 0 < m ∧ m ∉ terms k ∧
        ∃ j : ℕ, (terms k).headD 0 ^^^ m = j ^ 3
      refine ⟨by omega, ?_, ?_⟩
      · intro hmem
        exact hmissing (terms_mem_range k m hmem)
      · rw [a_head] at hc
        exact hc
