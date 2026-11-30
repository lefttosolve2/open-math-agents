import OMAStatements.S_oeis_a167152

namespace Proof_S_oeis_a167152

open OMA.S_oeis_a167152 (digitSum Valid IsLexEarliest)

private lemma digitSum_step (m : ℕ) :
    digitSum m = m % 10 + digitSum (m / 10) := by
  by_cases hm : m = 0
  · subst m
    rfl
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm, List.sum_cons]

private lemma digitSum_append (q d : ℕ) (hd : d < 10) :
    digitSum (10 * q + d) = d + digitSum q := by
  have hmod : (10 * q + d) % 10 = d := by omega
  have hdiv : (10 * q + d) / 10 = q := by omega
  rw [digitSum_step (10 * q + d), hmod, hdiv]

private lemma digitSum_small {m : ℕ} (hm : m < 10) : digitSum m = m := by
  have hz : digitSum 0 = 0 := rfl
  simpa [hz] using digitSum_append 0 m hm

private lemma digitSum_le (m : ℕ) : digitSum m ≤ m :=
  Nat.digit_sum_le 10 m

private lemma digitSum_gap {m : ℕ} (hm : 10 ≤ m) : digitSum m + 9 ≤ m := by
  rw [digitSum_step m]
  have h := digitSum_le (m / 10)
  omega

private lemma exists_digitSum (s : ℕ) : ∃ m : ℕ, digitSum m = s := by
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨10 * m + 1, ?_⟩
    rw [digitSum_append _ _ (by decide), hm, Nat.add_comm]

private noncomputable def leastWithSum (s : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_digitSum s)

private lemma digitSum_leastWithSum (s : ℕ) : digitSum (leastWithSum s) = s := by
  classical
  exact Nat.find_spec (exists_digitSum s)

private lemma leastWithSum_le {s m : ℕ} (hm : digitSum m = s) : leastWithSum s ≤ m := by
  classical
  exact Nat.find_min' (exists_digitSum s) hm

private lemma leastWithSum_gap {s : ℕ} (hs : 10 ≤ s) : s + 9 ≤ leastWithSum s := by
  have he := digitSum_leastWithSum s
  have hl := digitSum_le (leastWithSum s)
  have hg := digitSum_gap (m := leastWithSum s) (by omega)
  omega

private lemma digitSum_lower_one (m : ℕ) (hm : 0 < digitSum m) :
    ∃ m' < m, digitSum m' + 1 = digitSum m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hstep := digitSum_step m
    by_cases hd : m % 10 = 0
    · have hq : 0 < digitSum (m / 10) := by omega
      have hlt : m / 10 < m := by
        have := digitSum_le m
        omega
      obtain ⟨q', hq', he⟩ := ih (m / 10) hlt hq
      refine ⟨10 * q' + 0, by omega, ?_⟩
      rw [digitSum_append _ _ (by decide)]
      omega
    · refine ⟨10 * (m / 10) + (m % 10 - 1), by omega, ?_⟩
      rw [digitSum_append _ _ (by omega)]
      omega

/-- Moving one unit of digit sum from the quotient to the units digit decreases the number. -/
private lemma leastWithSum_ends_in_nine {s : ℕ} (hs : 10 ≤ s) :
    leastWithSum s % 10 = 9 := by
  let m := leastWithSum s
  have hsum : digitSum m = s := digitSum_leastWithSum s
  have hstep := digitSum_step m
  change m % 10 = 9
  by_contra h
  have hq : 0 < digitSum (m / 10) := by omega
  obtain ⟨q', hq', he⟩ := digitSum_lower_one (m / 10) hq
  have hw : digitSum (10 * q' + (m % 10 + 1)) = s := by
    rw [digitSum_append _ _ (by omega)]
    omega
  have hmin : m ≤ 10 * q' + (m % 10 + 1) := leastWithSum_le hw
  omega

private def Earlier (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ a j = x

private lemma earlier_mono {a : ℕ → ℕ} {m n x : ℕ} (hmn : m ≤ n)
    (h : Earlier a m x) : Earlier a n x := by
  obtain ⟨j, hj, hjm, he⟩ := h
  exact ⟨j, hj, hjm.trans_le hmn, he⟩

private noncomputable def next (n : ℕ) (prev : List ℕ) : ℕ := by
  classical
  exact if n ≤ 9 then n
    else if n ∈ prev then leastWithSum n
    else if n + 1 ∈ prev then n + 2 else n + 1

private noncomputable def initialTerms : ℕ → List ℕ
  | 0 => []
  | n + 1 => next (n + 1) (initialTerms n) :: initialTerms n

private noncomputable def seq (n : ℕ) : ℕ :=
  next n (initialTerms (n - 1))

private lemma mem_prefix (n x : ℕ) :
    x ∈ initialTerms n ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ seq j = x := by
  induction n with
  | zero => simp [initialTerms]
  | succ n ih =>
    have hprefix : initialTerms (n + 1) = seq (n + 1) :: initialTerms n := by
      simp [initialTerms, seq]
    rw [hprefix, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, hjn, he⟩)
      · exact ⟨n + 1, by omega, le_rfl, h.symm⟩
      · exact ⟨j, hj, by omega, he⟩
    · rintro ⟨j, hj, hjn, he⟩
      by_cases h : j = n + 1
      · exact Or.inl (h ▸ he).symm
      · exact Or.inr ⟨j, hj, by omega, he⟩

private lemma mem_prefix_iff {n x : ℕ} (hn : 1 ≤ n) :
    x ∈ initialTerms (n - 1) ↔ Earlier seq n x := by
  rw [mem_prefix, Earlier]
  constructor
  · rintro ⟨j, hj, hlt, he⟩
    exact ⟨j, hj, by omega, he⟩
  · rintro ⟨j, hj, hlt, he⟩
    exact ⟨j, hj, by omega, he⟩

private lemma seq_small {n : ℕ} (hn : n ≤ 9) : seq n = n := by
  simp [seq, next, hn]

private lemma seq_forced {n : ℕ} (hn : 10 ≤ n) (h : Earlier seq n n) :
    seq n = leastWithSum n := by
  have hm := (mem_prefix_iff (n := n) (by omega)).2 h
  simp [seq, next, show ¬ n ≤ 9 by omega, hm]

private lemma seq_available {n : ℕ} (hn : 10 ≤ n) (h : ¬ Earlier seq n n) :
    seq n = n + 1 ↔ ¬ Earlier seq n (n + 1) := by
  have hiff (x : ℕ) : x ∈ initialTerms (n - 1) ↔ Earlier seq n x :=
    mem_prefix_iff (by omega)
  by_cases hs : Earlier seq n (n + 1)
  · simp [seq, next, show ¬ n ≤ 9 by omega, hiff, h, hs]
  · simp [seq, next, show ¬ n ≤ 9 by omega, hiff, h, hs]

private lemma seq_collision {n : ℕ} (hn : 10 ≤ n) (h : ¬ Earlier seq n n)
    (hs : Earlier seq n (n + 1)) : seq n = n + 2 := by
  have hiff (x : ℕ) : x ∈ initialTerms (n - 1) ↔ Earlier seq n x :=
    mem_prefix_iff (by omega)
  simp [seq, next, show ¬ n ≤ 9 by omega, hiff, h, hs]

private lemma seq_unforced_bounds {n : ℕ} (hn : 10 ≤ n) (h : ¬ Earlier seq n n) :
    n < seq n ∧ seq n ≤ n + 2 := by
  by_cases hs : Earlier seq n (n + 1)
  · rw [seq_collision hn h hs]
    omega
  · rw [(seq_available hn h).2 hs]
    omega

private lemma seq_unforced_digitSum_lt {n : ℕ} (hn : 10 ≤ n) (h : ¬ Earlier seq n n) :
    digitSum (seq n) < n := by
  obtain ⟨hlt, hle⟩ := seq_unforced_bounds hn h
  have hg := digitSum_gap (m := seq n) (by omega)
  omega

private lemma seq_strict {n : ℕ} (hn : 10 ≤ n) : n < seq n := by
  by_cases h : Earlier seq n n
  · rw [seq_forced hn h]
    have hg := leastWithSum_gap hn
    omega
  · exact (seq_unforced_bounds hn h).1

/-- If the current index is unused, any previously chosen value above it is forced.
The only way an unforced earlier step could reach that far is by already using the index. -/
private lemma earlier_large_ends_in_nine {n x : ℕ} (hfree : ¬ Earlier seq n n) (hx : n < x)
    (h : Earlier seq n x) : x % 10 = 9 := by
  obtain ⟨j, _, hjn, he⟩ := h
  by_cases hj : j ≤ 9
  · rw [seq_small hj] at he
    omega
  have hj10 : 10 ≤ j := by omega
  by_cases hf : Earlier seq j j
  · rw [← he, seq_forced hj10 hf, leastWithSum_ends_in_nine hj10]
  by_cases hs : Earlier seq j (j + 1)
  · rw [seq_collision hj10 hf hs] at he
    have hj1 : j + 1 = n := by omega
    rw [hj1] at hs
    exact (hfree (earlier_mono hjn.le hs)).elim
  · rw [(seq_available hj10 hf).2 hs] at he
    omega

private lemma seq_fresh (n : ℕ) : ¬ Earlier seq n (seq n) := by
  by_cases hn : n ≤ 9
  · rintro ⟨j, _, hjn, he⟩
    rw [seq_small hn, seq_small (n := j) (by omega)] at he
    omega
  have hn10 : 10 ≤ n := by omega
  by_cases hf : Earlier seq n n
  · rw [seq_forced hn10 hf]
    rintro ⟨j, _, hjn, he⟩
    have hg := leastWithSum_gap hn10
    by_cases hj : j ≤ 9
    · rw [seq_small hj] at he
      omega
    have hj10 : 10 ≤ j := by omega
    by_cases hjf : Earlier seq j j
    · rw [seq_forced hj10 hjf] at he
      have hs := congrArg digitSum he
      rw [digitSum_leastWithSum, digitSum_leastWithSum] at hs
      omega
    · have hle := (seq_unforced_bounds hj10 hjf).2
      omega
  by_cases hs : Earlier seq n (n + 1)
  · rw [seq_collision hn10 hf hs]
    intro ht
    have h9 := earlier_large_ends_in_nine hf (show n < n + 1 by omega) hs
    have h9' := earlier_large_ends_in_nine hf (show n < n + 2 by omega) ht
    omega
  · rwa [(seq_available hn10 hf).2 hs]

private lemma seq_valid : Valid seq := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    by_cases h : n ≤ 9
    · simpa only [seq_small h] using hn
    · have := seq_strict (n := n) (by omega)
      omega
  · intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (seq_fresh j ⟨i, hi, h, he⟩).elim
    · exact h
    · exact (seq_fresh i ⟨j, hj, h, he.symm⟩).elim
  · intro n hn
    by_cases h : n ≤ 9
    · simpa only [seq_small h] using (digitSum_small (m := n) (by omega)).symm
    have hlt := seq_strict (n := n) (by omega)
    have hmem : Earlier seq (seq n) (seq n) := ⟨n, hn, hlt, rfl⟩
    rw [seq_forced (by omega) hmem, digitSum_leastWithSum]

/-- An unused index below the current step cannot be chosen later, since its digit
sum condition already fails. This makes the local choices globally minimal. -/
private lemma seq_lex : IsLexEarliest seq := by
  refine ⟨seq_valid, ?_⟩
  intro b hb n hn agree
  obtain ⟨bpos, binj, beq⟩ := hb
  have hnew : ¬ Earlier seq n (b n) := by
    rintro ⟨j, hj, hjn, he⟩
    have hbjn : b j = b n := (agree j hj hjn).trans he
    have hjn' : j = n := binj hj hn hbjn
    omega
  by_cases hn9 : n ≤ 9
  · rw [seq_small hn9]
    by_contra! hlt
    exact hnew ⟨b n, bpos n hn, hlt, seq_small (by omega)⟩
  have hn10 : 10 ≤ n := by omega
  by_cases hf : Earlier seq n n
  · obtain ⟨j, hj, hjn, he⟩ := hf
    have hbjn : b j = n := (agree j hj hjn).trans he
    have hsum := beq j hj
    rw [hbjn] at hsum
    rw [seq_forced hn10 ⟨j, hj, hjn, he⟩]
    exact leastWithSum_le hsum.symm
  have hgt : n < b n := by
    rcases lt_trichotomy (b n) n with hlt | he | hgt
    · exfalso
      have hk := bpos n hn
      by_cases hk9 : b n ≤ 9
      · exact hnew ⟨b n, hk, hlt, seq_small hk9⟩
      by_cases hmem : Earlier seq (b n) (b n)
      · exact hnew (earlier_mono hlt.le hmem)
      have hsum : b n = digitSum (seq (b n)) :=
        (beq n hn).trans (congrArg digitSum (agree (b n) hk hlt))
      have hsmall := seq_unforced_digitSum_lt (by omega) hmem
      omega
    · have hsum : n = digitSum n := by simpa only [he] using beq n hn
      have hgap := digitSum_gap hn10
      omega
    · exact hgt
  by_cases hs : Earlier seq n (n + 1)
  · rw [seq_collision hn10 hf hs]
    have hne : b n ≠ n + 1 := by
      intro he
      exact hnew (he.symm ▸ hs)
    omega
  · rw [(seq_available hn10 hf).2 hs]
    omega

private lemma eq_seq {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ) (hn : 1 ≤ n) :
    a n = seq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm
      (ha.2 seq seq_valid n hn fun i hi hin => (ih i hin hi).symm)
      (seq_lex.2 a ha.1 n hn fun i hi hin => ih i hin hi)

end Proof_S_oeis_a167152

theorem OMA.solution : type_of% @OMA.S_oeis_a167152.main := by
  open Proof_S_oeis_a167152 in
  intro a ha n hn hfree
  have agree (j : ℕ) (hj : 1 ≤ j) : a j = seq j := eq_seq ha j hj
  have he (x : ℕ) : Earlier seq n x ↔ Earlier a n x := by
    constructor
    · rintro ⟨j, hj, hjn, he⟩
      exact ⟨j, hj, hjn, (agree j hj).trans he⟩
    · rintro ⟨j, hj, hjn, he⟩
      exact ⟨j, hj, hjn, (agree j hj).symm.trans he⟩
  have hfree' : ¬ Earlier seq n n := by
    intro h
    obtain ⟨j, hj, hjn, hjv⟩ := (he n).1 h
    exact hfree j hj hjn hjv
  rw [agree n (by omega)]
  constructor
  · intro h
    apply (seq_available hn hfree').2
    intro hs
    obtain ⟨j, hj, hjn, hjv⟩ := (he (n + 1)).1 hs
    exact h j hj hjn hjv
  · intro h
    exact seq_collision hn hfree' ((he (n + 1)).2 h)
