import OMAStatements.S_oeis_a387682

-- Reduction oeis-a387682.R1 of A387682: a(1) = 1, a(2) = 2, a(3) = 4; for n > 3, a(n) is the smallest unused positive number that shares a factor with a(n-1) and a(n-2) i
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Call m "admissible at n" (n >= 3) when it satisfies the condition of the branch that produces a(n+1):
-- after a rise a(n-1) < a(n), m shares a factor with a(n) and with a(n-1); otherwise m is coprime to both.
-- H1 (well-definedness, provable): at every n >= 3 some unused positive m is admissible. Hence every new term is
--   a fresh positive value (the infimum of a nonempty set), which gives MapsTo and InjOn.
-- H2 (open dynamics): every m > 0 is admissible at infinitely many n. Usedness is ignored here.
-- `main` runs the mex induction. Once 1..m all occur at indices <= N, take an admissible n >= N for m + 1.
--   Either m + 1 already occurs, or it is the least unused admissible value and a(n+1) = m + 1.
-- Numerically (30000 terms, matching the OEIS data) H2 events keep occurring for every m tested (2..210).

namespace OMA.R_oeis_a387682_R1
open OMA.S_oeis_a387682

private theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

private theorem length_terms (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

private theorem rev_prefix (k : ℕ) :
    ∀ j, ∃ t : List ℕ, (terms (k + j)).reverse = (terms k).reverse ++ t := by
  intro j
  induction j with
  | zero => exact ⟨[], by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [next (terms (k + j))], ?_⟩
    rw [show k + (j + 1) = (k + j) + 1 by omega, terms_succ, List.reverse_cons, ht,
      List.append_assoc]

private theorem a_eq_getD {n k : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ k + 3) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  have ha : a n = (terms n).reverse.getD (n - 1) 0 := by
    unfold a
    rw [if_neg (by omega)]
  rw [ha]
  rcases le_total n k with h | h
  · obtain ⟨t, ht⟩ := rev_prefix n (k - n)
    rw [show n + (k - n) = k by omega] at ht
    rw [ht, List.getD_append _ _ _ _ (by rw [List.length_reverse, length_terms]; omega)]
  · obtain ⟨t, ht⟩ := rev_prefix k (n - k)
    rw [show k + (n - k) = n by omega] at ht
    rw [ht, List.getD_append _ _ _ _ (by rw [List.length_reverse, length_terms]; omega)]

private theorem a_succ4 (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [a_eq_getD (k := k + 1) (by omega) (by omega), terms_succ, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by rw [List.length_reverse, length_terms]; omega),
    List.length_reverse, length_terms, show k + 4 - 1 - (k + 3) = 0 by omega]
  rfl

private theorem a_one : a 1 = 1 := by
  rw [a_eq_getD (k := 0) (by norm_num) (by norm_num)]
  rfl

private theorem a_two : a 2 = 2 := by
  rw [a_eq_getD (k := 0) (by norm_num) (by norm_num)]
  rfl

private theorem a_three : a 3 = 4 := by
  rw [a_eq_getD (k := 0) (by norm_num) (by norm_num)]
  rfl

private theorem head_terms (k : ℕ) :
    (terms k).getD 0 0 = a (k + 3) ∧ (terms k).getD 1 0 = a (k + 2) := by
  induction k with
  | zero => exact ⟨by rw [a_three]; rfl, by rw [a_two]; rfl⟩
  | succ k ih =>
    rw [terms_succ]
    refine ⟨?_, ?_⟩
    · show next (terms k) = a (k + 1 + 3)
      rw [show k + 1 + 3 = k + 4 by omega, a_succ4]
    · show (terms k).getD 0 0 = a (k + 1 + 2)
      rw [show k + 1 + 2 = k + 3 by omega]
      exact ih.1

private theorem mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ j, 1 ≤ j ∧ j ≤ k + 3 ∧ a j = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      have h' : m = 4 ∨ m = 2 ∨ m = 1 := by simpa [terms] using h
      rcases h' with h' | h' | h'
      · exact ⟨3, by norm_num, by norm_num, by rw [a_three, h']⟩
      · exact ⟨2, by norm_num, by norm_num, by rw [a_two, h']⟩
      · exact ⟨1, by norm_num, by norm_num, by rw [a_one, h']⟩
    · rintro ⟨j, h1, h2, rfl⟩
      have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl | rfl
      · rw [a_one]; simp [terms]
      · rw [a_two]; simp [terms]
      · rw [a_three]; simp [terms]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, h1, h2, h3⟩)
      · exact ⟨k + 4, by omega, by omega, by rw [a_succ4, h]⟩
      · exact ⟨j, h1, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      by_cases hj : j = k + 4
      · left
        rw [← h3, hj, a_succ4]
      · right
        exact ⟨j, h1, by omega, h3⟩

/-- If `m` is unused and admissible at step `k`, the next term is a fresh positive value; if moreover every
smaller positive value is used, the next term is `m`. -/
private theorem next_spec (k m : ℕ) (hm0 : 0 < m) (hmnot : m ∉ terms k)
    (hcase : (a (k + 2) < a (k + 3) ∧ 1 < Nat.gcd m (a (k + 3)) ∧ 1 < Nat.gcd m (a (k + 2))) ∨
      (a (k + 3) ≤ a (k + 2) ∧ Nat.gcd m (a (k + 3)) = 1 ∧ Nat.gcd m (a (k + 2)) = 1)) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      ((∀ c, 0 < c → c < m → c ∈ terms k) → next (terms k) = m) := by
  obtain ⟨hx, hy⟩ := head_terms k
  unfold next
  rw [hx, hy]
  split_ifs with hrise
  · have hmem : m ∈ {c : ℕ | 0 < c ∧ c ∉ terms k ∧ 1 < Nat.gcd c (a (k + 3)) ∧
        1 < Nat.gcd c (a (k + 2))} := by
      rcases hcase with ⟨_, h1, h2⟩ | ⟨hfall, _, _⟩
      · exact ⟨hm0, hmnot, h1, h2⟩
      · omega
    have hin := Nat.sInf_mem ⟨m, hmem⟩
    refine ⟨hin.1, hin.2.1, fun hbelow => ?_⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨m, hmem⟩
    intro c hc
    by_contra hlt
    exact hc.2.1 (hbelow c hc.1 (by omega))
  · have hmem : m ∈ {c : ℕ | 0 < c ∧ c ∉ terms k ∧ Nat.gcd c (a (k + 3)) = 1 ∧
        Nat.gcd c (a (k + 2)) = 1} := by
      rcases hcase with ⟨hr, _, _⟩ | ⟨_, h1, h2⟩
      · exact absurd hr hrise
      · exact ⟨hm0, hmnot, h1, h2⟩
    have hin := Nat.sInf_mem ⟨m, hmem⟩
    refine ⟨hin.1, hin.2.1, fun hbelow => ?_⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨m, hmem⟩
    intro c hc
    by_contra hlt
    exact hc.2.1 (hbelow c hc.1 (by omega))

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ m : ℕ, 0 < m ∧ (∀ j : ℕ, 1 ≤ j → j ≤ n → a j ≠ m) ∧
    ((a (n - 1) < a n ∧ 1 < Nat.gcd m (a n) ∧ 1 < Nat.gcd m (a (n - 1))) ∨
      (a n ≤ a (n - 1) ∧ Nat.gcd m (a n) = 1 ∧ Nat.gcd m (a (n - 1)) = 1))

def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ≤ n ∧
    ((a (n - 1) < a n ∧ 1 < Nat.gcd m (a n) ∧ 1 < Nat.gcd m (a (n - 1))) ∨
      (a n ≤ a (n - 1) ∧ Nat.gcd m (a n) = 1 ∧ Nat.gcd m (a (n - 1)) = 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387682.main := by
  intro h1 h2
  have hnext : ∀ k, 0 < next (terms k) ∧ next (terms k) ∉ terms k := by
    intro k
    obtain ⟨m, hm0, hmnot, hcase⟩ := h1 (k + 3) (by omega)
    have hmnot' : m ∉ terms k := by
      rw [mem_terms]
      rintro ⟨j, hj1, hj2, hj3⟩
      exact hmnot j hj1 hj2 hj3
    rw [show k + 3 - 1 = k + 2 by omega] at hcase
    obtain ⟨hpos, hfresh, -⟩ := next_spec k m hm0 hmnot' hcase
    exact ⟨hpos, hfresh⟩
  have hfresh : ∀ n n', 1 ≤ n → n < n' → a n ≠ a n' := by
    intro n n' hn hlt heq
    by_cases h4 : 4 ≤ n'
    · obtain ⟨k, rfl⟩ : ∃ k, n' = k + 4 := ⟨n' - 4, by omega⟩
      rw [a_succ4] at heq
      apply (hnext k).2
      rw [← heq, mem_terms]
      exact ⟨n, hn, by omega, rfl⟩
    · have hcases : (n = 1 ∧ n' = 2) ∨ (n = 1 ∧ n' = 3) ∨ (n = 2 ∧ n' = 3) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [a_one, a_two] at heq; omega
      · rw [a_one, a_three] at heq; omega
      · rw [a_two, a_three] at heq; omega
  have hbound : ∀ m, ∃ N, ∀ c, 1 ≤ c → c ≤ m → ∃ j, 1 ≤ j ∧ j ≤ N ∧ a j = c := by
    intro m
    induction m with
    | zero => exact ⟨0, fun c h1 h2 => by omega⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hNn, hn3, hcase⟩ := h2 (m + 1) (by omega) N
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [show k + 3 - 1 = k + 2 by omega] at hcase
      by_cases hin : ∃ j, 1 ≤ j ∧ j ≤ k + 3 ∧ a j = m + 1
      · refine ⟨k + 3, fun c hc1 hc2 => ?_⟩
        rcases Nat.lt_or_ge c (m + 1) with hlt | hge
        · obtain ⟨j, hj1, hj2, hj3⟩ := hN c hc1 (by omega)
          exact ⟨j, hj1, by omega, hj3⟩
        · obtain ⟨j, hj1, hj2, hj3⟩ := hin
          exact ⟨j, hj1, hj2, by rw [hj3]; omega⟩
      · have hnot : m + 1 ∉ terms k := by
          rw [mem_terms]
          exact hin
        have hbelow : ∀ c, 0 < c → c < m + 1 → c ∈ terms k := by
          intro c hc0 hc
          obtain ⟨j, hj1, hj2, hj3⟩ := hN c hc0 (by omega)
          rw [mem_terms]
          exact ⟨j, hj1, by omega, hj3⟩
        have hval : next (terms k) = m + 1 :=
          (next_spec k (m + 1) (by omega) hnot hcase).2.2 hbelow
        refine ⟨k + 4, fun c hc1 hc2 => ?_⟩
        rcases Nat.lt_or_ge c (m + 1) with hlt | hge
        · obtain ⟨j, hj1, hj2, hj3⟩ := hN c hc1 (by omega)
          exact ⟨j, hj1, by omega, hj3⟩
        · exact ⟨k + 4, by omega, le_rfl, by rw [a_succ4, hval]; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with h | h | h | h
    · rw [h, a_one]
    · rw [h, a_two]
      norm_num
    · rw [h, a_three]
      norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [a_succ4]
      exact (hnext k).1
  · intro n hn n' hn' heq
    simp only [Set.mem_setOf_eq] at hn hn'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hfresh n n' hn hlt heq
    · exact hfresh n' n hn' hlt heq.symm
  · intro m hm
    simp only [Set.mem_setOf_eq] at hm
    obtain ⟨N, hN⟩ := hbound m
    obtain ⟨j, hj1, -, hj3⟩ := hN m hm le_rfl
    exact ⟨j, hj1, hj3⟩

end OMA.R_oeis_a387682_R1
