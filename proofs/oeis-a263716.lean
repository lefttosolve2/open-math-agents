import OMAStatements.S_oeis_a263716

open OMA.S_oeis_a263716

private lemma seen_zero_mem : ∀ n : ℕ, 0 ∈ (traversal n).1
  | 0 => by simp [traversal]
  | n + 1 => by
    simp only [traversal]
    exact Finset.mem_insert_of_mem (seen_zero_mem n)

private lemma a_not_mem_seen : ∀ n : ℕ, a n ∉ (traversal n).1
  | 0 => by simp [a, traversal]
  | n + 1 => by
    simp only [a, traversal]
    split_ifs with h
    · exact Nat.find_spec (Infinite.exists_notMem_finset _)
    · exact h

private lemma a_mem_seen_of_lt : ∀ {k n : ℕ}, k < n → a k ∈ (traversal n).1
  | k, 0, h => absurd h (Nat.not_lt_zero k)
  | k, n + 1, h => by
    simp only [traversal]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact Finset.mem_insert_of_mem (a_mem_seen_of_lt hlt)
    · exact Finset.mem_insert_self (a k) _

private lemma mem_seen_iff_zero_or_prev :
    ∀ {n x : ℕ}, x ∈ (traversal n).1 → x = 0 ∨ ∃ k < n, a k = x
  | 0, x, hx => by
    simp only [traversal, Finset.mem_singleton] at hx
    exact Or.inl hx
  | n + 1, x, hx => by
    simp only [traversal, Finset.mem_insert] at hx
    rcases hx with rfl | hx'
    · exact Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩
    · rcases mem_seen_iff_zero_or_prev hx' with rfl | ⟨k, hk, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, rfl⟩

private lemma a_injective : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hmem : a i ∈ (traversal j).1 := a_mem_seen_of_lt hlt
    rw [hij] at hmem
    exact absurd hmem (a_not_mem_seen j)
  · rfl
  · have hmem : a j ∈ (traversal i).1 := a_mem_seen_of_lt hgt
    rw [← hij] at hmem
    exact absurd hmem (a_not_mem_seen i)

private lemma a_pos (n : ℕ) : 0 < a n := by
  have h0 : a n ≠ 0 := by
    intro h
    have hmem : 0 ∈ (traversal n).1 := seen_zero_mem n
    rw [← h] at hmem
    exact a_not_mem_seen n hmem
  omega

private lemma a_tendsto : Filter.Tendsto a Filter.atTop Filter.atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact a_injective.tendsto_cofinite

theorem OMA.solution : type_of% @OMA.S_oeis_a263716.main := by
  refine ⟨a_tendsto, ?_⟩
  intro hC
  refine ⟨a_injective, ?_⟩
  ext m
  simp only [Set.mem_range, Set.mem_Ioi]
  constructor
  · rintro ⟨n, rfl⟩
    exact a_pos n
  · intro hm
    by_contra hnot
    have hm_not_seen : ∀ n : ℕ, m ∉ (traversal n).1 := by
      intro n hmem
      rcases mem_seen_iff_zero_or_prev hmem with h0 | ⟨k, _, hk⟩
      · omega
      · exact hnot ⟨k, hk⟩
    obtain ⟨N0, hN0⟩ := Filter.tendsto_atTop_atTop.mp a_tendsto (m + 1)
    let N : ℕ := max N0 1
    have hN_ge : ∀ n : ℕ, N ≤ n → m < a n := by
      intro n hn
      have h1 : m + 1 ≤ a n := hN0 n (le_trans (le_max_left N0 1) hn)
      omega
    have hstep : ∀ n : ℕ, N ≤ n → a (n + 1) = step (a n) := by
      intro n hn
      have hnot_in : step (traversal n).2 ∉ insert (traversal n).2 (traversal n).1 := by
        intro hin
        have ha_eq : a (n + 1) = firstMissing (insert (traversal n).2 (traversal n).1) := by
          simp only [a, traversal, hin, ↓reduceIte]
        have hm_not : m ∉ insert (traversal n).2 (traversal n).1 := by
          have := hm_not_seen (n + 1)
          simpa only [traversal] using this
        have hle : firstMissing (insert (traversal n).2 (traversal n).1) ≤ m :=
          Nat.find_min' (Infinite.exists_notMem_finset _) hm_not
        have hlt : m < a (n + 1) := hN_ge (n + 1) (Nat.le_succ_of_le hn)
        omega
      simp only [a, traversal, hnot_in, ↓reduceIte]
    have hiter : ∀ t : ℕ, a (N + t) = step^[t] (a N) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [← Nat.add_assoc, hstep (N + t) (Nat.le_add_right N t), ih, Function.iterate_succ_apply']
    obtain ⟨t, ht⟩ := hC (a N) (a_pos N)
    have haNt : a (N + t) = a 0 := by
      rw [hiter t, ht]
      rfl
    have h0 : N + t = 0 := a_injective haNt
    have hN1 : 1 ≤ N := le_max_right N0 1
    omega
