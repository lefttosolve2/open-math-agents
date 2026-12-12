import OMAReductions.R_oeis_a288424_R1_H2_R1

/-! Bounds for the prefix excess of the leading column. Inserting an omitted
value into a prefix gives one more distinct natural number and hence a
stronger lower bound on the sum.
Credit: @ssseeesss83 -/

open OMA.S_oeis_a288424 Finset

private abbrev rowStart (n : ℕ) := n * (n + 1) / 2

private lemma rowStart_succ (n : ℕ) : rowStart (n + 1) = rowStart n + (n + 1) := by
  unfold rowStart
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring]
  omega

private lemma rowStart_mono : StrictMono rowStart :=
  strictMono_nat_of_lt_succ fun n => by rw [rowStart_succ]; omega

private lemma first_position (n : ℕ) : pos (rowStart n) = (n, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have walk (k : ℕ) (hk : k ≤ n) : pos (rowStart n + k) = (n, k) := by
      induction k with
      | zero => simpa using ih
      | succ k ik =>
        rw [show rowStart n + (k + 1) = (rowStart n + k) + 1 by omega,
          pos, ik (by omega)]
        simp [nextPos, show k < n by omega]
    rw [rowStart_succ, show rowStart n + (n + 1) = rowStart n + n + 1 by omega,
      pos, walk n le_rfl]
    simp [nextPos]

private lemma history_contains {t u : ℕ} (h : t < u) :
    ((pos t).1, (pos t).2, val t) ∈ st u := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [st]
    by_cases ht : t = u
    · subst t
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private lemma values_bounded (l : List (ℕ × ℕ × ℕ)) :
    ∃ B : ℕ, ∀ e ∈ l, e.2.2 < B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons v l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨v.2.2 + 1 + B, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hin
    · omega
    · have := hB e hin
      omega

private lemma avoids_history (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ)
    (e : ℕ × ℕ × ℕ) (he : e ∈ l) (hline : onLine (e.1, e.2.1) p) :
    e.2.2 ≠ OMA.S_oeis_a288424.next l p := by
  obtain ⟨B, hB⟩ := values_bounded l
  have hne : {m : ℕ | ∀ e ∈ l, onLine (e.1, e.2.1) p → e.2.2 ≠ m}.Nonempty :=
    ⟨B, fun e he _ => (hB e he).ne⟩
  exact (Nat.sInf_mem hne) e he hline

private lemma column_ne {i j : ℕ} (h : i < j) : lead i ≠ lead j := by
  apply avoids_history (st (rowStart j)) (pos (rowStart j))
    ((pos (rowStart i)).1, (pos (rowStart i)).2, val (rowStart i))
    (history_contains (rowStart_mono h))
  rw [first_position, first_position]
  exact Or.inr (Or.inl rfl)

private lemma column_injective : Function.Injective lead := by
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (column_ne hij he).elim
  · exact hij
  · exact (column_ne hji he.symm).elim

private lemma least_sum (s : Finset ℕ) :
    (∑ i ∈ range s.card, i) ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => (Nat.lt_irrefl _) (hmax a h)
    have hsub : s ⊆ range a := fun x hx => mem_range.mpr (hmax x hx)
    have hcard : s.card ≤ a := by simpa using card_le_card hsub
    rw [card_insert_of_notMem ha, sum_range_succ, sum_insert ha]
    omega

private lemma prefix_nonnegative (N : ℕ) :
    0 ≤ ∑ k ∈ range N, ((lead k : ℤ) - k) := by
  have h := least_sum ((range N).image lead)
  rw [card_image_of_injective _ column_injective, card_range,
    sum_image (fun _ _ _ _ he => column_injective he)] at h
  rw [sum_sub_distrib, sub_nonneg]
  have hc : (↑(∑ k ∈ range N, k : ℕ) : ℤ) ≤
      (↑(∑ k ∈ range N, lead k : ℕ) : ℤ) := Int.ofNat_le.mpr h
  simpa only [Nat.cast_sum] using hc

theorem OMA.solution : OMA.R_oeis_a288424_R1_H2_R1.H1 := by
  intro n
  constructor
  · change (lead n : ℤ) - n ≤ ∑ k ∈ range (n + 1), ((lead k : ℤ) - k)
    rw [sum_range_succ]
    linarith [prefix_nonnegative n]
  · intro m hm
    let s := (range (n + 1)).image lead
    have hm' : m ∉ s := by
      intro hmem
      obtain ⟨i, hi, he⟩ := mem_image.mp hmem
      exact hm i (by have := mem_range.mp hi; omega) he
    have hx := least_sum (insert m s)
    rw [card_insert_of_notMem hm', sum_insert hm'] at hx
    dsimp only [s] at hx
    rw [card_image_of_injective _ column_injective, card_range, sum_range_succ,
      sum_image (fun _ _ _ _ he => column_injective he)] at hx
    have hc : (↑((∑ k ∈ range (n + 1), k) + (n + 1) : ℕ) : ℤ) ≤
        (↑(m + ∑ k ∈ range (n + 1), lead k : ℕ) : ℤ) := Int.ofNat_le.mpr hx
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one] at hc
    change (n : ℤ) + 1 - m ≤ ∑ k ∈ range (n + 1), ((lead k : ℤ) - k)
    rw [sum_sub_distrib]
    linarith
