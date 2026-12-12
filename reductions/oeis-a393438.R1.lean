import OMAStatements.S_oeis_a393438

-- Reduction oeis-a393438.R1 of A393438: Let x = smallest even number missing from A390314 after A390314(n) has been found; a(n) = x/2.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a393438_R1

open OMA.S_oeis_a393438

private theorem initial_choice : next (pre 0) = 2 := by
  let choices := {m : ℕ | 0 < m ∧ m ∉ pre 0 ∧
    ((pre 0).sum + m).Coprime ((pre 0).prod * m)}
  have h2 : 2 ∈ choices := by decide
  have hmem : next (pre 0) ∈ choices := Nat.sInf_mem ⟨2, h2⟩
  have hle : next (pre 0) ≤ 2 := Nat.sInf_le h2
  obtain ⟨hpos, hnot, _⟩ := hmem
  have hne : next (pre 0) ≠ 1 := by simpa [pre] using hnot
  omega

private theorem eligible_power {L : List ℕ} (hc : L.sum.Coprime L.prod)
    (hp : 2 ≤ L.prod) :
    ∃ m : ℕ, 0 < m ∧ m ∉ L ∧ (L.sum + m).Coprime (L.prod * m) := by
  let m := L.prod ^ (L.sum + 1)
  have hlarge : L.sum < m := calc
    L.sum < L.sum + 1 := by omega
    _ < 2 ^ (L.sum + 1) := Nat.lt_two_pow_self
    _ ≤ m := Nat.pow_le_pow_left hp _
  have hcoprod : (L.sum + m).Coprime L.prod := by
    rw [show m = L.prod ^ L.sum * L.prod by simp [m, pow_succ]]
    exact (Nat.coprime_add_mul_right_left _ _ _).2 hc
  have hcom : (L.sum + m).Coprime m :=
    Nat.coprime_add_self_left.2 (hc.pow_right _)
  exact ⟨m, by omega, fun h => (not_le_of_gt hlarge) (List.le_sum_of_mem h),
    hcoprod.mul_right hcom⟩

private theorem next_mem_choices {L : List ℕ}
    (hex : ∃ m : ℕ, 0 < m ∧ m ∉ L ∧ (L.sum + m).Coprime (L.prod * m)) :
    0 < next L ∧ next L ∉ L ∧ (L.sum + next L).Coprime (L.prod * next L) := by
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧
    (L.sum + m).Coprime (L.prod * m)}) hex

private theorem prefix_invariant (n : ℕ) :
    (pre (n + 1)).sum.Coprime (pre (n + 1)).prod ∧ 2 ≤ (pre (n + 1)).prod := by
  induction n with
  | zero =>
    rw [zero_add, pre, initial_choice]
    decide
  | succ n ih =>
    have hnext := next_mem_choices (eligible_power ih.1 ih.2)
    rw [show pre (n + 1 + 1) = pre (n + 1) ++ [next (pre (n + 1))] from rfl]
    simpa only [List.sum_append, List.sum_cons, List.sum_nil, add_zero,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one] using
      And.intro hnext.2.2 (ih.2.trans (Nat.le_mul_of_pos_right _ hnext.1))

private theorem next_unused (n : ℕ) : next (pre n) ∉ pre n := by
  cases n with
  | zero =>
    rw [initial_choice]
    decide
  | succ n =>
    exact (next_mem_choices (eligible_power (prefix_invariant n).1 (prefix_invariant n).2)).2.1

private theorem prefix_mono {i j : ℕ} (h : i ≤ j) : pre i ⊆ pre j := by
  induction h with
  | refl => exact fun _ hmem => hmem
  | step _ ih => exact fun _ hmem => List.mem_append_left _ (ih hmem)

private theorem next_ne_of_lt {i j : ℕ} (h : i < j) : next (pre i) ≠ next (pre j) := by
  have hmem : next (pre i) ∈ pre (i + 1) := List.mem_append_right _ (by simp)
  have hj := prefix_mono (Nat.succ_le_of_lt h) hmem
  intro heq
  exact next_unused j (heq ▸ hj)

private theorem next_injective : Function.Injective (fun n => next (pre n)) := by
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact (next_ne_of_lt h heq).elim
  · exact h
  · exact (next_ne_of_lt h heq.symm).elim

private theorem prefix_length (n : ℕ) : (pre n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pre, List.length_append, List.length_cons, List.length_nil, ih]

private theorem b_step (n : ℕ) : b (n + 2) = next (pre n) := by
  unfold b
  rw [if_neg (by omega), show n + 2 - 1 = n + 1 by omega, pre]
  rw [List.getD_append _ _ _ _ (by simp [prefix_length])]
  rw [pre, List.getD_append_right _ _ _ _ (by simp [prefix_length])]
  simp [prefix_length]

private theorem occurs_of_prefix {m n : ℕ} (hm : m ∈ pre n) :
    ∃ k : ℕ, 1 ≤ k ∧ b k = m := by
  induction n with
  | zero =>
      have h : m = 1 := by simpa [pre] using hm
      exact ⟨1, le_rfl, by rw [h]; rfl⟩
  | succ n ih =>
      rcases List.mem_append.mp hm with h | h
      · exact ih h
      · exact ⟨n + 2, by omega, (b_step n).trans (List.mem_singleton.mp h).symm⟩

private theorem eventual_obstruction {m : ℕ} (hm : 0 < m)
    (hmissing : ¬ ∃ k : ℕ, 1 ≤ k ∧ b k = m) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ ((pre n).sum + m).Coprime ((pre n).prod * m) := by
  have hfinite : {n : ℕ | next (pre n) ≤ m}.Finite :=
    (Set.finite_Iic m).preimage next_injective.injOn
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  refine ⟨B + 1, fun n hn hc => ?_⟩
  have hnot : m ∉ pre n := fun h => hmissing (occurs_of_prefix h)
  have hchoice : m ∈ {t : ℕ | 0 < t ∧ t ∉ pre n ∧
      ((pre n).sum + t).Coprime ((pre n).prod * t)} := ⟨hm, hnot, hc⟩
  have hle : next (pre n) ≤ m := Nat.sInf_le hchoice
  have hbound : n ≤ B := hB hle
  omega

/-- For each positive even shift, arbitrarily late shifted prefix sums avoid any fixed
initial segment of the primes. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Even m → ∀ B N : ℕ, ∃ n ≥ N,
    ∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (pre n).sum + m

/-- If a positive even shift is eventually obstructed at every step, bounded primes
already witness the persistent obstruction. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Even m →
    (∃ N : ℕ, ∀ n ≥ N, ¬ ((pre n).sum + m).Coprime ((pre n).prod * m)) →
    ∃ B N : ℕ, ∀ n ≥ N, ∃ p : ℕ,
      p.Prime ∧ p ≤ B ∧ p ∣ (pre n).sum + m ∧ p ∣ (pre n).prod * m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393438.main := by
  intro hAvoid hBound m hm heven
  by_contra hmissing
  obtain ⟨B, N, hCover⟩ := hBound m hm heven (eventual_obstruction hm hmissing)
  obtain ⟨n, hn, hGood⟩ := hAvoid m hm heven B N
  obtain ⟨p, hp, hpB, hpSum, _⟩ := hCover n hn
  exact hGood p hp hpB hpSum

end OMA.R_oeis_a393438_R1
