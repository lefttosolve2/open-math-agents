import OMAReductions.R_oeis_a154404_R1

-- Credit: @IgorShishkin12

open OMA.S_oeis_a154404

namespace OMA.A154404

/-- Trial-division primality test (`Nat.Prime` itself is not kernel-reducible). -/
private def allUp (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => f d && allUp f k (d + 1)

private theorem allUp_iff (f : ℕ → Bool) (k d : ℕ) :
    allUp f k d = true ↔ ∀ j, d ≤ j → j < d + k → f j = true := by
  induction k generalizing d with
  | zero =>
    simp only [allUp, true_iff]
    intro j h1 h2
    omega
  | succ k ih =>
    simp only [allUp, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact h1
      · exact h2 j hlt (by omega)
    · intro h
      refine ⟨h d le_rfl (by omega), fun j hj1 hj2 => h j (by omega) (by omega)⟩

private def P (n : ℕ) : Bool :=
  decide (2 ≤ n) && allUp (fun d => decide (d < 2 ∨ n < d * d ∨ ¬ d ∣ n)) (n + 1) 0

private theorem P_iff (n : ℕ) : P n = true ↔ Nat.Prime n := by
  simp only [P, Bool.and_eq_true, decide_eq_true_eq, allUp_iff]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm hle hdv => ?_⟩
    have hsq : m * m ≤ n := Nat.le_sqrt.1 hle
    have hmn : m ≤ n := le_trans (by nlinarith) hsq
    rcases h m (by omega) (by omega) with h1 | h1 | h1
    · omega
    · nlinarith
    · exact h1 hdv
  · intro hp
    refine ⟨hp.two_le, fun d _ hd => ?_⟩
    rcases lt_or_ge d 2 with h | h
    · exact Or.inl h
    · rcases lt_or_ge n (d * d) with h | h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr fun hdv => ?_)
        have h1 := (Nat.prime_def.mp hp).2 d hdv
        have h2 := hp.two_le
        rcases h1 with rfl | rfl <;> nlinarith

/-- For every `n` with `5 ≤ n ≤ 200` a triple `(p, s, t)` with `p + F s + C t = n`. -/
private def witness : List (ℕ × ℕ × ℕ) :=
  [  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 2, 1), (3, 2, 2), (3, 3, 2),
  (3, 4, 2), (3, 2, 3), (3, 3, 3), (3, 4, 3), (3, 6, 1), (3, 5, 3), (5, 6, 1), (5, 5, 3),
  (3, 6, 3), (3, 7, 1), (3, 2, 4), (3, 3, 4), (3, 4, 4), (3, 7, 3), (3, 5, 4), (5, 7, 3),
  (5, 5, 4), (3, 6, 4), (3, 8, 2), (5, 6, 4), (5, 8, 2), (3, 8, 3), (3, 7, 4), (5, 8, 3),
  (5, 7, 4), (7, 8, 3), (7, 7, 4), (13, 6, 4), (13, 8, 2), (11, 8, 3), (3, 8, 4), (3, 9, 2),
  (5, 8, 4), (5, 9, 2), (3, 9, 3), (7, 9, 2), (5, 9, 3), (19, 8, 3), (3, 2, 5), (3, 3, 5),
  (3, 4, 5), (5, 3, 5), (3, 5, 5), (3, 9, 4), (5, 5, 5), (3, 6, 5), (7, 5, 5), (5, 6, 5),
  (11, 4, 5), (7, 6, 5), (3, 7, 5), (3, 10, 1), (3, 10, 2), (5, 10, 1), (5, 10, 2), (3, 10, 3),
  (7, 10, 2), (5, 10, 3), (3, 8, 5), (7, 10, 3), (5, 8, 5), (13, 10, 1), (7, 8, 5), (11, 10, 3),
  (3, 10, 4), (13, 10, 3), (5, 10, 4), (19, 10, 1), (7, 10, 4), (17, 10, 3), (23, 7, 5), (3, 9, 5),
  (11, 10, 4), (5, 9, 5), (13, 10, 4), (7, 9, 5), (29, 7, 5), (29, 10, 1), (17, 10, 4), (11, 9, 5),
  (19, 10, 4), (13, 9, 5), (43, 5, 5), (31, 10, 3), (23, 10, 4), (3, 11, 1), (3, 11, 2), (5, 11, 1),
  (5, 11, 2), (3, 11, 3), (7, 11, 2), (5, 11, 3), (3, 10, 5), (7, 11, 3), (5, 10, 5), (13, 11, 1),
  (7, 10, 5), (11, 11, 3), (3, 11, 4), (13, 11, 3), (5, 11, 4), (19, 11, 1), (7, 11, 4), (17, 11, 3),
  (43, 10, 4), (19, 11, 3), (11, 11, 4), (59, 10, 1), (13, 11, 4), (23, 11, 3), (61, 10, 2), (29, 11, 1),
  (17, 11, 4), (31, 11, 1), (19, 11, 4), (29, 11, 3), (61, 8, 5), (31, 11, 3), (23, 11, 4), (37, 11, 1),
  (31, 10, 5), (53, 9, 5), (61, 10, 4), (37, 11, 3), (29, 11, 4), (43, 11, 1), (3, 11, 5), (41, 11, 3),
  (3, 2, 6), (3, 3, 6), (3, 4, 6), (5, 3, 6), (3, 5, 6), (7, 3, 6), (5, 5, 6), (3, 6, 6),
  (7, 5, 6), (5, 6, 6), (11, 4, 6), (7, 6, 6), (3, 7, 6), (3, 12, 2), (5, 7, 6), (5, 12, 2),
  (3, 12, 3), (7, 12, 2), (5, 12, 3), (61, 11, 3), (3, 8, 6), (11, 12, 2), (5, 8, 6), (13, 12, 2),
  (7, 8, 6), (3, 12, 4), (13, 12, 3), (5, 12, 4), (11, 8, 6), (7, 12, 4), (13, 8, 6), (73, 11, 3),
  (19, 12, 3), (3, 9, 6), (17, 8, 6), (5, 9, 6), (19, 8, 6), (7, 9, 6), (29, 7, 6), (17, 12, 4),
  (23, 8, 6), (11, 9, 6), (29, 12, 3), (13, 9, 6), (31, 12, 3), (23, 12, 4), (29, 8, 6), (17, 9, 6),
  (31, 8, 6), (19, 9, 6), (37, 12, 3), (29, 12, 4), (43, 7, 6), (3, 12, 5), (3, 10, 6), (5, 12, 5),
  (5, 10, 6), (7, 12, 5), (7, 10, 6), (29, 9, 6), (43, 8, 6), (11, 12, 5), (11, 10, 6), (13, 12, 5),
  (13, 10, 6)]

/-- `Nat.fib` on the indices that occur in `witness`. -/
private def fibT : List ℕ := [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144]

/-- `catalan` on the indices that occur in `witness`. -/
private def catT : List ℕ := [1, 1, 2, 5, 14, 42, 132]

set_option maxRecDepth 200000 in
private theorem fibT_spec (s : Fin 13) : Nat.fib s.val = fibT.getD s.val 0 := by
  revert s
  decide +kernel

set_option maxRecDepth 200000 in
private theorem catT_spec (t : Fin 7) : catalan t.val = catT.getD t.val 0 := by
  revert t
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem witness_spec (n : Fin 201) (h : 4 < n.val) :
    let w := witness.getD n.val (0, 0, 0)
    P w.1 = true ∧ w.1 % 2 = 1 ∧ w.1 + fibT.getD w.2.1 0 + catT.getD w.2.2 0 = n.val ∧
    w.1 < n.val + 1 ∧ w.2.1 < 13 ∧ 2 ≤ w.2.1 ∧ w.2.1 ≤ n.val + 1 ∧
    1 ≤ w.2.2 ∧ w.2.2 < 7 ∧ w.2.2 ≤ n.val := by
  revert n h
  decide +kernel

end OMA.A154404

open OMA.A154404

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n hn h4
  have hw := witness_spec ⟨n, by omega⟩ h4
  dsimp only at hw
  obtain ⟨hp, ho, heq, h1, hs13, h2, h3, h4', ht7, h5⟩ := hw
  have hfib : Nat.fib (witness.getD n (0, 0, 0)).2.1 =
      fibT.getD (witness.getD n (0, 0, 0)).2.1 0 := fibT_spec ⟨_, hs13⟩
  have hcat : catalan (witness.getD n (0, 0, 0)).2.2 =
      catT.getD (witness.getD n (0, 0, 0)).2.2 0 := catT_spec ⟨_, ht7⟩
  refine Finset.card_pos.mpr ⟨(witness.getD n (0, 0, 0)), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨h1, ⟨h2, h3⟩, ⟨h4', h5⟩⟩, (P_iff _).1 hp, ?_, ?_⟩
  · refine ⟨(witness.getD n (0, 0, 0)).1 / 2, ?_⟩
    omega
  · rw [hfib, hcat]
    exact heq

