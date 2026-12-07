import OMAStatements.S_oeis_a297836

namespace A297836

/-- Advance one place, skipping a value already assigned to the other sequence. -/
noncomputable def B : ℕ → ℕ
  | 0 => 3
  | n + 1 => by
    classical
    exact B n + 1 + if ∃ j : Fin n,
      2 * B (j.val + 1) - B j.val + 3 * (j.val + 2) = B n + 1 then 1 else 0
termination_by n => n
decreasing_by all_goals omega

noncomputable def A : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * B (n + 1) - B n + 3 * (n + 2)

lemma b0 : B 0 = 3 := by rw [B]
lemma b1 : B 1 = 4 := by rw [B]; simp [b0]
lemma a2 : A 2 = 11 := by simp [A, b0, b1]

lemma step (n : ℕ) : B n < B (n + 1) ∧ B (n + 1) ≤ B n + 2 := by
  rw [B]
  split_ifs <;> omega

lemma bm : StrictMono B := strictMono_nat_of_lt_succ fun n => (step n).1

lemma ahead (n : ℕ) : B (n + 2) + 5 ≤ A (n + 2) := by
  rw [A]
  have := step n
  have := step (n + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

lemma gap (n : ℕ) : A (n + 2) + 3 ≤ A (n + 3) := by
  simp only [A]
  have := step n
  have := step (n + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

lemma am : StrictMono A := by
  apply strictMono_nat_of_lt_succ
  rintro (_ | _ | n)
  · decide
  · change 2 < A 2
    rw [a2]
    omega
  · have := gap n
    change A (n + 2) < A (n + 3)
    omega

lemma eqn (n : ℕ) (h : 2 ≤ n) :
    (A n : ℤ) = A 1 * B (n - 1) - A 0 * B (n - 2) + 3 * n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [A]
  have := step k
  omega

open scoped Classical

lemma advance (n : ℕ) : B (n + 1) = B n + 1 +
    (if B n + 1 ∈ Set.range A then 1 else 0) := by
  classical
  conv_lhs => rw [B]
  congr 1
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j.val + 2, hj⟩
  · rintro ⟨j, hj⟩
    have low := bm.monotone (Nat.zero_le n)
    rw [b0] at low
    rcases j with _ | j
    · change 1 = _ at hj
      omega
    rcases j with _ | k
    · change 2 = _ at hj
      omega
    change A (k + 2) = B n + 1 at hj
    have hk : k < n := by
      by_contra! hn
      have := bm.monotone (show n ≤ k + 2 by omega)
      have := ahead k
      omega
    exact ⟨⟨k, hk⟩, hj⟩

lemma apart (x : ℕ) (hx : 3 ≤ x) (ha : x ∈ Set.range A) : x + 1 ∉ Set.range A := by
  obtain ⟨i, rfl⟩ := ha
  rintro ⟨j, hj⟩
  have hij : i < j := am.lt_iff_lt.mp (by omega)
  rcases i with _ | i
  · change 3 ≤ 1 at hx
    omega
  rcases i with _ | k
  · change 3 ≤ 2 at hx
    omega
  have := gap k
  change A j = A (k + 2) + 1 at hj
  have := am.monotone (show k + 3 ≤ j by omega)
  omega

lemma small (j : ℕ) (h : A j ≤ 3) : A j = 1 ∨ A j = 2 := by
  rcases j with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have := am.monotone (show 2 ≤ k + 2 by omega)
    rw [a2] at this
    change A (k + 2) ≤ 3 at h
    omega

lemma complementary (x : ℕ) (hx : 1 ≤ x) : x ∈ Set.range B ↔ x ∉ Set.range A := by
  classical
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | zero =>
      rw [b0]
      rintro ⟨j, hj⟩
      have := small j (by omega)
      omega
    | succ i =>
      rw [advance]
      have := bm.monotone (Nat.zero_le i)
      rw [b0] at this
      split_ifs with h
      · exact apart _ (by omega) h
      · simpa using h
  · intro ha
    have low : 3 ≤ x := by
      by_contra! h
      interval_cases x
      · exact ha ⟨0, rfl⟩
      · exact ha ⟨1, rfl⟩
    have H : ∃ k, x ≤ B k := ⟨x, bm.id_le x⟩
    have upper := Nat.find_spec H
    generalize e : Nat.find H = k at upper
    refine ⟨k, ?_⟩
    cases k with
    | zero => rw [b0] at upper ⊢; omega
    | succ i =>
      have prev : ¬ x ≤ B i := Nat.find_min H (by omega)
      rw [advance] at upper ⊢
      split_ifs at * with hit
      · have : x ≠ B i + 1 := fun e => ha (e ▸ hit)
        omega
      · omega

end A297836

open OMA.S_oeis_a297836 A297836 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a297836.main) := by
  intro H
  have sol : IsSolution A B := ⟨rfl, rfl, b0, b1, eqn, am, bm, complementary⟩
  have bound := H A B sol 2 (by decide)
  rw [a2] at bound
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  push_cast at bound
  nlinarith
