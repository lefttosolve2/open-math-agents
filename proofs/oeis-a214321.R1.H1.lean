import OMAReductions.R_oeis_a214321_R1

-- Step oeis-a214321.R1.H1: hypothesis H1 of reduction oeis-a214321.R1
-- Credit: @umutakova7
-- H1 := {v : ℕ | v ≤ 933 ∧ ∃ i < 10003, a i = v} = known ∧   (a 10000%2=0 ∧ a (10000+1)%2=1 ∧ a (10000+2)%2=0)

namespace OMA.P_oeis_a214321_R1_H1

open OMA.S_oeis_a214321

/-- One step of the window `(a n, a (n+1), a (n+2))`. -/
def st (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.2.1, t.2.2, (t.2.2 + t.1) / Nat.gcd t.2.2 t.1)

theorem iter_eq (n : ℕ) : st^[n] (1, 1, 1) = (a n, a (n + 1), a (n + 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [st, Prod.mk.injEq, true_and]
    rfl

/-- The 57 listed values. -/
def knownL : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 17, 22, 25, 28, 36, 37, 38, 43, 44, 47, 49, 54, 57, 60, 65,
    70, 73, 75, 78, 80, 87, 105, 109, 112, 115, 137, 143, 147, 174, 179, 180, 184, 187, 206, 216,
    244, 253, 259, 295, 301, 334, 376, 393, 442, 727, 933]

theorem mem_known (v : ℕ) : v ∈ known ↔ v ∈ knownL := by
  simp [known, knownL]

/-- Walk `k` windows from `t`, checking every small first entry is listed. -/
def chk : ℕ → ℕ × ℕ × ℕ → Bool
  | 0, _ => true
  | k + 1, t => (decide (933 < t.1) || knownL.contains t.1) && chk k (st t)

theorem chk_sound : ∀ (k : ℕ) (t : ℕ × ℕ × ℕ), chk k t = true →
    ∀ i < k, (st^[i] t).1 ≤ 933 → (st^[i] t).1 ∈ knownL := by
  intro k
  induction k with
  | zero => intro t _ i hi; omega
  | succ k ih =>
    intro t h i hi hle
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem] at h
    cases i with
    | zero =>
      rcases h.1 with h1 | h1
      · simp at hle; omega
      · simpa using h1
    | succ i =>
      rw [Function.iterate_succ_apply] at hle ⊢
      exact ih (st t) h.2 i (by omega) hle

theorem chk_run : chk 10003 (1, 1, 1) = true := by
  decide +kernel

theorem witnesses : ∀ v ∈ knownL, ∃ i < 73, (st^[i] (1, 1, 1)).1 = v := by
  decide +kernel

theorem known_le : ∀ v ∈ knownL, v ≤ 933 := by
  decide +kernel

theorem parities :
    (st^[10000] (1, 1, 1)).1 % 2 = 0 ∧ (st^[10000] (1, 1, 1)).2.1 % 2 = 1 ∧
      (st^[10000] (1, 1, 1)).2.2 % 2 = 0 := by
  decide +kernel

end OMA.P_oeis_a214321_R1_H1

open OMA.S_oeis_a214321 OMA.P_oeis_a214321_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a214321_R1.H1 := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hv, i, hi, rfl⟩
      rw [mem_known]
      have h := chk_sound 10003 (1, 1, 1) chk_run i hi
      rw [iter_eq] at h
      exact h hv
    · intro hv
      rw [mem_known] at hv
      refine ⟨known_le v hv, ?_⟩
      obtain ⟨i, hi, he⟩ := witnesses v hv
      rw [iter_eq] at he
      exact ⟨i, by omega, he⟩
  · obtain ⟨p1, p2, p3⟩ := parities
    have e := iter_eq 10000
    have h1 : a 10000 = (st^[10000] (1, 1, 1)).1 := by rw [e]
    have h2 : a (10000 + 1) = (st^[10000] (1, 1, 1)).2.1 := by rw [e]
    have h3 : a (10000 + 2) = (st^[10000] (1, 1, 1)).2.2 := by rw [e]
    rw [h1, h2, h3]
    exact ⟨p1, p2, p3⟩
