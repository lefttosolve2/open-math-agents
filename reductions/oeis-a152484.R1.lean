import OMAStatements.S_oeis_a152484

-- Reduction oeis-a152484.R1 of A152484: odd numbers that are not an even semiprime plus an
-- odd semiprime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a152484_R1

/-- Every odd number outside the eight listed ones is such a sum (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (Odd n ∧ ¬ ∃ a b : ℕ, Even a ∧ _root_.OMA.S_oeis_a152484.IsSemiprime a ∧ Odd b ∧ _root_.OMA.S_oeis_a152484.IsSemiprime b ∧
      n = a + b) →
      (n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 17 ∨ n = 33)

/-- None of the eight listed numbers is such a sum (a finite check: the even summand is at most
n, and the odd one is then determined). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 17 ∨ n = 33) →
    (Odd n ∧ ¬ ∃ a b : ℕ, Even a ∧ _root_.OMA.S_oeis_a152484.IsSemiprime a ∧ Odd b ∧ _root_.OMA.S_oeis_a152484.IsSemiprime b ∧
      n = a + b)

/-- The odd summand is determined by the even one, so the search needs only one variable. -/
lemma bridge {n : ℕ}
    (hb : ∀ a : ℕ, a ≤ n →
      ¬ (Even a ∧ _root_.OMA.S_oeis_a152484.IsSemiprime a ∧ Odd (n - a) ∧ _root_.OMA.S_oeis_a152484.IsSemiprime (n - a))) :
    ¬ ∃ a b : ℕ, Even a ∧ _root_.OMA.S_oeis_a152484.IsSemiprime a ∧ Odd b ∧ _root_.OMA.S_oeis_a152484.IsSemiprime b ∧
      n = a + b := by
  rintro ⟨a, b, hea, hsa, hob, hsb, h⟩
  have hle : a ≤ n := by omega
  have hsub : n - a = b := by omega
  refine hb a hle ⟨hea, hsa, ?_, ?_⟩
  · rw [hsub]; exact hob
  · rw [hsub]; exact hsb

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152484.IsSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152484.IsSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152484.IsSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152484.IsSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152484.IsSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152484.IsSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152484.IsSemiprime] <;> decide +kernel
  · refine ⟨by norm_num, bridge ?_⟩
    intro a ha
    interval_cases a <;> simp only [_root_.OMA.S_oeis_a152484.IsSemiprime] <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152484.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a152484_R1
