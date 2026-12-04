import OMAStatements.S_oeis_a240714

-- Reduction oeis-a240714.R1 of A240714: even n with no two prime decompositions whose smaller
-- parts differ by 6 or by 12.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a240714_R1

/-- Every even number outside the fourteen listed ones does have such a pair (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ,
    (0 < n ∧ Even n ∧ ¬ ∃ p q : ℕ, _root_.OMA.S_oeis_a240714.IsSmallerPart n p ∧ _root_.OMA.S_oeis_a240714.IsSmallerPart n q ∧
      (q = p + 6 ∨ q = p + 12)) →
      (n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨
      n = 32 ∨ n = 68 ∨ n = 152 ∨ n = 458)

/-- None of the fourteen listed numbers has such a pair (a finite check: the smaller part p
satisfies 2 * p <= n, so each case is a handful of primality tests). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨
      n = 32 ∨ n = 68 ∨ n = 152 ∨ n = 458) →
    (0 < n ∧ Even n ∧ ¬ ∃ p q : ℕ, _root_.OMA.S_oeis_a240714.IsSmallerPart n p ∧ _root_.OMA.S_oeis_a240714.IsSmallerPart n q ∧
      (q = p + 6 ∨ q = p + 12))

/-- The second decomposition is determined by the first, so the search needs only one variable. -/
lemma bridge {n : ℕ}
    (hb : ∀ p : ℕ, 2 * p ≤ n →
      ¬ (_root_.OMA.S_oeis_a240714.IsSmallerPart n p ∧
        (_root_.OMA.S_oeis_a240714.IsSmallerPart n (p + 6) ∨ _root_.OMA.S_oeis_a240714.IsSmallerPart n (p + 12)))) :
    ¬ ∃ p q : ℕ, _root_.OMA.S_oeis_a240714.IsSmallerPart n p ∧ _root_.OMA.S_oeis_a240714.IsSmallerPart n q ∧
      (q = p + 6 ∨ q = p + 12) := by
  rintro ⟨p, q, hp, hq, hc⟩
  refine hb p hp.2.2 ⟨hp, ?_⟩
  rcases hc with rfl | rfl
  · exact Or.inl hq
  · exact Or.inr hq

set_option maxHeartbeats 1000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 1 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 2 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 3 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 4 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 5 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 6 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 7 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 8 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 9 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 10 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 16 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 34 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 76 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p hp
    have hpb : p ≤ 229 := by omega
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a240714.IsSmallerPart] <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240714.main := by
  intro h1 h2
  ext n
  simp only [_root_.OMA.S_oeis_a240714.terms, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a240714_R1
