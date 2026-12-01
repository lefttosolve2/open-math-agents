import OMAStatements.S_oeis_a350694

-- Reduction oeis-a350694.R1 of A350694: n = p * q + r with p, q, r and p + q + r all prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a350694_R1

/-- Every even number outside the eight listed ones has such a representation (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (0 < n ∧ Even n ∧ ¬ _root_.OMA.S_oeis_a350694.IsTerm n) → (n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 10 ∨ n = 12 ∨ n = 30 ∨ n = 48 ∨ n = 60)

/-- None of the eight listed numbers has one (a finite check: r is determined by p and q, and
p * q <= n with p <= q bounds both factors). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 10 ∨ n = 12 ∨ n = 30 ∨ n = 48 ∨ n = 60) → (0 < n ∧ Even n ∧ ¬ _root_.OMA.S_oeis_a350694.IsTerm n)

/-- r is determined by p and q, and the representation is symmetric in p and q, so the search
needs only the ordered pairs with p <= q. -/
lemma bridge {n : ℕ}
    (hb : ∀ p q : ℕ, 2 ≤ p → p ≤ q → p * q ≤ n →
      ¬ (p.Prime ∧ q.Prime ∧ (n - p * q).Prime ∧ (p + q + (n - p * q)).Prime)) :
    ¬ _root_.OMA.S_oeis_a350694.IsTerm n := by
  rintro ⟨p, q, r, hp, hq, hr, hs, h⟩
  have hcomm : n = r + p * q := by rw [h]; exact Nat.add_comm _ _
  have hsub : n - p * q = r := Nat.sub_eq_of_eq_add hcomm
  have hle : p * q ≤ n := by rw [h]; exact Nat.le_add_right _ _
  rcases le_total p q with hpq | hpq
  · exact hb p q hp.two_le hpq hle
      ⟨hp, hq, by rw [hsub]; exact hr, by rw [hsub]; exact hs⟩
  · refine hb q p hq.two_le hpq ?_ ⟨hq, hp, ?_, ?_⟩
    · rw [Nat.mul_comm q p]; exact hle
    · rw [Nat.mul_comm q p, hsub]; exact hr
    · rw [Nat.mul_comm q p, hsub, Nat.add_comm q p]; exact hs

set_option maxHeartbeats 1000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p q hp2 hpq hpqn
    have hpb : p ≤ 1 := by nlinarith
    interval_cases p <;>
      (have hqb : q ≤ 1 := by omega) <;>
      interval_cases q <;>
      first
        | omega
        | norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p q hp2 hpq hpqn
    have hpb : p ≤ 2 := by nlinarith
    interval_cases p <;>
      (have hqb : q ≤ 2 := by omega) <;>
      interval_cases q <;>
      first
        | omega
        | norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p q hp2 hpq hpqn
    have hpb : p ≤ 2 := by nlinarith
    interval_cases p <;>
      (have hqb : q ≤ 3 := by omega) <;>
      interval_cases q <;>
      first
        | omega
        | norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p q hp2 hpq hpqn
    have hpb : p ≤ 3 := by nlinarith
    interval_cases p <;>
      (have hqb : q ≤ 5 := by omega) <;>
      interval_cases q <;>
      first
        | omega
        | norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p q hp2 hpq hpqn
    have hpb : p ≤ 3 := by nlinarith
    interval_cases p <;>
      (have hqb : q ≤ 6 := by omega) <;>
      interval_cases q <;>
      first
        | omega
        | norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p q hp2 hpq hpqn
    have hpb : p ≤ 5 := by nlinarith
    interval_cases p <;>
      (have hqb : q ≤ 15 := by omega) <;>
      interval_cases q <;>
      first
        | omega
        | norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p q hp2 hpq hpqn
    have hpb : p ≤ 6 := by nlinarith
    interval_cases p <;>
      (have hqb : q ≤ 24 := by omega) <;>
      interval_cases q <;>
      first
        | omega
        | norm_num
  · refine ⟨by norm_num, by norm_num, bridge ?_⟩
    intro p q hp2 hpq hpqn
    have hpb : p ≤ 7 := by nlinarith
    interval_cases p <;>
      (have hqb : q ≤ 30 := by omega) <;>
      interval_cases q <;>
      first
        | omega
        | norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350694.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a350694_R1
