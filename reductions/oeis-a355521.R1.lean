import OMAStatements.S_oeis_a355521

-- Reduction oeis-a355521.R1 of A355521: primes not of the form 2p + q with (2p^2 + q^2)/3 prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a355521_R1

/-- Every prime outside the ten listed ones has such a representation (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (n.Prime ∧ ¬ _root_.OMA.S_oeis_a355521.IsRepresentable n) →
      (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 13 ∨ n = 31 ∨ n = 37 ∨ n = 97 ∨ n = 211 ∨
      n = 271)

/-- None of the ten listed primes has one (a finite check: p determines both q = n - 2p and
r = (2p^2 + q^2)/3, and q >= 2 bounds p by (n - 2) / 2). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 13 ∨ n = 31 ∨ n = 37 ∨ n = 97 ∨ n = 211 ∨
      n = 271) →
    (n.Prime ∧ ¬ _root_.OMA.S_oeis_a355521.IsRepresentable n)

/-- The search needs one variable only: p determines q and r outright. -/
lemma bridge {n : ℕ}
    (hsearch : ∀ p : ℕ, 2 * p + 2 ≤ n → (2 * p ^ 2 + (n - 2 * p) ^ 2) % 3 = 0 →
      ¬ (p.Prime ∧ (n - 2 * p).Prime ∧
        ((2 * p ^ 2 + (n - 2 * p) ^ 2) / 3).Prime)) :
    ¬ _root_.OMA.S_oeis_a355521.IsRepresentable n := by
  rintro ⟨p, q, r, hp, hq, hr, h1, h2⟩
  have hq2 := hq.two_le
  have hqv : n - 2 * p = q := by omega
  have hb : 2 * p + 2 ≤ n := by omega
  have hdiv : (2 * p ^ 2 + q ^ 2) % 3 = 0 := by omega
  have hrv : (2 * p ^ 2 + q ^ 2) / 3 = r := by omega
  refine hsearch p hb ?_ ⟨hp, ?_, ?_⟩
  · rw [hqv]; exact hdiv
  · rw [hqv]; exact hq
  · rw [hqv, hrv]; exact hr

set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 0 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 0 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 1 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 2 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 5 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 14 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 17 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 47 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 104 := by omega
    interval_cases p <;> first | omega | norm_num
  · refine ⟨by norm_num, bridge ?_⟩
    intro p hb hdiv
    have hpb : p ≤ 134 := by omega
    interval_cases p <;> first | omega | norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355521.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a355521_R1
