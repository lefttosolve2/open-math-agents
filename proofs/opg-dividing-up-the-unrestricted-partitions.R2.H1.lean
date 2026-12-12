import OMAReductions.R_opg_dividing_up_the_unrestricted_partitions_R2

/-!
# Gluing independent sign assignments by their divisor supports

Credit: @tyagishubham177

Any positive index at most N has at most one selected divisor.
All row indices used by a constraint at n are themselves divisors
of n, so they see a consistent local solution.
-/

theorem OMA.solution : OMA.R_opg_dividing_up_the_unrestricted_partitions_R2.H1 := by
  classical
  intro N Q C large cop loc x sx shared blocks
  let Hit := fun k : ℕ => ∃ q : ℕ, Q q ∧ q ≤ N ∧ q ∣ k
  let part := fun (q : ℕ) (hq : Q q) (le : q ≤ N) =>
    Classical.choose (blocks q hq le)
  have spec (q : ℕ) (hq : Q q) (le : q ≤ N) :
      (∀ k m, part q hq le k m = 1 ∨ part q hq le k m = -1) ∧
      (∀ k, ¬ q ∣ k → part q hq le k = x k) ∧
      (∀ n, 0 < n → n ≤ N → q ∣ n → C n (part q hq le)) :=
    Classical.choose_spec (blocks q hq le)
  let z := fun k : ℕ => if h : Hit k then
      part h.choose h.choose_spec.1 h.choose_spec.2.1 k
    else x k
  have unique (n a b : ℕ) (hn : 0 < n) (le : n ≤ N)
      (ha : Q a) (hb : Q b) (da : a ∣ n) (db : b ∣ n) : a = b := by
    by_contra ne
    have d := (cop a b ha hb ne).mul_dvd_of_dvd_of_dvd da db
    have h := (Nat.le_of_dvd hn d).trans le
    rcases le_total a b with ab | ba
    · exact (not_lt_of_ge ((Nat.mul_le_mul_left a ab).trans h)) (large a ha)
    · exact (not_lt_of_ge ((Nat.mul_le_mul_right b ba).trans h)) (large b hb)
  refine ⟨z, ?_, ?_⟩
  · intro k m
    by_cases h : Hit k
    · dsimp only [z]
      rw [dif_pos h]
      exact (spec h.choose h.choose_spec.1 h.choose_spec.2.1).1 k m
    · dsimp only [z]
      rw [dif_neg h]
      exact sx k m
  intro n hn le
  by_cases h : Hit n
  · obtain ⟨q, hq, hle, dq⟩ := h
    refine loc n hn le (part q hq hle) z ?_ ((spec q hq hle).2.2 n hn le dq)
    intro k dk
    by_cases hit : Hit k
    · have same := unique n hit.choose q hn le hit.choose_spec.1 hq
        (dvd_trans hit.choose_spec.2.2 dk) dq
      dsimp only [z]
      rw [dif_pos hit]
      subst q
      rfl
    · have nd : ¬ q ∣ k := fun d => hit ⟨q, hq, hle, d⟩
      dsimp only [z]
      rw [dif_neg hit]
      exact (spec q hq hle).2.1 k nd
  · refine loc n hn le x z ?_ (shared n hn le ?_)
    · intro k dk
      have miss : ¬ Hit k := by
        rintro ⟨q, hq, hle, d⟩
        exact h ⟨q, hq, hle, dvd_trans d dk⟩
      dsimp only [z]
      rw [dif_neg miss]
    · intro q hq d
      exact h ⟨q, hq, (Nat.le_of_dvd hn d).trans le, d⟩
