import OMAReductions.R_oeis_a401314_R1

open OMA.S_oeis_a401314

private def dropsOrTwo (n : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (y = 2 ∨ (y % 2 = 0 ∧ y < 2 * n))
  | fuel + 1, y =>
    if y = 2 ∨ (y % 2 = 0 ∧ y < 2 * n) then true
    else dropsOrTwo n fuel (step y)

private lemma dropsOrTwo_sound (n : ℕ) : ∀ (fuel y : ℕ),
    dropsOrTwo n fuel y = true →
    ∃ k : ℕ, step^[k] y = 2 ∨ (step^[k] y % 2 = 0 ∧ step^[k] y < 2 * n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y h
    simp only [dropsOrTwo, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | succ f ih =>
    intro y h
    simp only [dropsOrTwo] at h
    split_ifs at h with hcond
    · exact ⟨0, hcond⟩
    · obtain ⟨k, hres⟩ := ih (step y) h
      refine ⟨k + 1, ?_⟩
      rwa [Function.iterate_succ_apply]

private def checkAll : ℕ → Bool
  | 0 => dropsOrTwo 0 112 0
  | n + 1 => dropsOrTwo (n + 1) 112 (2 * (n + 1)) && checkAll n

private lemma checkAll_sound : ∀ m : ℕ, checkAll m = true →
    ∀ n : ℕ, n ≤ m → dropsOrTwo n 112 (2 * n) = true := by
  intro m
  induction m with
  | zero =>
    intro h n hn
    have : n = 0 := by omega
    subst this; exact h
  | succ m ih =>
    intro h n hn
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hnm : n = m + 1
    · subst hnm; exact h.1
    · exact ih h.2 n (by omega)

private lemma all_ok : checkAll 999 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a401314_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hlt
    have hd := checkAll_sound 999 all_ok n (by omega)
    obtain ⟨k, hres⟩ := dropsOrTwo_sound n 112 (2 * n) hd
    rcases hres with h2 | ⟨heven, hdrop⟩
    · exact ⟨k, h2⟩
    · set m := step^[k] (2 * n) / 2
      have hm_eq : 2 * m = step^[k] (2 * n) := by omega
      have hmlt : m < n := by omega
      obtain ⟨j, hj⟩ := ih m hmlt (by omega)
      refine ⟨j + k, ?_⟩
      rw [Function.iterate_add_apply, ← hm_eq]
      exact hj
