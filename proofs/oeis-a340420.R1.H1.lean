import OMAReductions.R_oeis_a340420_R1

open OMA.S_oeis_a340420

private def dropsOrOne (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = 1 ∨ (1 ≤ x ∧ x < n))
  | fuel + 1, x =>
    if x = 1 ∨ (1 ≤ x ∧ x < n) then true
    else dropsOrOne n fuel (step x)

private lemma dropsOrOne_sound (n : ℕ) : ∀ (fuel x : ℕ),
    dropsOrOne n fuel x = true →
    ∃ k : ℕ, step^[k] x = 1 ∨ (1 ≤ step^[k] x ∧ step^[k] x < n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    simp only [dropsOrOne, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | succ fl ih =>
    intro x h
    simp only [dropsOrOne] at h
    split_ifs at h with hcond
    · exact ⟨0, hcond⟩
    · obtain ⟨k, hk⟩ := ih (step x) h
      refine ⟨k + 1, ?_⟩
      rwa [Function.iterate_succ_apply]

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => dropsOrOne (n + 1) 14 (n + 1) && checkAll n

private lemma checkAll_sound : ∀ m : ℕ, checkAll m = true →
    ∀ n : ℕ, 1 ≤ n → n ≤ m → dropsOrOne n 14 n = true := by
  intro m
  induction m with
  | zero => intro _ n h1 h2; omega
  | succ m ih =>
    intro h n h1 h2
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hnm : n = m + 1
    · subst hnm; exact h.1
    · exact ih h.2 n h1 (by omega)

private lemma all_ok : checkAll 100 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a340420_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hle h1
    have hd := checkAll_sound 100 all_ok n h1 hle
    obtain ⟨k, hres⟩ := dropsOrOne_sound n 14 n hd
    rcases hres with h1' | ⟨hpos, hdrop⟩
    · exact ⟨k, h1'⟩
    · obtain ⟨j, hj⟩ := ih (step^[k] n) hdrop (by omega) hpos
      refine ⟨j + k, ?_⟩
      rwa [Function.iterate_add_apply]
