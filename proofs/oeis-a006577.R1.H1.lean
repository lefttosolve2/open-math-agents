import OMAReductions.R_oeis_a006577_R1

open OMA.S_oeis_a006577

private def dropsOrOne (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = 1 ∨ x < n)
  | fuel + 1, x =>
    if x = 1 ∨ x < n then true
    else dropsOrOne n fuel (collatz x)

private lemma step_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ collatz x := by
  unfold collatz
  split_ifs <;> omega

private lemma dropsOrOne_sound (n : ℕ) : ∀ (fuel x : ℕ), 1 ≤ x →
    dropsOrOne n fuel x = true →
    ∃ k : ℕ, 1 ≤ collatz^[k] x ∧ (collatz^[k] x = 1 ∨ collatz^[k] x < n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx h
    simp only [dropsOrOne, decide_eq_true_eq] at h
    exact ⟨0, hx, h⟩
  | succ f ih =>
    intro x hx h
    simp only [dropsOrOne] at h
    split_ifs at h with hcond
    · exact ⟨0, hx, hcond⟩
    · obtain ⟨k, hpos, hres⟩ := ih (collatz x) (step_pos x hx) h
      refine ⟨k + 1, ?_, ?_⟩
      · rwa [Function.iterate_succ_apply]
      · rwa [Function.iterate_succ_apply]

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => dropsOrOne (n + 1) 134 (n + 1) && checkAll n

private lemma checkAll_sound : ∀ m : ℕ, checkAll m = true →
    ∀ n : ℕ, 1 ≤ n → n ≤ m → dropsOrOne n 134 n = true := by
  intro m
  induction m with
  | zero => intro _ n h1 h2; omega
  | succ m ih =>
    intro h n h1 h2
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hnm : n = m + 1
    · subst hnm; exact h.1
    · exact ih h.2 n h1 (by omega)

private lemma all_ok : checkAll 999 = true := by decide +kernel

private lemma reaches_one : ∀ n : ℕ, 1 ≤ n → n < 1000 → ∃ k : ℕ, collatz^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hpos hlt
    have hd := checkAll_sound 999 all_ok n hpos (by omega)
    obtain ⟨k, hposk, hres⟩ := dropsOrOne_sound n 134 n hpos hd
    rcases hres with h1 | hdrop
    · exact ⟨k, h1⟩
    · obtain ⟨j, hj⟩ := ih (collatz^[k] n) hdrop hposk (by omega)
      refine ⟨j + k, ?_⟩
      rwa [Function.iterate_add_apply]

theorem OMA.solution : OMA.R_oeis_a006577_R1.H1 := by
  intro n h1 hlt
  have hex : ∃ k : ℕ, collatz^[k] n = 1 := reaches_one n h1 hlt
  unfold a
  rw [dif_pos hex]
  omega
