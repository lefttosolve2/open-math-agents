import OMAReductions.R_oeis_a135730_R2

open OMA.S_oeis_a135730

private def dropsOrHits (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = 1 ∨ x = 5 ∨ x = 17 ∨ x < n)
  | fuel + 1, x =>
    if x = 1 ∨ x = 5 ∨ x = 17 ∨ x < n then true
    else dropsOrHits n fuel (threexMinusOne x)

private lemma threexMinusOne_pos (x : ℕ) (hx : 0 < x) : 0 < threexMinusOne x := by
  unfold threexMinusOne
  split_ifs <;> omega

private lemma dropsOrHits_sound (n : ℕ) : ∀ (fuel x : ℕ), 0 < x →
    dropsOrHits n fuel x = true →
    ∃ k : ℕ, 0 < threexMinusOne^[k] x ∧
      (threexMinusOne^[k] x = 1 ∨ threexMinusOne^[k] x = 5 ∨
       threexMinusOne^[k] x = 17 ∨ threexMinusOne^[k] x < n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx h
    simp only [dropsOrHits, decide_eq_true_eq] at h
    exact ⟨0, hx, h⟩
  | succ f ih =>
    intro x hx h
    simp only [dropsOrHits] at h
    split_ifs at h with hcond
    · exact ⟨0, hx, hcond⟩
    · obtain ⟨k, hpos, hres⟩ := ih (threexMinusOne x) (threexMinusOne_pos x hx) h
      refine ⟨k + 1, ?_, ?_⟩
      · rwa [Function.iterate_succ_apply]
      · rwa [Function.iterate_succ_apply]

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => dropsOrHits (n + 1) 83 (n + 1) && checkAll n

private lemma checkAll_sound : ∀ m : ℕ, checkAll m = true →
    ∀ n : ℕ, 0 < n → n ≤ m → dropsOrHits n 83 n = true := by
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

theorem OMA.solution : OMA.R_oeis_a135730_R2.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hpos hlt
    have hd := checkAll_sound 999 all_ok n hpos (by omega)
    obtain ⟨k, hposk, hres⟩ := dropsOrHits_sound n 83 n hpos hd
    rcases hres with h1 | h5 | h17 | hdrop
    · exact ⟨k, Or.inl h1⟩
    · exact ⟨k, Or.inr (Or.inl h5)⟩
    · exact ⟨k, Or.inr (Or.inr h17)⟩
    · obtain ⟨j, hj⟩ := ih (threexMinusOne^[k] n) hdrop hposk (by omega)
      refine ⟨j + k, ?_⟩
      rwa [Function.iterate_add_apply]
