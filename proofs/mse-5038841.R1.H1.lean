import OMAReductions.R_mse_5038841_R1

open OMA.S_mse_5038841

private def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

private lemma move_collatz (n : ℕ) : Move n (collatz n) := by
  unfold Move collatz
  split_ifs with he
  · exact Or.inl ⟨Nat.even_iff.mpr he, rfl⟩
  · exact Or.inr (Or.inr ⟨Nat.odd_iff.mpr (by omega), rfl⟩)

private lemma collatz_pos (x : ℕ) (hx : 0 < x) : 0 < collatz x := by
  unfold collatz
  split_ifs <;> omega

private lemma rtg_iter (k n : ℕ) : Relation.ReflTransGen Move n (collatz^[k] n) := by
  induction k generalizing n with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact Relation.ReflTransGen.head (move_collatz n) (ih (collatz n))

private def dropsOrOne (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = 1 ∨ x < n)
  | fuel + 1, x => if x = 1 ∨ x < n then true else dropsOrOne n fuel (collatz x)

private lemma dropsOrOne_sound (n : ℕ) : ∀ (fuel x : ℕ), 0 < x →
    dropsOrOne n fuel x = true →
    ∃ k : ℕ, 0 < collatz^[k] x ∧ (collatz^[k] x = 1 ∨ collatz^[k] x < n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx h
    simp only [dropsOrOne, decide_eq_true_eq] at h
    exact ⟨0, hx, h⟩
  | succ fl ih =>
    intro x hx h
    simp only [dropsOrOne] at h
    split_ifs at h with hcond
    · exact ⟨0, hx, hcond⟩
    · obtain ⟨k, hpos, hres⟩ := ih (collatz x) (collatz_pos x hx) h
      refine ⟨k + 1, ?_, ?_⟩
      · rwa [Function.iterate_succ_apply]
      · rwa [Function.iterate_succ_apply]

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => dropsOrOne (n + 1) 134 (n + 1) && checkAll n

private lemma checkAll_sound : ∀ m : ℕ, checkAll m = true →
    ∀ n : ℕ, 0 < n → n ≤ m → dropsOrOne n 134 n = true := by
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

theorem OMA.solution : OMA.R_mse_5038841_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hpos hlt
    have hd := checkAll_sound 999 all_ok n hpos (by omega)
    obtain ⟨k, hposk, hres⟩ := dropsOrOne_sound n 134 n hpos hd
    rcases hres with h1 | hdrop
    · have hrtg := rtg_iter k n
      rwa [h1] at hrtg
    · exact Relation.ReflTransGen.trans (rtg_iter k n) (ih (collatz^[k] n) hdrop hposk (by omega))
