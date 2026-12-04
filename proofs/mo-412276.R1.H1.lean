import OMAReductions.R_mo_412276_R1

open OMA.S_mo_412276

private def reachesOne : ℕ → ℕ → Bool
  | 0, x => decide (x = 1)
  | fuel + 1, x => if x = 1 then true else reachesOne fuel (T x)

private lemma reachesOne_sound : ∀ (fuel x : ℕ),
    reachesOne fuel x = true → ∃ j : ℕ, T^[j] x = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    simp only [reachesOne, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | succ f ih =>
    intro x h
    simp only [reachesOne] at h
    split_ifs at h with h1
    · exact ⟨0, h1⟩
    · obtain ⟨j, hj⟩ := ih (T x) h
      refine ⟨j + 1, ?_⟩
      rwa [Function.iterate_succ_apply]

private def checkAll : ℕ → Bool
  | 0 => reachesOne 760 (3 ^ 0)
  | n + 1 => reachesOne 760 (3 ^ (n + 1)) && checkAll n

private lemma checkAll_sound : ∀ m : ℕ, checkAll m = true →
    ∀ x : ℕ, x ≤ m → reachesOne 760 (3 ^ x) = true := by
  intro m
  induction m with
  | zero =>
    intro h x hx
    have hx0 : x = 0 := by omega
    subst hx0
    exact h
  | succ m ih =>
    intro h x hx
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hxm : x = m + 1
    · subst hxm; exact h.1
    · exact ih h.2 x (by omega)

private lemma all_ok : checkAll 60 = true := by decide +kernel

theorem OMA.solution : OMA.R_mo_412276_R1.H1 := by
  intro x hle
  exact reachesOne_sound 760 (3 ^ x) (checkAll_sound 60 all_ok x hle)
