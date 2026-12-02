import OMAStatements.S_oeis_a372287

-- Problem: A372287: Array read by upward antidiagonals: A(n, k) = A371092(A372283(n, k)), n,k >= 1.
-- Upstream: formal-conjectures statements/oeis-a372287.lean:0 (declaration OMA.S_oeis_a372287.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_oeis_a372287

private lemma oddPart_pos_odd (x : ℕ) (hx : 0 < x) :
    0 < oddPart x ∧ oddPart x % 2 = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [oddPart]
    split_ifs with h
    · exact ih (x / 2) (by omega) (by omega)
    · omega

private lemma oddPart_not_dvd_three (x : ℕ) (hx : x % 3 ≠ 0) :
    oddPart x % 3 ≠ 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [oddPart]
    split_ifs with h
    · exact ih (x / 2) (by omega) (by omega)
    · exact hx

private lemma oddPart_of_odd {x : ℕ} (hx : x % 2 = 1) : oddPart x = x := by
  rw [oddPart]
  split_ifs with h
  · omega
  · rfl

private lemma oddPart_of_even {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) :
    oddPart x = oddPart (x / 2) := by
  rw [oddPart]
  simp [hx, he]

private lemma collatz_to_oddPart (x : ℕ) (hx : 0 < x) :
    ∃ t : ℕ, (collatzStep^[t]) x = oddPart x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [oddPart]
    split_ifs with h
    · obtain ⟨t, ht⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, collatzStep]
      simp [h.2, ht]
    · exact ⟨0, rfl⟩

private lemma collatz_to_reduced (x : ℕ) (hx : x % 2 = 1) :
    ∃ t : ℕ, (collatzStep^[t]) x = reduced x := by
  obtain ⟨t, ht⟩ := collatz_to_oddPart (3 * x + 1) (by omega)
  refine ⟨t + 1, ?_⟩
  rw [Function.iterate_succ_apply, collatzStep]
  have hne : x % 2 ≠ 0 := by omega
  simp [hne, ht, reduced]

private lemma collatz_to_reduced_iter (m : ℕ) :
    ∀ x : ℕ, 0 < x → x % 2 = 1 → ∃ t : ℕ, (collatzStep^[t]) x = (reduced^[m]) x := by
  induction m with
  | zero => intro x _ _; exact ⟨0, rfl⟩
  | succ m ih =>
    intro x _ hx
    obtain ⟨t₁, ht₁⟩ := collatz_to_reduced x hx
    have hr := oddPart_pos_odd (3 * x + 1) (by omega)
    obtain ⟨t₂, ht₂⟩ := ih (reduced x) hr.1 hr.2
    refine ⟨t₂ + t₁, ?_⟩
    rw [Function.iterate_add_apply, ht₁, ht₂, Function.iterate_succ_apply]

private lemma collatz_reaches_one_to_reduced (t : ℕ) :
    ∀ x : ℕ, 0 < x → (collatzStep^[t]) x = 1 → ∃ m : ℕ, (reduced^[m]) (oddPart x) = 1 := by
  induction t with
  | zero =>
    intro x _ hx
    simp only [Function.iterate_zero, id_eq] at hx
    subst hx
    refine ⟨0, ?_⟩
    simpa using oddPart_of_odd (x := 1) (by omega)
  | succ t ih =>
    intro x hx hstep
    rw [Function.iterate_succ_apply] at hstep
    have hpos : 0 < collatzStep x := by
      rw [collatzStep]
      split_ifs <;> omega
    obtain ⟨m, hm⟩ := ih (collatzStep x) hpos hstep
    by_cases he : x % 2 = 0
    · refine ⟨m, ?_⟩
      rw [oddPart_of_even hx he]
      simpa [collatzStep, he] using hm
    · refine ⟨m + 1, ?_⟩
      have ho : x % 2 = 1 := by omega
      rw [Function.iterate_succ_apply, oddPart_of_odd ho]
      simpa [collatzStep, he, reduced] using hm

theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := by
  constructor
  · intro hcol k hk
    obtain ⟨t, ht⟩ := hcol (2 * k - 1) (by omega)
    obtain ⟨m, hm⟩ := collatz_reaches_one_to_reduced t (2 * k - 1) (by omega) ht
    have hodd : oddPart (2 * k - 1) = 2 * k - 1 := oddPart_of_odd (by omega)
    rw [hodd] at hm
    refine ⟨m + 1, by omega, ?_⟩
    have hr1 : reduced 1 = 1 := by
      change oddPart 4 = 1
      rw [oddPart_of_even (by omega) (by omega)]
      change oddPart 2 = 1
      rw [oddPart_of_even (by omega) (by omega)]
      exact oddPart_of_odd (x := 1) (by omega)
    simp only [entry, Nat.add_sub_cancel, hm, hr1]
  · intro hcol x hx
    obtain ⟨t₁, ht₁⟩ := collatz_to_oddPart x hx
    have hpo := oddPart_pos_odd x hx
    set y := oddPart x
    set k := (y + 1) / 2
    have hk : 0 < k := by omega
    have hyk : 2 * k - 1 = y := by omega
    obtain ⟨n, hn, hentry⟩ := hcol k hk
    rw [entry, hyk] at hentry
    set z := (reduced^[n - 1]) y
    set w := reduced z
    have hw_po := oddPart_pos_odd (3 * z + 1) (by omega)
    have hw_3 := oddPart_not_dvd_three (3 * z + 1) (by omega)
    have hw_val : w = 1 ∨ w = 5 := by
      change (w + 5) / 6 = 1 at hentry
      change 0 < w ∧ w % 2 = 1 at hw_po
      change w % 3 ≠ 0 at hw_3
      omega
    have hwn : (reduced^[n]) y = w := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, Function.iterate_succ_apply']
    obtain ⟨t₂, ht₂⟩ := collatz_to_reduced_iter n y hpo.1 hpo.2
    rw [hwn] at ht₂
    rcases hw_val with hw1 | hw5
    · refine ⟨t₂ + t₁, ?_⟩
      rw [Function.iterate_add_apply, ht₁, ht₂, hw1]
    · refine ⟨5 + (t₂ + t₁), ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ht₁, ht₂, hw5]
      decide
