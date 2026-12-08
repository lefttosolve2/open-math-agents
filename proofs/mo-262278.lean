import OMAStatements.S_mo_262278

-- Credit: @faddat

theorem OMA.solution : type_of% @OMA.S_mo_262278.main := by
  have hα : ∀ n m : ℕ, (fun m : ℕ => if m = 0 then 0 else m + 1)^[n] m
      = if m = 0 then 0 else m + n := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', ih]
      by_cases hm : m = 0
      · grind
      · grind
  have hβ : ∀ m n : ℕ, (fun _ : ℕ => (0 : ℕ))^[m] n = if m = 0 then n else 0 := by
    intro m n
    cases m with
    | zero => simp
    | succ k => rw [Function.iterate_succ_apply']; simp
  refine ⟨fun m : ℕ => if m = 0 then 0 else m + 1, fun _ : ℕ => (0 : ℕ), by simp, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · rintro ⟨p, h1, -⟩
    have := h1 1
    grind
  · rintro ⟨p, -, h2⟩
    have := h2 1
    grind
  · rintro ⟨h1, -⟩
    have := h1 1
    grind
