import OMAStatements.S_mo_464424

open OMA.S_mo_464424

theorem OMA.solution : type_of% @OMA.S_mo_464424.main := by
  classical
  intro A f hf hns
  obtain ⟨x, hx⟩ : ∃ x : A, ∀ y : A, f y ≠ x := by
    simpa only [Function.Surjective, not_forall, not_exists] using hns
  let g : ℕ → A := Nat.rec x (fun _ y => f y)
  have hg0 : g 0 = x := rfl
  have hgs (n : ℕ) : g (n + 1) = f (g n) := rfl
  have hg : Function.Injective g := by
    intro n m
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => intro _; rfl
      | succ m =>
        intro h
        rw [hg0, hgs] at h
        exact (hx (g m) h.symm).elim
    | succ n ih =>
      cases m with
      | zero =>
        intro h
        rw [hg0, hgs] at h
        exact (hx (g n) h).elim
      | succ m =>
        intro h
        rw [hgs, hgs] at h
        exact congrArg Nat.succ (ih (hf h))
  have he : Function.Injective (fun n : ℕ => g (2 * n)) := by
    intro n m h
    have hm : 2 * n = 2 * m := hg h
    omega
  have ho : Function.Injective (fun n : ℕ => g (2 * n + 1)) := by
    intro n m h
    have hm : 2 * n + 1 = 2 * m + 1 := hg h
    omega
  refine ⟨Set.range (fun n : ℕ => g (2 * n)), Set.infinite_range_of_injective he, ?_⟩
  apply (Set.infinite_range_of_injective ho).mono
  rintro y ⟨n, rfl⟩ ⟨m, hm⟩
  have h : 2 * m = 2 * n + 1 := hg hm
  omega
