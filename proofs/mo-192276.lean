import OMAStatements.S_mo_192276

theorem OMA.solution : type_of% @OMA.S_mo_192276.main := by
  intro G _ ρ hinj htr g hg
  have hρg : ρ g ≠ 1 := by
    intro h; apply hg; apply hinj; rw [h, map_one]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, ρ g a ≠ a := by
    by_contra hall
    push Not at hall
    exact hρg (Equiv.ext hall)
  set b := ρ g a with hb
  have hab : a ≠ b := fun e => ha e.symm
  have hd : ∀ n : ℕ, a ≠ a + (n + 1) := fun n => by omega
  choose h hh using fun n : ℕ => htr a b a (a + (n + 1)) hab (hd n)
  let f : ℕ → G := fun n => h n * g * (h n)⁻¹
  have hf : ∀ n, ρ (f n) a = a + (n + 1) := by
    intro n
    simp only [f, map_mul, map_inv, Equiv.Perm.mul_apply]
    have e1 : (ρ (h n))⁻¹ a = a := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hh n).1.symm
    rw [e1, ← hb, (hh n).2]
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro n m hnm
    have := hf n
    rw [hnm, hf m] at this
    omega
  · intro n
    exact ⟨h n, rfl⟩
