import OMAStatements.S_mo_130316

theorem OMA.solution : type_of% @OMA.S_mo_130316.main := by
  intro a b n ha hb h
  have h3odd : 3^a % 2 = 1 := by
    simpa [Nat.ModEq] using (show 3 ≡ 1 [MOD 2] by decide).pow a
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have h2even : 2^(b+1) % 2 = 0 := by simp [pow_succ]
  constructor
  · rw [h, Nat.add_mod, h2even, zero_add, Nat.mod_mod] at h3odd
    exact h3odd
  · intro hn
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
    have hz := congrArg (fun x : ℕ => (x : ZMod 3)) h
    push_cast at hz
    norm_num [pow_succ] at hz
    simp only [show (3 : ZMod 3) = 0 by decide, mul_zero, zero_mul, add_zero] at hz
    have h2 : (2 : ZMod 3) ≠ 0 := by decide
    exact mul_ne_zero (pow_ne_zero b h2) h2 hz.symm