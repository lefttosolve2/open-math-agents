import OMAStatements.S_mo_320157

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hP he
  obtain ⟨-, -, hperm⟩ := hP
  obtain ⟨n, r, hn⟩ := hperm e e
  have hfix : T (e, e) = (e, e) := (he e).1
  have hiter : ∀ m : ℕ, T^[m] (e, e) = (e, e) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
  rw [hiter n] at hn
  exact (Prod.mk.inj hn).1
