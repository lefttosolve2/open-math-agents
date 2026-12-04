import OMAStatements.S_mo_320157

open OMA.S_mo_320157

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hp he
  obtain ⟨n, r, hn⟩ := hp.2.2 e e
  have hfix : T (e, e) = (e, e) := (he e).1
  have hit : ∀ k : ℕ, T^[k] (e, e) = (e, e) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  rw [hit n] at hn
  exact congrArg Prod.fst hn
