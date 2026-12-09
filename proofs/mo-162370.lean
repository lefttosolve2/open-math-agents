import OMAStatements.S_mo_162370

open OMA.S_mo_162370

theorem OMA.solution : type_of% @OMA.S_mo_162370.main := by
  intro n k _ hk f
  constructor
  · rintro ⟨hf, hfk⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    have hcont_iter : ∀ j : ℕ, Continuous (f^[j]) := by
      intro j
      induction j with
      | zero => exact continuous_id
      | succ j ih => simpa only [Function.iterate_succ] using ih.comp hf
    refine ⟨{
      toFun := f
      invFun := f^[m]
      left_inv := fun x => by
        have h := congr_fun hfk x
        simpa only [Function.iterate_succ_apply, id_eq] using h
      right_inv := fun x => by
        have h := congr_fun hfk x
        simpa only [Function.iterate_succ_apply', id_eq] using h
      continuous_toFun := hf
      continuous_invFun := hcont_iter m
    }, rfl, hfk⟩
  · rintro ⟨h, rfl, hhk⟩
    exact ⟨h.continuous, hhk⟩
