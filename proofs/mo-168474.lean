import OMAStatements.S_mo_168474

-- Problem: MO 168474 (for n ≥ 2 there is a nonzero {−1,0,1}-valued vector on Fin n whose
-- coordinate sum vanishes)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  have h01 : (0 : Fin n) ≠ 1 := by aesop
  let v : Fin n → ℤ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [v, h01] at h0
  · grind
  · intro i
    simp only [one_mul]
    have hdecomp : ∀ x : Fin n, v x = (if x = 0 then (1 : ℤ) else 0) + (if x = 1 then (-1 : ℤ) else 0) := by grind
    rw [show (∑ x : Fin n, v x) =
        ∑ x : Fin n, ((if x = 0 then (1 : ℤ) else 0) + (if x = 1 then (-1 : ℤ) else 0))
        from Finset.sum_congr rfl (fun x _ => hdecomp x)]
    rw [Finset.sum_add_distrib]
    simp
