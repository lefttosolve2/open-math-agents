import OMAStatements.S_mo_466169

open OMA.S_mo_466169

private theorem bit_value (x : ZMod 2) : (if x = 0 then (0 : ZMod 2) else 1) + x = 0 := by
  fin_cases x <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_466169.main := by
  intro n
  constructor
  · let e : (Fin n → Bool) ≃ {v : Fin (n + 1) → Bool // parity v = 0} :=
      { toFun := fun w =>
          ⟨Fin.cons (decide (parity w ≠ 0)) w, by
            rw [parity, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, decide_eq_true_eq]
            simpa [parity, ite_not] using bit_value (parity w)⟩
        invFun := fun v i => v.val i.succ
        left_inv := by intro w; funext i; simp
        right_inv := by
          intro v
          apply Subtype.ext
          funext i
          change Fin.cons (α := fun _ => Bool) (decide (parity (fun j : Fin n => v.val j.succ) ≠ 0))
            (fun j : Fin n => v.val j.succ) i = v.val i
          refine Fin.cases ?_ (fun j => by simp) i
          rw [Fin.cons_zero]
          have h := v.property
          rw [parity, Fin.sum_univ_succ] at h
          let w : Fin n → Bool := fun j => v.val j.succ
          change (if v.val 0 then (1 : ZMod 2) else 0) + parity w = 0 at h
          change decide (parity w ≠ 0) = v.val 0
          cases hv : v.val 0
          · simp [hv] at h
            simp [h]
          · simp [hv]
            intro he
            simp [hv, he] at h }
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  · rintro v w hv hw ⟨i, hi, hi', h⟩
    rw [parity, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hv hw
    have he : ∑ j ∈ (Finset.univ.erase i), (if v j then (1 : ZMod 2) else 0) =
        ∑ j ∈ (Finset.univ.erase i), (if w j then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
    rw [he] at hv
    simp [hi] at hv
    simp [hi', hv] at hw
