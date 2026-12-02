import OMAStatements.S_mo_181604

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := by
  intro V G C k hC hk
  have hlast : k * ((C - 1) / k) ≤ C - 1 := Nat.mul_div_le (C - 1) k
  constructor
  · rintro ⟨c, hc⟩
    let color : V → Fin ((C - 1) / k + 1) := fun u =>
      ⟨(c u).val / k, Nat.lt_succ_of_le (Nat.div_le_div_right (by have := (c u).isLt; omega))⟩
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro u v huv he
    have he' : (c u).val / k = (c v).val / k := congrArg Fin.val he
    have h₁ := Nat.div_add_mod (c u).val k
    have h₂ := Nat.div_add_mod (c v).val k
    rw [he'] at h₁
    have h₃ := Nat.mod_lt (c u).val hk
    have h₄ := Nat.mod_lt (c v).val hk
    have hd := hc u v huv
    unfold Nat.dist at hd
    omega
  · rintro ⟨c⟩
    let f : V → Fin C := fun u =>
      ⟨k * (c u).val, by
        have hle : (c u).val ≤ (C - 1) / k := Nat.le_of_lt_succ (c u).isLt
        have := (Nat.mul_le_mul_left k hle).trans hlast
        omega⟩
    have apart (a b : ℕ) (hab : a < b) : k ≤ Nat.dist (k * a) (k * b) := by
      have hle := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hab)
      rw [Nat.mul_succ] at hle
      rw [Nat.dist_eq_sub_of_le (Nat.mul_le_mul_left k hab.le)]
      omega
    refine ⟨f, ?_⟩
    intro u v huv
    change k ≤ Nat.dist (k * (c u).val) (k * (c v).val)
    have hn : (c u).val ≠ (c v).val := fun he => c.valid huv (Fin.ext he)
    rcases lt_or_gt_of_ne hn with h | h
    · exact apart _ _ h
    · rw [Nat.dist_comm]
      exact apart _ _ h
