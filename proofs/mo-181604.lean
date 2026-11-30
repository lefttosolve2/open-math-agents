import OMAStatements.S_mo_181604

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := by
  intro V G C k hC hk
  constructor
  · rintro ⟨c, hc⟩
    let b (v : V) : Fin ((C - 1) / k + 1) :=
      ⟨(c v).val / k, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt (c v).isLt))⟩
    refine ⟨SimpleGraph.Coloring.mk b ?_⟩
    intro u v huv he
    have hb : (c u).val / k = (c v).val / k := congrArg Fin.val he
    have hu := Nat.mod_add_div (c u).val k
    have hv := Nat.mod_add_div (c v).val k
    rw [hb] at hu
    have hu' := Nat.mod_lt (c u).val hk
    have hv' := Nat.mod_lt (c v).val hk
    have h := hc u v huv
    unfold Nat.dist at h
    omega
  · rintro ⟨c⟩
    let b (v : V) : Fin C := ⟨k * (c v).val, by
      have hv := (c v).isLt
      have hle : (c v).val ≤ (C - 1) / k := by omega
      calc
        k * (c v).val ≤ k * ((C - 1) / k) := Nat.mul_le_mul_left _ hle
        _ ≤ C - 1 := Nat.mul_div_le _ _
        _ < C := by omega⟩
    refine ⟨b, ?_⟩
    intro u v huv
    have hne : (c u).val ≠ (c v).val := fun h => c.valid huv (Fin.ext h)
    change k ≤ Nat.dist (k * (c u).val) (k * (c v).val)
    unfold Nat.dist
    rcases lt_or_gt_of_ne hne with h | h
    · have hm := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hm
      omega
    · have hm := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hm
      omega
