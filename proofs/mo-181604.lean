import OMAStatements.S_mo_181604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := by
  intro V G C k hC hk
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(c v).val / k, ?_⟩) ?_⟩
    · have h1 : (c v).val ≤ C - 1 := by have := (c v).isLt; omega
      have := Nat.div_le_div_right (c := k) h1
      omega
    · intro u v huv heq
      have hd := hc u v huv
      have heq' : (c u).val / k = (c v).val / k := by
        have := congrArg Fin.val heq
        simpa using this
      have a1 := Nat.div_mul_le_self (c u).val k
      have a2 := Nat.div_mul_le_self (c v).val k
      have b1 := Nat.lt_div_mul_add (a := (c u).val) hk
      have b2 := Nat.lt_div_mul_add (a := (c v).val) hk
      rw [heq'] at a1 b1
      unfold Nat.dist at hd
      omega
  · rintro ⟨col⟩
    refine ⟨fun v => ⟨(col v).val * k, ?_⟩, ?_⟩
    · have h1 : (col v).val ≤ (C - 1) / k := by have := (col v).isLt; omega
      have h2 := Nat.mul_le_mul_right k h1
      have h3 := Nat.div_mul_le_self (C - 1) k
      omega
    · intro u v huv
      have hne : (col u).val ≠ (col v).val := by
        intro h
        exact col.valid huv (Fin.ext h)
      unfold Nat.dist
      simp only
      rcases lt_or_gt_of_ne hne with h | h
      · have := Nat.mul_le_mul_right k (show (col u).val + 1 ≤ (col v).val by omega)
        rw [add_mul, one_mul] at this
        omega
      · have := Nat.mul_le_mul_right k (show (col v).val + 1 ≤ (col u).val by omega)
        rw [add_mul, one_mul] at this
        omega
