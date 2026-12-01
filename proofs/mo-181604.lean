import OMAStatements.S_mo_181604
import Mathlib

private lemma sameBlock {a b k : ℕ} (hk : 0 < k) (h : a / k = b / k) : Nat.dist a b < k := by
  have ha := Nat.div_add_mod a k
  have hb := Nat.div_add_mod b k
  rw [h] at ha
  have ra := Nat.mod_lt a hk
  have rb := Nat.mod_lt b hk
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]; omega
  · rw [Nat.dist_eq_sub_of_le_right hba]; omega

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := by
  intro V G C k hC hk
  constructor
  · rintro ⟨c, hc⟩
    let f (v : V) : Fin ((C - 1) / k + 1) := ⟨(c v).val / k, by
      apply Nat.lt_succ_of_le
      apply Nat.div_le_div_right
      have := (c v).isLt
      omega⟩
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro u v huv he
    exact (not_lt_of_ge (hc u v huv)) (sameBlock hk (congrArg Fin.val he))
  · rintro ⟨c⟩
    refine ⟨fun v => ⟨(c v).val * k, ?_⟩, ?_⟩
    · have h := (c v).isLt
      have hle : (c v).val ≤ (C - 1) / k := by omega
      have hm := (Nat.le_div_iff_mul_le hk).mp hle
      omega
    · intro u v huv
      change k ≤ Nat.dist ((c u).val * k) ((c v).val * k)
      rw [Nat.dist_mul_right]
      have hd := Nat.dist_pos_of_ne (show (c u).val ≠ (c v).val from fun h => c.valid huv (Fin.ext h))
      simpa using Nat.mul_le_mul_right k (show 1 ≤ Nat.dist (c u).val (c v).val from hd)
