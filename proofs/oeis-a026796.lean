import OMAStatements.S_oeis_a026796
import Mathlib.Tactic

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a026796.main) := by
  intro h
  have h0 := h 0
  have ha : OMA.S_oeis_a026796.a 4 = 0 := by
    unfold OMA.S_oeis_a026796.a OMA.S_oeis_a026796.LeastThree
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x => ?_⟩
    rcases x with ⟨p, h3, hall⟩
    have hsum : 3 + (p.parts.erase 3).sum = p.parts.sum := by
      simpa using congrArg Multiset.sum (Multiset.cons_erase h3)
    rw [p.parts_sum] at hsum
    have herase : p.parts.erase 3 = 0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro x hx
      have hle : x ≤ (p.parts.erase 3).sum := Multiset.le_sum_of_mem hx
      have hxge : 3 ≤ x := hall x (Multiset.mem_of_mem_erase hx)
      omega
    rw [herase, Multiset.sum_zero] at hsum
    omega
  have hb : OMA.S_oeis_a026796.b 0 = 1 := by
    norm_num [OMA.S_oeis_a026796.b, OMA.S_oeis_a026796.Balanced]
  rw [ha, hb] at h0
  omega
