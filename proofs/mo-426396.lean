import OMAStatements.S_mo_426396
import Mathlib

/-!
Partitions of `n` with a part `1` correspond to partitions of `n - 1` by removing one part `1`;
the others are counted by the first term.
-/

namespace OMA.P_mo_426396

/-- Removing one part `1`. -/
def withOneEquiv (n : ℕ) (hn : 1 ≤ n) :
    {π : Nat.Partition n // 1 ∈ π.parts} ≃ Nat.Partition (n - 1) where
  toFun π :=
    { parts := π.1.parts.erase 1
      parts_pos := fun hi => π.1.parts_pos (Multiset.mem_of_mem_erase hi)
      parts_sum := by
        have h := Multiset.sum_erase π.2
        rw [π.1.parts_sum] at h
        omega }
  invFun σ :=
    ⟨{ parts := 1 ::ₘ σ.parts
       parts_pos := fun hi => by
         rcases Multiset.mem_cons.1 hi with h | h
         · omega
         · exact σ.parts_pos h
       parts_sum := by
         rw [Multiset.sum_cons, σ.parts_sum]
         omega }, Multiset.mem_cons_self _ _⟩
  left_inv π := by
    apply Subtype.ext
    apply Nat.Partition.ext
    exact Multiset.cons_erase π.2
  right_inv σ := by
    apply Nat.Partition.ext
    exact Multiset.erase_cons_head _ _

end OMA.P_mo_426396

theorem OMA.solution : type_of% @OMA.S_mo_426396.main := by
  intro n hn
  rw [← Fintype.card_congr (OMA.P_mo_426396.withOneEquiv n hn), Fintype.card_subtype_compl,
    Nat.sub_add_cancel (Fintype.card_subtype_le _)]
