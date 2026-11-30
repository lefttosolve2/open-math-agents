import OMAStatements.S_mo_161877
import Mathlib.Tactic

-- Problem: D₈ is not a subgroup of C₂ × A₅ (MathOverflow 161877)
-- Credit: @yhay81
-- r 1 has order 4 in D₈, but every x in C₂ × A₅ with x⁴ = 1 has x² = 1 (A₅ has no element of
-- order 4: a 4-cycle on 5 points is odd).

namespace OMA.P161877

theorem perm_aux : ∀ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 → σ ^ 4 = 1 → σ ^ 2 = 1 := by
  decide +kernel

theorem c2 (c : Multiplicative (ZMod 2)) : c ^ 2 = 1 := by
  revert c; decide

end OMA.P161877

open OMA.P161877 in
theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have h4 : (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 := by decide
  have h2 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 ≠ 1 := by decide
  apply h2
  apply hf
  rw [map_pow, map_one]
  set x := f (DihedralGroup.r 1)
  have hx : x ^ 4 = 1 := by rw [← map_pow, h4, map_one]
  have hx2 : x.2 ^ 4 = 1 := by
    have := congrArg Prod.snd hx; simpa using this
  have hσ : (x.2 : Equiv.Perm (Fin 5)) ^ 2 = 1 := by
    apply perm_aux
    · exact (Equiv.Perm.mem_alternatingGroup).1 x.2.2
    · have := congrArg Subtype.val hx2; simpa using this
  refine Prod.ext (by simpa using c2 x.1) ?_
  apply Subtype.ext
  simpa using hσ
