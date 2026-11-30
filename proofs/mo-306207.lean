import OMAStatements.S_mo_306207

-- Problem: "the number of cycles of length k is Tr(A^k)" (MathOverflow 306207)
-- Upstream: formal-conjectures statements/mo-306207.lean (declaration OMA.S_mo_306207.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Disproof: the triangle K_3 is 2-regular and has no cycle of length 4 (a cycle visits
-- length-many distinct vertices), but Tr(A^4) = 18.

namespace OMA.P306207

open OMA.S_mo_306207

theorem no_cycle4 (v : Fin 3) :
    {w : (⊤ : SimpleGraph (Fin 3)).Walk v v | w.IsCycle ∧ w.length = 4} = ∅ := by
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hw hl
  have h1 := hw.support_nodup.length_le_card
  rw [List.length_tail, SimpleGraph.Walk.length_support, hl, Fintype.card_fin] at h1
  omega

end OMA.P306207

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := by
  intro h
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    intro v; fin_cases v <;> decide
  have := h 3 2 ⊤ hreg 4 (by decide)
  have hc : OMA.S_mo_306207.cycleCount (⊤ : SimpleGraph (Fin 3)) 4 = 0 := by
    simp [OMA.S_mo_306207.cycleCount, OMA.P306207.no_cycle4]
  have ht : Matrix.trace ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ ^ 4) = 18 := by decide
  rw [hc, ht] at this
  omega
