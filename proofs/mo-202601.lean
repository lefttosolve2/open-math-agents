import OMAStatements.S_mo_202601
import Mathlib

namespace OMA.P202601

open OMA.S_mo_202601

theorem reach {G : Type} [Group G] (v w : {g : G // g ≠ 1}) (h : (v : G) * w = w * v) :
    (commGraph G).Reachable v w := by
  by_cases e : v = w
  · rw [e]
  · apply SimpleGraph.Adj.reachable
    rw [commGraph, SimpleGraph.fromRel_adj]
    exact ⟨e, Or.inl h⟩

end OMA.P202601

open OMA.S_mo_202601 OMA.P202601 in
theorem OMA.solution : type_of% @OMA.S_mo_202601.main := by
  refine ⟨fun G _ z hz hc => ?_, fun H K _ _ _ _ => ?_⟩
  · rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨z, hz⟩⟩⟩
    have key : ∀ v : {g : G // g ≠ 1}, (commGraph G).Reachable v ⟨z, hz⟩ := by
      intro v
      apply reach
      exact Subgroup.mem_center_iff.1 hc v
    intro u v
    exact (key u).trans (key v).symm
  · obtain ⟨h0, hh0⟩ := exists_ne (1 : H)
    obtain ⟨k0, hk0⟩ := exists_ne (1 : K)
    have hb : ((1 : H), k0) ≠ 1 := fun e => hk0 (congrArg Prod.snd e)
    set b : {g : H × K // g ≠ 1} := ⟨((1 : H), k0), hb⟩
    have ha : (h0, (1 : K)) ≠ 1 := fun e => hh0 (congrArg Prod.fst e)
    set a : {g : H × K // g ≠ 1} := ⟨(h0, (1 : K)), ha⟩
    have hab : (commGraph (H × K)).Reachable a b := by
      apply reach
      simp [a, b]
    have key : ∀ v : {g : H × K // g ≠ 1}, (commGraph (H × K)).Reachable v b := by
      rintro ⟨⟨h, k⟩, hv⟩
      by_cases hh : h = 1
      · subst hh
        have hk : k ≠ 1 := fun e => hv (by rw [e]; rfl)
        have r1 : (commGraph (H × K)).Reachable ⟨((1 : H), k), hv⟩ a := by
          apply reach
          simp [a]
        exact r1.trans hab
      · have hw : (h, (1 : K)) ≠ 1 := fun e => hh (congrArg Prod.fst e)
        have r1 : (commGraph (H × K)).Reachable ⟨(h, k), hv⟩ ⟨(h, (1 : K)), hw⟩ := by
          apply reach
          simp
        have r2 : (commGraph (H × K)).Reachable ⟨(h, (1 : K)), hw⟩ b := by
          apply reach
          simp [b]
        exact r1.trans r2
    rw [SimpleGraph.connected_iff]
    exact ⟨fun u v => (key u).trans (key v).symm, ⟨b⟩⟩
