-- Upstream: statements/mo-221852.lean (declaration OMA.S_mo_221852.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_221852
import Mathlib

open OMA.S_mo_221852

theorem OMA.solution : type_of% @OMA.S_mo_221852.main := by
  intro m n S
  have h1 : ∀ C, Cover S C → ∃ p, Visits (groups S) p ∧ p.length - 1 = C.card := by
    intro C hC
    refine ⟨none :: C.toList.map some, ⟨?_, ?_⟩, by simp⟩
    · exact List.nodup_cons.2 ⟨by simp, C.nodup_toList.map (Option.some_injective _)⟩
    · rintro (_ | i)
      · exact ⟨none, by simp, by simp [groups]⟩
      · obtain ⟨j, hj, hij⟩ := hC i
        exact ⟨some j, by simp [hj], by simp [groups, hij]⟩
  have h2 : ∀ p, Visits (groups S) p → Cover S (decode p) ∧ (decode p).card ≤ p.length - 1 := by
    rintro p ⟨hnd, hv⟩
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨v, hvp, hvg⟩ := hv (some i)
      simp only [groups, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hvg
      obtain ⟨j, hij, rfl⟩ := hvg
      exact ⟨j, by simp [decode, hvp], hij⟩
    · obtain ⟨v, hvp, hvg⟩ := hv none
      simp only [groups, Finset.mem_singleton] at hvg
      subst hvg
      have hsub : (decode p).map ⟨some, Option.some_injective _⟩ ⊆ p.toFinset.erase none := by
        intro x hx
        simp only [Finset.mem_map, decode, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        simp [hj]
      have := Finset.card_le_card hsub
      rwa [Finset.card_map, Finset.card_erase_of_mem (List.mem_toFinset.2 hvp),
        List.toFinset_card_of_nodup hnd] at this
  refine ⟨h1, h2, fun r p hp hmin => ⟨(h2 p hp).1, fun C hC => ?_⟩⟩
  obtain ⟨q, hq, hql⟩ := h1 C hC
  calc (decode p).card ≤ p.length - 1 := (h2 p hp).2
    _ ≤ r * (q.length - 1) := hmin q hq
    _ = r * C.card := by rw [hql]
