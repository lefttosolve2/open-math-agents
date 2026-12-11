import OMAStatements.S_mo_221852
import Mathlib

-- Problem: mo-221852
-- Upstream: https://mathoverflow.net/questions/221852
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_221852

open OMA.S_mo_221852

variable {m n : ℕ} {S : Fin n → Finset (Fin m)}

theorem path_of_cover (C : Finset (Fin n)) (hC : Cover S C) :
    ∃ p, Visits (groups S) p ∧ p.length - 1 = C.card := by
  let vertices : Finset (Option (Fin n)) := C.image some
  have hnone : none ∉ vertices := by simp [vertices]
  refine ⟨(insert none vertices).toList, ⟨Finset.nodup_toList _, ?_⟩, ?_⟩
  · intro g
    cases g with
    | none => exact ⟨none, by simp, by simp [groups]⟩
    | some i =>
      obtain ⟨j, hj, hi⟩ := hC i
      have hv : some j ∈ vertices := Finset.mem_image_of_mem some hj
      refine ⟨some j, by simp [hv], ?_⟩
      exact Finset.mem_image_of_mem some (by simp [hi])
  · rw [Finset.length_toList, Finset.card_insert_of_notMem hnone, Nat.add_sub_cancel]
    exact Finset.card_image_of_injective C (Option.some_injective (Fin n))

theorem cover_of_path (p : List (Option (Fin n))) (hp : Visits (groups S) p) :
    Cover S (decode p) ∧ (decode p).card ≤ p.length - 1 := by
  constructor
  · intro i
    obtain ⟨v, hv, hvg⟩ := hp.2 (some i)
    change v ∈ (Finset.univ.filter fun j => i ∈ S j).image some at hvg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvg
    exact ⟨j, by simp [decode, hv], (Finset.mem_filter.mp hj).2⟩
  · obtain ⟨v, hv, hvg⟩ := hp.2 none
    have hvnone : v = none := by simpa [groups] using hvg
    have hnone : none ∈ p.toFinset := List.mem_toFinset.mpr (hvnone ▸ hv)
    have hsub : (decode p).image some ⊆ p.toFinset.erase none := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have hjp : some j ∈ p := (Finset.mem_filter.mp hj).2
      simp [hjp]
    simpa only [Finset.card_image_of_injective _ (Option.some_injective (Fin n)),
      Finset.card_erase_of_mem hnone, List.toFinset_card_of_nodup hp.1] using
      Finset.card_le_card hsub

end OMA.Aux_mo_221852

theorem OMA.solution : type_of% @OMA.S_mo_221852.main := by
  intro m n S
  refine ⟨OMA.Aux_mo_221852.path_of_cover, OMA.Aux_mo_221852.cover_of_path, ?_⟩
  intro r p hp hopt
  obtain ⟨hcover, hcard⟩ := OMA.Aux_mo_221852.cover_of_path p hp
  refine ⟨hcover, ?_⟩
  intro C hC
  obtain ⟨q, hq, hlen⟩ := OMA.Aux_mo_221852.path_of_cover C hC
  have hbound := hopt q hq
  rw [hlen] at hbound
  exact hcard.trans hbound
