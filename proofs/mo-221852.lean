import OMAStatements.S_mo_221852
import Mathlib

namespace OMA.Sol221852
open OMA.S_mo_221852

theorem part1 {m n : ℕ} (S : Fin n → Finset (Fin m)) (C : Finset (Fin n)) (hC : Cover S C) :
    ∃ p, Visits (groups S) p ∧ p.length - 1 = C.card := by
  refine ⟨none :: C.toList.map some, ⟨?_, ?_⟩, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨by simp, ?_⟩
    exact (C.nodup_toList).map (Option.some_injective _)
  · intro g
    cases g with
    | none => exact ⟨none, by simp, by simp [groups]⟩
    | some i =>
      obtain ⟨j, hj, hij⟩ := hC i
      exact ⟨some j, by simp [hj], by simp [groups, hij]⟩
  · simp

theorem part2 {m n : ℕ} (S : Fin n → Finset (Fin m)) (p : List (Option (Fin n)))
    (hp : Visits (groups S) p) : Cover S (decode p) ∧ (decode p).card ≤ p.length - 1 := by
  obtain ⟨hnd, hv⟩ := hp
  constructor
  · intro i
    obtain ⟨v, hvp, hvg⟩ := hv (some i)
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
    rw [Finset.card_map, Finset.card_erase_of_mem (by simpa using hvp),
      List.toFinset_card_of_nodup hnd] at this
    exact this

end OMA.Sol221852

/-- Covers map to visiting walks `none :: C.map some` of length `|C| + 1`; conversely a
nodup walk hitting every group decodes to a cover of size at most `length - 1`; the
approximation transfer combines the two. -/
theorem OMA.solution : type_of% @OMA.S_mo_221852.main := by
  intro m n S
  refine ⟨fun C hC => OMA.Sol221852.part1 S C hC, fun p hp => OMA.Sol221852.part2 S p hp, ?_⟩
  intro r p hp hr
  refine ⟨(OMA.Sol221852.part2 S p hp).1, fun C hC => ?_⟩
  obtain ⟨q, hq, hql⟩ := OMA.Sol221852.part1 S C hC
  have h1 := (OMA.Sol221852.part2 S p hp).2
  have h2 := hr q hq
  rw [hql] at h2
  exact h1.trans h2
