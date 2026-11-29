import OMAStatements.S_mo_85703
import Mathlib

/-!
# MO 85703: a global deletion schedule isolates a colouring by red-edge counts

AI-assisted (Claude). Credit @timlantin. Statement by @jaredwilder.
Source: MathOverflow question 85703.

Proof: take the schedule to be a list of all edges. Consecutive red counts
differ by exactly one when the deleted edge is red and by zero otherwise, so
equal count sequences force equal red-edge sets. The Ramsey hypothesis is
not used.
-/

namespace OMA.P85703

open OMA.S_mo_85703

theorem step {N : ℕ} (G : Colouring N) (L : List (Edge N)) (hL : L.Nodup)
    (i : ℕ) (hi : i < L.length) :
    redCountAfter G L i = redCountAfter G L (i + 1) + (if L[i] ∈ G then 1 else 0) := by
  classical
  have hnd := hL.sublist (List.take_sublist (i + 1) L)
  rw [List.take_succ_eq_append_getElem hi] at hnd
  have hnot : L[i] ∉ (L.take i).toFinset := by
    intro hmem
    rw [List.mem_toFinset] at hmem
    have := (List.nodup_append.1 hnd).2.2 _ hmem L[i] (by simp)
    exact this rfl
  have hset : (L.take (i + 1)).toFinset = insert L[i] (L.take i).toFinset := by
    rw [List.take_succ_eq_append_getElem hi]
    ext x
    simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_singleton]
    tauto
  unfold redCountAfter
  rw [hset, Finset.sdiff_insert]
  by_cases h : L[i] ∈ G
  · rw [if_pos h, Finset.card_erase_of_mem (by simp [h, hnot])]
    have : 0 < (G \ (L.take i).toFinset).card :=
      Finset.card_pos.2 ⟨L[i], by simp [h, hnot]⟩
    omega
  · rw [if_neg h, Finset.erase_eq_of_notMem (by simp [h])]
    rfl

end OMA.P85703

theorem OMA.solution : type_of% @OMA.S_mo_85703.main := by
  intro N m k S Gce _ _
  refine ⟨Finset.univ.toList, Finset.nodup_toList _, Finset.toList_toFinset _, ?_⟩
  intro G _ h
  ext e
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 (Finset.mem_univ e))
  have a := OMA.P85703.step G _ (Finset.nodup_toList _) i hi
  have b := OMA.P85703.step Gce _ (Finset.nodup_toList _) i hi
  rw [h i, h (i + 1)] at a
  constructor
  · intro h1
    by_contra h2
    rw [if_pos h1] at a
    rw [if_neg h2] at b
    omega
  · intro h1
    by_contra h2
    rw [if_neg h2] at a
    rw [if_pos h1] at b
    omega
