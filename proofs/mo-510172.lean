import OMAStatements.S_mo_510172
import Mathlib

open OMA.S_mo_510172
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_510172.main := by
  intro G _ _ _ _ t _ _ _ _ _
  refine ⟨t, inferInstance, inferInstance, ?_⟩
  haveI : WeaklyLocallyCompactSpace G := ⟨fun x => by
    by_cases hsub : Subsingleton G
    · refine ⟨{x}, isCompact_singleton, ?_⟩
      have huniv : ({x} : Set G) = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim y x
      rw [huniv]
      exact Filter.univ_mem
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨u, v, huv⟩ := exists_pair_ne G
      have he : ∃ e : G, 0 < e := by
        rcases lt_or_gt_of_ne huv with h | h
        · exact ⟨v - u, sub_pos.mpr h⟩
        · exact ⟨u - v, sub_pos.mpr h⟩
      obtain ⟨e, he0⟩ := he
      refine ⟨Set.Icc (x - e) (x + e), isCompact_Icc, ?_⟩
      exact Filter.mem_of_superset (Ioo_mem_nhds (sub_lt_self x he0) (lt_add_of_pos_right x he0))
        Set.Ioo_subset_Icc_self⟩
  infer_instance
