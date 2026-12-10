import OMAStatements.S_mo_368287
import Mathlib

open Submodule Module in
theorem OMA.solution : type_of% @OMA.S_mo_368287.main := by
  classical
  intro n N v u c hc V U W cost
  refine ⟨fun S => ?_, ?_⟩
  · constructor
    · intro h
      rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
    · intro h
      have hle : W S ≤ W S ⊔ (ℝ ∙ U) := le_sup_left
      have heq := (Submodule.eq_of_le_of_finrank_eq hle h.symm)
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self U)
  · constructor
    · intro hU
      let P := (Finset.univ : Finset (Finset (Fin N))).filter fun T => U ∈ W T
      have hne : P.Nonempty := ⟨Finset.univ, by simp [P, hU]⟩
      obtain ⟨S, hSP, hmin⟩ := P.exists_min_image cost hne
      have hSU : U ∈ W S := (Finset.mem_filter.mp hSP).2
      have hmin' : ∀ T : Finset (Fin N), U ∈ W T → cost S ≤ cost T :=
        fun T hT => hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
      refine ⟨S, ?_, hSU, hmin'⟩
      have hli : LinearIndependent ℝ (fun i : S => V i) := by
        rw [linearIndependent_iff_notMem_span]
        intro i hi
        have himg : (fun j : S => V j) '' (Set.univ \ {i}) = V '' ((S.erase i : Finset _) : Set _) := by
          ext y
          simp only [Set.mem_image, Set.mem_diff, Set.mem_univ, true_and, Set.mem_singleton_iff,
            Finset.coe_erase, Set.mem_diff, Finset.mem_coe]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨j, ⟨j.2, fun h => hj (Subtype.ext h)⟩, rfl⟩
          · rintro ⟨j, ⟨hjS, hji⟩, rfl⟩
            exact ⟨⟨j, hjS⟩, fun h => hji (congrArg Subtype.val h), rfl⟩
        rw [himg] at hi
        have hspan : W (S.erase i) = W S := by
          show span ℝ (V '' ((S.erase i : Finset _) : Set _)) = span ℝ (V '' (S : Set _))
          rw [← span_insert_eq_span hi]
          congr 1
          rw [← Set.image_insert_eq, Finset.coe_erase, Set.insert_diff_singleton,
            Set.insert_eq_of_mem (Finset.mem_coe.mpr i.2)]
        have h1 := hmin' (S.erase i) (by rw [hspan]; exact hSU)
        have h2 : cost S = c i + cost (S.erase i) := by
          show ∑ j ∈ S, c j = c i + ∑ j ∈ S.erase i, c j
          rw [Finset.add_sum_erase _ _ i.2]
        have := hc i
        omega
      have := hli.fintype_card_le_finrank
      simpa using this
    · rintro ⟨S, -, hS, -⟩
      exact span_mono (Set.image_mono (by simp)) hS
