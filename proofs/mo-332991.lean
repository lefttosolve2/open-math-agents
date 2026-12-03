import OMAStatements.S_mo_332991

namespace OMA.X_mo_332991

open Finset

theorem result : type_of% @OMA.S_mo_332991.main := by
  intro d n
  constructor
  · refine ⟨fun _ l => EuclideanSpace.single l 1, ?_⟩
    intro v v' h
    funext i
    ext l
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h i l
  · intro k hk q
    have hi : ∃ i, k i < d := by
      by_contra! h
      have hs : (∑ _i : Fin n, d) ≤ ∑ i, k i := sum_le_sum fun i _ => h i
      simp at hs
      omega
    obtain ⟨i,hi⟩ := hi
    let W := Submodule.span ℝ (Set.range (q i))
    have hW : W ≠ ⊤ := by
      intro h
      have hh := finrank_le_of_span_eq_top (R := ℝ) h
      simp at hh
      omega
    let R := W.reflection
    refine ⟨i,W,hW,R,?_⟩
    intro v hv hinj hn havoid
    let v' := Function.update v i (R (v i))
    refine ⟨v', ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simpa [v', R.norm_map] using hv i
      · simpa [v', Function.update_of_ne h] using hv j
    · intro j l h
      by_cases hj : j = i
      · subst j
        by_contra! hl
        exact havoid l hl.symm (by simpa [v', Function.update_of_ne hl.symm] using h.symm)
      · by_cases hl : l = i
        · subst l
          exact (havoid j hj (by simpa [v', Function.update_of_ne hj] using h)).elim
        · exact hinj (by simpa [v', Function.update_of_ne hj, Function.update_of_ne hl] using h)
    · intro h
      apply hn
      exact (W.reflection_eq_self_iff _).1 (by simpa [v', R] using congrFun h i)
    · intro j l
      by_cases hj : j = i
      · subst j
        have hfix : R (q i l) = q i l :=
          W.reflection_mem_subspace_eq_self (Submodule.subset_span ⟨l,rfl⟩)
        rw [show v' i = R (v i) by simp [v']]
        calc
          _ = inner ℝ (R (q i l)) (R (v i)) := by rw [hfix]
          _ = _ := R.inner_map_map _ _
      · simp [v', Function.update_of_ne hj]

end OMA.X_mo_332991

theorem OMA.solution : type_of% @OMA.S_mo_332991.main := OMA.X_mo_332991.result
