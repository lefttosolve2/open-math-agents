import OMAStatements.S_mo_273758

open OMA.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, ⟨hc, hs⟩, hu⟩
    have hr : (Set.range fun a : A => π.toAlgHom a (-ξ)) =
        Set.range (fun a : A => π.toAlgHom a ξ) := by
      ext y
      constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨-a, by simp⟩
    have he : -ξ = ξ := hu (-ξ) ⟨hr ▸ hc, fun a ha => hs a (by simpa using ha)⟩
    have hz : ξ = 0 := by
      have ht : (2 : ℂ) • ξ = 0 := by simpa [two_smul, he] using neg_add_cancel ξ
      exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
    subst ξ
    have hRange : (Set.range fun a : A => π.toAlgHom a (0 : H)) = {0} := by
      simp
    rw [hRange, dense_iff_closure_eq, isClosed_singleton.closure_eq] at hc
    refine ⟨⟨fun a b => (hs a (map_zero _)).trans (hs b (map_zero _)).symm⟩,
      ⟨fun x y => ?_⟩⟩
    have hzero (z : H) : z = 0 := by
      have : z ∈ ({0} : Set H) := hc.symm ▸ Set.mem_univ z
      simpa using this
    exact (hzero x).trans (hzero y).symm
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, fun a _ => Subsingleton.elim a 0⟩, fun y _ => Subsingleton.elim y 0⟩
    intro y
    exact subset_closure ⟨0, Subsingleton.elim _ _⟩
