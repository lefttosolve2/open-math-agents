import OMAStatements.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    -- Notice -ξ is also cyclic and separating!
    have hneg : OMA.S_mo_273758.CyclicSeparating π.toAlgHom (-ξ) := by
      refine ⟨?_, ?_⟩
      · have hrange : (Set.range fun a : A => π.toAlgHom a (-ξ)) =
            Set.range fun a : A => π.toAlgHom a ξ := by
          ext y
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨-a, ?_⟩
            simp
          · rintro ⟨a, rfl⟩
            refine ⟨-a, ?_⟩
            simp
        rw [hrange]
        exact hξ.1
      · intro a ha
        apply hξ.2 a
        simpa using ha
    have hξneg : -ξ = ξ := huniq (-ξ) hneg
    have hξ0 : ξ = 0 := by
      have h2 : (2 : ℂ) • ξ = 0 := by
        calc (2 : ℂ) • ξ = ξ + ξ := two_smul ℂ ξ
          _ = ξ + (-ξ) := by rw [hξneg]
          _ = 0 := add_neg_cancel ξ
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    subst hξ0
    constructor
    · refine ⟨fun a b => ?_⟩
      have ha : a = 0 := hξ.2 a (by simp)
      have hb : b = 0 := hξ.2 b (by simp)
      rw [ha, hb]
    · refine ⟨fun x y => ?_⟩
      have hrange : (Set.range fun a : A => π.toAlgHom a (0 : H)) = {(0 : H)} := by
        ext z
        simp [eq_comm]
      have hdense := hξ.1
      rw [hrange, dense_iff_closure_eq, isClosed_singleton.closure_eq] at hdense
      have hx : x = 0 := by
        have : x ∈ ({(0 : H)} : Set H) := by rw [hdense]; exact Set.mem_univ x
        exact Set.mem_singleton_iff.mp this
      have hy : y = 0 := by
        have : y ∈ ({(0 : H)} : Set H) := by rw [hdense]; exact Set.mem_univ y
        exact Set.mem_singleton_iff.mp this
      rw [hx, hy]
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, ?_⟩, fun y _ => hH.elim y 0⟩
    · have hrange : (Set.range fun a : A => π.toAlgHom a (0 : H)) = Set.univ := by
        ext z
        simp only [Set.mem_range, Set.mem_univ, iff_true]
        exact ⟨0, by simp [hH.elim 0 z]⟩
      rw [hrange]
      exact dense_univ
    · intro a _
      exact hA.elim a 0
