import OMAStatements.S_mo_273758

open Set OMA.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    have hneg : CyclicSeparating π.toAlgHom (-ξ) := by
      have hr : Set.range (fun a : A ↦ π a (-ξ)) = Set.range (fun a : A ↦ π a ξ) := by
        ext y
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨-a, by simp⟩
        · rintro ⟨a, rfl⟩
          exact ⟨-a, by simp⟩
      refine ⟨?_, fun a ha ↦ hξ.2 a ?_⟩
      · simpa only [StarAlgHom.coe_toAlgHom, hr] using hξ.1
      · simpa only [StarAlgHom.coe_toAlgHom, map_neg, neg_eq_zero] using ha
    have he : -ξ = ξ := huniq (-ξ) hneg
    have h₂ : (2 : ℂ) • ξ = 0 := by
      calc
        _ = ξ + ξ := two_smul ℂ ξ
        _ = ξ + -ξ := congrArg (ξ + ·) he.symm
        _ = 0 := add_neg_cancel _
    have hz := (smul_eq_zero.1 h₂).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    subst ξ
    have hd := hξ.1
    have hH (x : H) : x = 0 := by
      have hx := hd x
      simpa using hx
    have hA (a : A) : a = 0 := hξ.2 a (map_zero _)
    exact ⟨⟨fun a b ↦ (hA a).trans (hA b).symm⟩, ⟨fun x y ↦ (hH x).trans (hH y).symm⟩⟩
  · rintro ⟨hA, hH⟩
    let : Subsingleton A := hA
    let : Subsingleton H := hH
    refine ⟨0, ⟨?_, fun a _ ↦ Subsingleton.elim _ _⟩, fun x _ ↦ Subsingleton.elim _ _⟩
    intro x
    exact subset_closure (show x ∈ Set.range fun a : A ↦ π.toAlgHom a (0 : H) from
      ⟨0, Subsingleton.elim _ _⟩)
