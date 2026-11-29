import OMAStatements.S_mo_258686

theorem OMA.solution : type_of% @OMA.S_mo_258686.main := by
  have hmem : ∀ U : Set OMA.S_mo_258686.G, IsOpen U → (1 : OMA.S_mo_258686.G) ∈ U →
      ∃ y : OMA.S_mo_258686.G, y ∈ U ∧ y ≠ 1 ∧ y ^ 2 = 1 := by
    intro U hU h1U
    obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hU 1 h1U
    let k : ℕ := I.sup id + 1
    have hk : k ∉ I := fun h => by
      have hle : k ≤ I.sup id := Finset.le_sup (f := id) h
      omega
    let y : OMA.S_mo_258686.G := Function.update 1 k (-1)
    have hneg_ne : (-1 : Circle) ≠ 1 := fun h => by
      have hc : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val h
      rw [Circle.coe_neg, Circle.coe_one] at hc
      norm_num at hc
    refine ⟨y, hpi (fun i hi => ?_), fun hy => hneg_ne ?_, ?_⟩
    · have hik : i ≠ k := fun h => hk (h ▸ Finset.mem_coe.mp hi)
      change Function.update (1 : OMA.S_mo_258686.G) k (-1) i ∈ u i
      rw [Function.update_of_ne hik]
      exact (hu i (Finset.mem_coe.mp hi)).2
    · have hk' := congrFun hy k
      change Function.update (1 : OMA.S_mo_258686.G) k (-1) k = 1 at hk'
      rwa [Function.update_self] at hk'
    · funext i
      change (Function.update (1 : OMA.S_mo_258686.G) k (-1) i) ^ 2 = 1
      by_cases hi : i = k
      · subst hi
        rw [Function.update_self]
        apply Subtype.ext
        rw [sq, Circle.coe_mul, Circle.coe_neg, Circle.coe_one]
        norm_num
      · rw [Function.update_of_ne hi]
        exact one_pow 2
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy, hne, _⟩ := hmem {1} (@isOpen_discrete _ _ h {1}) rfl
    exact hne hy
  · rintro ⟨U, hU, h1U, hdiv⟩
    obtain ⟨y, hyU, hyne, hy2⟩ := hmem U hU h1U
    obtain ⟨z, _, hz⟩ := hdiv 1 h1U 2 (by omega)
    exact hyne ((hz y ⟨hyU, hy2⟩).trans (hz 1 ⟨h1U, one_pow 2⟩).symm)
