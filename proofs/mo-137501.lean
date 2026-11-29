import OMAStatements.S_mo_137501

open MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_137501.main := by
  intro n N hn hnil hprim
  -- faithfulness of the evaluation action
  have faithful : ∀ g : N, (∀ x : Fin n, g • x = x) → g = 1 := by
    intro g hg
    ext x
    exact congrArg Fin.val (hg x)
  have a0 : Fin n := ⟨0, by omega⟩
  have a1 : Fin n := ⟨1, by omega⟩
  have : Nontrivial N := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
    refine ⟨⟨g, 1, fun h => ?_⟩⟩
    subst h
    simp at hg
  -- a central element fixing one point is trivial
  have central_fix : ∀ z : N, z ∈ Subgroup.center N → ∀ a : Fin n, z • a = a → z = 1 := by
    intro z hz a ha
    apply faithful
    intro x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N a x
    rw [← mul_smul, ← (Subgroup.mem_center_iff.mp hz g), mul_smul, ha]
  -- the center acts transitively
  have hZ : Subgroup.center N ≠ ⊥ := Group.IsNilpotent.center_ne_bot N
  obtain ⟨⟨c, hc⟩, hc1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ
  have hZtrans : IsPretransitive (Subgroup.center N) (Fin n) := by
    apply IsQuasiPreprimitive.isPretransitive_of_normal
    intro h
    apply hc1
    have := central_fix c hc ⟨0, by omega⟩ ?_
    · exact Subtype.ext (by simpa using congrArg Subtype.val this)
    · have hm : (⟨0, by omega⟩ : Fin n) ∈ fixedPoints (Subgroup.center N) (Fin n) := by
        rw [h]; trivial
      exact hm ⟨c, hc⟩
  -- every element is central
  have all_central : ∀ g : N, g ∈ Subgroup.center N := by
    intro g
    obtain ⟨z, hz⟩ := hZtrans.exists_smul_eq (⟨0, by omega⟩ : Fin n) (g • ⟨0, by omega⟩)
    have hfix : ((z : N)⁻¹ * g) • (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
      have hz' : (z : N) • (⟨0, by omega⟩ : Fin n) = g • ⟨0, by omega⟩ := hz
      rw [mul_smul, ← hz', inv_smul_smul]
    have : (z : N)⁻¹ * g = 1 := by
      apply faithful
      intro x
      obtain ⟨w, rfl⟩ := hZtrans.exists_smul_eq (⟨0, by omega⟩ : Fin n) x
      rw [Subgroup.smul_def w, ← mul_smul, Subgroup.mem_center_iff.mp w.2, mul_smul, hfix]
    rw [inv_mul_eq_one] at this
    rw [← this]; exact z.2
  have comm : ∀ g h : N, g * h = h * g := fun g h =>
    (Subgroup.mem_center_iff.mp (all_central h) g)
  -- the group is simple
  have hsimple : IsSimpleGroup N := by
    refine ⟨fun H hH => ?_⟩
    by_cases hfix : fixedPoints H (Fin n) = Set.univ
    · left
      rw [eq_bot_iff]
      intro h hh
      rw [Subgroup.mem_bot]
      apply faithful
      intro x
      have hx : x ∈ fixedPoints H (Fin n) := by rw [hfix]; trivial
      exact hx ⟨h, hh⟩
    · right
      have ht := IsQuasiPreprimitive.isPretransitive_of_normal (G := N) (X := Fin n) hfix
      rw [eq_top_iff]
      intro g _
      obtain ⟨h, hh⟩ := ht.exists_smul_eq (⟨0, by omega⟩ : Fin n) (g • ⟨0, by omega⟩)
      have hh' : (h : N) • (⟨0, by omega⟩ : Fin n) = g • ⟨0, by omega⟩ := hh
      have : (h : N)⁻¹ * g = 1 :=
        central_fix _ (all_central _) _ (by rw [mul_smul, ← hh', inv_smul_smul])
      rw [inv_mul_eq_one] at this
      rw [← this]; exact h.2
  have : IsMulCommutative N := ⟨⟨comm⟩⟩
  have hprime : (Nat.card N).Prime := hsimple.prime_card
  -- regularity: g ↦ g • 0 is a bijection
  have hcard : Nat.card N = n := by
    have hbij : Function.Bijective (fun g : N => g • (⟨0, by omega⟩ : Fin n)) := by
      constructor
      · intro g h hgh
        have : h⁻¹ * g = 1 := central_fix _ (all_central _) (⟨0, by omega⟩ : Fin n)
          (by simp only at hgh; rw [mul_smul, hgh, inv_smul_smul])
        rw [inv_mul_eq_one] at this
        exact this.symm
      · intro x
        exact MulAction.exists_smul_eq N _ x
    rw [Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
  have : Fact (Nat.card N).Prime := ⟨hprime⟩
  exact ⟨hcard ▸ hprime, isCyclic_of_prime_card rfl, hcard⟩
