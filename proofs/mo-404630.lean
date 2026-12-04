import OMAStatements.S_mo_404630

open CategoryTheory

namespace OMA.S_mo_404630

private lemma solution_proof :
    ¬ ∃ m : Families, (coyoneda.obj (Opposite.op m)).Faithful ∧
      Function.Surjective (coproductComparison m) := by
  rintro ⟨m, hfaith, hsurj⟩
  have hid_ne : ∀ i : ℕ, 𝟙 (m i) ≠ (0 : m i ⟶ m i) := by
    intro i h0
    let X : Families := fun _ => ModuleCat.of ℚ ℚ
    let f₁ : X ⟶ X := 𝟙 X
    let f₂ : X ⟶ X := fun j => if j = i then (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) else 𝟙 _
    have hmap_eq : (coyoneda.obj (Opposite.op m)).map f₁ = (coyoneda.obj (Opposite.op m)).map f₂ := by
      ext g
      funext j
      change g j ≫ f₁ j = g j ≫ f₂ j
      by_cases hji : j = i
      · subst hji
        have hgj : g j = 0 := by
          calc g j = 𝟙 (m j) ≫ g j := (Category.id_comp _).symm
            _ = 0 ≫ g j := by rw [h0]
            _ = 0 := Limits.zero_comp
        simp [hgj, f₁, f₂]
      · simp [f₁, f₂, hji]
    have hf_eq : f₁ = f₂ := hfaith.map_injective hmap_eq
    have hi : (𝟙 (ModuleCat.of ℚ ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 0 := by
      simpa [f₁, f₂] using congrFun hf_eq i
    have h1 := congrArg (fun k : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => k.hom (1 : ℚ)) hi
    simp at h1
  rcases hsurj (fun i => 𝟙 (m i)) with ⟨f, hf⟩
  classical
  obtain ⟨k, _, hk⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff f.support.finite_toSet)
  have hfk0 : f k = 0 := DFinsupp.notMem_support_iff.mp hk
  have hfk1 : f k = 𝟙 (m k) := congrFun hf k
  rw [hfk0] at hfk1
  exact hid_ne k hfk1.symm

end OMA.S_mo_404630

theorem OMA.solution : type_of% @OMA.S_mo_404630.main :=
  OMA.S_mo_404630.solution_proof
