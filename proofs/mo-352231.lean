import OMAStatements.S_mo_352231

open TopologicalSpace Cardinal
open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_352231.main := by
  intro X Y _ _
  let e : C(X, Y) ≃ Σ P : Opens Y → Opens X, (x : X) → OMA.S_mo_352231.profileFiber P x :=
    { toFun := fun f =>
        ⟨fun U => ⟨f ⁻¹' U, U.isOpen.preimage f.continuous⟩, fun x => ⟨f x, fun _ => Iff.rfl⟩⟩
      invFun := fun ⟨P, g⟩ =>
        ⟨fun x => (g x).1, by
          rw [continuous_def]
          intro U hU
          have hpre : (fun x => (g x).1) ⁻¹' U = (P ⟨U, hU⟩ : Set X) := by
            ext x
            exact (g x).2 ⟨U, hU⟩
          rw [hpre]
          exact (P ⟨U, hU⟩).isOpen⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun ⟨P, g⟩ => by
        have hcont : Continuous (fun x => (g x).1) := by
          rw [continuous_def]
          intro U hU
          have hpre : (fun x => (g x).1) ⁻¹' U = (P ⟨U, hU⟩ : Set X) := by
            ext x
            exact (g x).2 ⟨U, hU⟩
          rw [hpre]
          exact (P ⟨U, hU⟩).isOpen
        have hP : (fun U : Opens Y => (⟨(fun x => (g x).1) ⁻¹' U, U.isOpen.preimage hcont⟩ : Opens X)) = P := by
          ext U x
          exact (g x).2 U
        have hheq : ∀ (P₁ P₂ : Opens Y → Opens X) (h : P₁ = P₂)
            (g₁ : (x : X) → OMA.S_mo_352231.profileFiber P₁ x)
            (g₂ : (x : X) → OMA.S_mo_352231.profileFiber P₂ x),
            (∀ x, (g₁ x).1 = (g₂ x).1) → HEq g₁ g₂ := by
          rintro P₁ _ rfl g₁ g₂ hg
          exact heq_of_eq (funext fun x => Subtype.ext (hg x))
        exact Sigma.ext hP (hheq _ _ hP _ _ fun _ => rfl) }
  simp only [Cardinal.mk_congr e, Cardinal.mk_sigma, Cardinal.mk_pi]
