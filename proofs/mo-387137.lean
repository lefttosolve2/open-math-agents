import OMAStatements.S_mo_387137

namespace M387137
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

section
variable (V : Type*) [Category V] [MonoidalCategory V] [HasInitial V] {S : Type*}

open Classical in
noncomputable def H (x y : S) : V := if x = y then 𝟙_ V else ⊥_ V

variable {V}

lemma H_self (x : S) : H V x x = 𝟙_ V := if_pos rfl

noncomputable def Hinit {x y : S} (h : x ≠ y) : IsInitial (H V x y) :=
  IsInitial.ofIso initialIsInitial (eqToIso (if_neg h : H V x y = ⊥_ V).symm)

variable (hL : ∀ X : V, IsInitial ((⊥_ V) ⊗ X)) (hR : ∀ X : V, IsInitial (X ⊗ (⊥_ V)))

noncomputable def tL {I : V} (hI : IsInitial I) (A : V) : IsInitial (I ⊗ A) :=
  IsInitial.ofIso (hL A) (whiskerRightIso (initialIsInitial.uniqueUpToIso hI) A)

noncomputable def tR {I : V} (hI : IsInitial I) (A : V) : IsInitial (A ⊗ I) :=
  IsInitial.ofIso (hR A) (whiskerLeftIso A (initialIsInitial.uniqueUpToIso hI))

noncomputable def srcInit (x y z : S) (h : ¬ (x = y ∧ y = z)) : IsInitial (H V x y ⊗ H V y z) := by
  by_cases hxy : x = y
  · have hyz : y ≠ z := fun e => h ⟨hxy, e⟩
    exact tR hR (Hinit hyz) _
  · exact tL hL (Hinit hxy) _

open Classical in
noncomputable def comp (x y z : S) : H V x y ⊗ H V y z ⟶ H V x z :=
  if h : x = y ∧ y = z then
    eqToHom (by obtain ⟨rfl, rfl⟩ := h; rw [H_self] : H V x y ⊗ H V y z = 𝟙_ V ⊗ 𝟙_ V) ≫
      (λ_ (𝟙_ V)).hom ≫ eqToHom (by obtain ⟨rfl, rfl⟩ := h; rw [H_self] : 𝟙_ V = H V x z)
  else (srcInit hL hR x y z h).to _

lemma comp_diag (x : S) : comp hL hR x x x =
    eqToHom (by rw [H_self] : H V x x ⊗ H V x x = 𝟙_ V ⊗ 𝟙_ V) ≫ (λ_ (𝟙_ V)).hom ≫
      eqToHom ((H_self x).symm : 𝟙_ V = H V x x) := by
  rw [comp, dif_pos ⟨rfl, rfl⟩]

noncomputable def enr : EnrichedCategory V S where
  Hom := H V
  id x := eqToHom (H_self x).symm
  comp := comp hL hR
  id_comp X Y := by
    by_cases h : X = Y
    · subst h
      rw [comp_diag]
      have key : ∀ (A : V) (hA : A = 𝟙_ V) (p : A ⊗ A = 𝟙_ V ⊗ 𝟙_ V),
          (λ_ A).inv ≫ eqToHom hA.symm ▷ A ≫ eqToHom p ≫ (λ_ (𝟙_ V)).hom ≫ eqToHom hA.symm
            = 𝟙 _ := by
        intro A hA p; subst hA; simp
      exact key _ (H_self X) _
    · exact (Hinit h).hom_ext _ _
  comp_id X Y := by
    by_cases h : X = Y
    · subst h
      rw [comp_diag]
      have key : ∀ (A : V) (hA : A = 𝟙_ V) (p : A ⊗ A = 𝟙_ V ⊗ 𝟙_ V),
          (ρ_ A).inv ≫ A ◁ eqToHom hA.symm ≫ eqToHom p ≫ (λ_ (𝟙_ V)).hom ≫ eqToHom hA.symm
            = 𝟙 _ := by
        intro A hA p; subst hA; simp [unitors_equal]
      exact key _ (H_self X) _
    · exact (Hinit h).hom_ext _ _
  assoc W X Y Z := by
    by_cases h : W = X ∧ X = Y ∧ Y = Z
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [comp_diag]
      have key : ∀ (A : V) (hA : A = 𝟙_ V) (p : A ⊗ A = 𝟙_ V ⊗ 𝟙_ V),
          (α_ A A A).inv ≫ (eqToHom p ≫ (λ_ (𝟙_ V)).hom ≫ eqToHom hA.symm) ▷ A ≫
            eqToHom p ≫ (λ_ (𝟙_ V)).hom ≫ eqToHom hA.symm
            = A ◁ (eqToHom p ≫ (λ_ (𝟙_ V)).hom ≫ eqToHom hA.symm) ≫
              eqToHom p ≫ (λ_ (𝟙_ V)).hom ≫ eqToHom hA.symm := by
        intro A hA p; subst hA; simp; monoidal
      exact key _ (H_self W) _
    · have hI : IsInitial (H V W X ⊗ (H V X Y ⊗ H V Y Z)) := by
        by_cases hWX : W = X
        · exact tR hR (srcInit hL hR X Y Z (fun e => h ⟨hWX, e⟩)) _
        · exact tL hL (Hinit hWX) _
      exact hI.hom_ext _ _

end

theorem sol :
    ∀ (V : Type*) [Category V] [MonoidalCategory V] [HasInitial V],
      (∀ X : V, IsInitial ((⊥_ V) ⊗ X)) →
      (∀ X : V, IsInitial (X ⊗ (⊥_ V))) →
      ∀ S : Type*,
        ∃ C : EnrichedCategory V S,
          (∀ x, C.Hom x x = 𝟙_ V) ∧
          (∀ x y, x ≠ y → C.Hom x y = ⊥_ V) := by
  intro V _ _ _ hL hR S
  exact ⟨enr hL hR, fun x => H_self x, fun x y h => if_neg h⟩

end M387137

theorem OMA.solution : type_of% @OMA.S_mo_387137.main := M387137.sol
