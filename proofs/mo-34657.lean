import OMAStatements.S_mo_34657
open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_34657.main := by
  intro L K _ _ F U₀ ρ huniv
  have hc : ∀ {A1 A2 A3 : Lᵒᵖ} {B1 B2 B3 : K} (a : A1 ⟶ A2) (a' : A2 ⟶ A3)
      (b : B1 ⟶ B2) (b' : B2 ⟶ B3) (x : F.obj (A1, B1)),
      F.map (X := (A2, B2)) (Y := (A3, B3)) (a', b')
        (F.map (X := (A1, B1)) (Y := (A2, B2)) (a, b) x) =
      F.map (X := (A1, B1)) (Y := (A3, B3)) (a ≫ a', b ≫ b') x := by
    intro A1 A2 A3 B1 B2 B3 a a' b b' x
    rw [← FunctorToTypes.map_comp_apply]
    rfl
  have hid : ∀ (A : Lᵒᵖ) (B : K) (x : F.obj (A, B)),
      F.map (X := (A, B)) (Y := (A, B)) (𝟙 A, 𝟙 B) x = x := by
    intro A B x
    exact FunctorToTypes.map_id_apply F x
  have inj : ∀ (A : L) (B : K) (h1 h2 : U₀ A ⟶ B),
      F.map (X := (op A, U₀ A)) (Y := (op A, B)) (𝟙 (op A), h1) (ρ A) =
      F.map (X := (op A, U₀ A)) (Y := (op A, B)) (𝟙 (op A), h2) (ρ A) → h1 = h2 := by
    intro A B h1 h2 h
    exact (huniv A B _).unique h rfl
  choose m hm _ using fun (A A' : L) (f : A ⟶ A') =>
    huniv A (U₀ A') (F.map (X := (op A', U₀ A')) (Y := (op A, U₀ A')) (f.op, 𝟙 (U₀ A')) (ρ A'))
  have h4 : ∀ {A A' : L} {B B' : K} (f : A ⟶ A') (g : B ⟶ B') (h : U₀ A' ⟶ B),
      F.map (X := (op A', B)) (Y := (op A, B')) (f.op, g)
        (F.map (X := (op A', U₀ A')) (Y := (op A', B)) (𝟙 (op A'), h) (ρ A')) =
      F.map (X := (op A, U₀ A)) (Y := (op A, B')) (𝟙 (op A), m A A' f ≫ h ≫ g) (ρ A) := by
    intro A A' B B' f g h
    have e1 := hc (𝟙 (op A')) f.op h g (ρ A')
    have e2 := hc f.op (𝟙 (op A)) (𝟙 (U₀ A')) (h ≫ g) (ρ A')
    have e3 := hc (𝟙 (op A)) (𝟙 (op A)) (m A A' f) (h ≫ g) (ρ A)
    simp only [Category.id_comp, Category.comp_id] at e1 e2 e3
    rw [e1, ← e2, ← hm A A' f, e3]
  refine ⟨fun {A A'} f => m A A' f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro A
    apply inj
    show F.map (X := (op A, U₀ A)) (Y := (op A, U₀ A)) (𝟙 (op A), m A A (𝟙 A)) (ρ A) = _
    rw [hm A A (𝟙 A)]
    rfl
  · intro A B C f g
    apply inj
    show F.map (X := (op A, U₀ A)) (Y := (op A, U₀ C)) (𝟙 (op A), m A C (f ≫ g)) (ρ A) =
      F.map (X := (op A, U₀ A)) (Y := (op A, U₀ C)) (𝟙 (op A), m A B f ≫ m B C g) (ρ A)
    rw [hm A C (f ≫ g)]
    have e1 := h4 f (𝟙 (U₀ C)) (m B C g)
    simp only [Category.comp_id] at e1
    rw [← e1, hm B C g]
    have e2 := hc g.op f.op (𝟙 (U₀ C)) (𝟙 (U₀ C)) (ρ C)
    simp only [Category.comp_id] at e2
    rw [e2]
    rfl
  · intro A A' f
    exact hm A A' f
  · intro A A' B B' f g h
    exact h4 f g h
  · intro map' ⟨_, _, h3, _⟩
    funext A A' f
    apply inj
    show F.map (X := (op A, U₀ A)) (Y := (op A, U₀ A')) (𝟙 (op A), map' f) (ρ A) =
      F.map (X := (op A, U₀ A)) (Y := (op A, U₀ A')) (𝟙 (op A), m A A' f) (ρ A)
    rw [h3 f, hm A A' f]
