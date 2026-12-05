import OMAStatements.S_mo_163354

open Polynomial OMA.S_mo_163354

lemma OMA.mo163354_rels (n : ℕ) {G : Type} [Group G] (m : G) : ∀ r ∈ braidRels n,
    FreeGroup.lift (fun _ : Fin (n - 1) => m) r = 1 := by
  rintro r ⟨i, j, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp

/-- A unit matrix `M = [[X,1],[1,0]]` over `ℝ[X]` with `M - M⁻¹ = X`, and a homomorphism from the
braid group sending every Artin generator to `M`. -/
lemma OMA.mo163354_hom (n : ℕ) :
    ∃ (M : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) (φ : B n →* (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ),
      (M : Matrix (Fin 2) (Fin 2) ℝ[X]) = !![X, 1; 1, 0] ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ[X]) -
        ((M⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X])
        = (X : ℝ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) ∧
      ∀ i : Fin (n - 1), φ (σ i) = M := by
  have h1 : (!![X, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ[X]) * !![0, 1; 1, -X] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : (!![0, 1; 1, -X] : Matrix (Fin 2) (Fin 2) ℝ[X]) * !![X, 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hr : ∀ r ∈ braidRels n,
      FreeGroup.lift (fun _ : Fin (n - 1) =>
        (⟨!![X, 1; 1, 0], !![0, 1; 1, -X], h1, h2⟩ : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ)) r = 1 :=
    OMA.mo163354_rels n _
  refine ⟨⟨!![X, 1; 1, 0], !![0, 1; 1, -X], h1, h2⟩, PresentedGroup.toGroup hr, rfl, ?_, ?_⟩
  · rw [← Units.inv_eq_val_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i
    simp [σ]

lemma OMA.mo163354_two (n : ℕ) (hn : 2 ≤ n) :
    ∃ f0 f1 : B n → ℝ[X],
      (f0 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
        f0 (u * σ i * v) - f0 (u * (σ i)⁻¹ * v) = X * f0 (u * v)) ∧
      (f1 1 = 1 ∧ ∀ (u v : B n) (i : Fin (n - 1)),
        f1 (u * σ i * v) - f1 (u * (σ i)⁻¹ * v) = X * f1 (u * v)) ∧
      f0 ≠ f1 := by
  obtain ⟨M, φ, hM, hkey, hσ⟩ := OMA.mo163354_hom n
  have hsk : ∀ a : Fin 2, ∀ (u v : B n) (i : Fin (n - 1)),
      ((φ (u * σ i * v) : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X]) a a -
      ((φ (u * (σ i)⁻¹ * v) : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X]) a a =
      X * ((φ (u * v) : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X]) a a := by
    intro a u v i
    simp only [map_mul, map_inv, hσ, Units.val_mul]
    rw [← Matrix.sub_apply, ← sub_mul, ← mul_sub, hkey]
    simp
  refine ⟨fun g => ((φ g : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X]) 0 0,
    fun g => ((φ g : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X]) 1 1,
    ⟨by simp, hsk 0⟩, ⟨by simp, hsk 1⟩, ?_⟩
  intro h
  have h2 := congrFun h (σ (⟨0, by omega⟩ : Fin (n - 1)))
  simp only [hσ, hM] at h2
  simp at h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163354.main) := by
  rintro ⟨n, hn, h | h⟩
  · obtain ⟨f, ⟨h1, h2⟩, _⟩ := h
    have h3 := congrArg (Polynomial.eval 0) (h2 1 1 ⟨0, by omega⟩)
    simp [h1] at h3
  · obtain ⟨f, _, huniq⟩ := h
    obtain ⟨f0, f1, h0, h1, hne⟩ := OMA.mo163354_two n hn
    exact hne ((huniq f0 h0).trans (huniq f1 h1).symm)
