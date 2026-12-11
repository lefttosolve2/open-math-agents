import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2

/-!
The maximal vertices of any one monochromatic closure absorb the whole graph.
If their joint comparability graph admits an `n`-coloring, its color classes
already give `n` absorbing antichains. Thus a bound `n` only needs to be
proved when the maximal set in every closure fails to admit that coloring.
-/

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2_H2_R1

private theorem reaches_maximal {V : Type} [Fintype V] (A : V → V → Prop)
    (hirr : Std.Irrefl (Relation.TransGen A)) (x : V) :
    ∃ y, (x = y ∨ Relation.TransGen A x y) ∧ ∀ z, ¬ Relation.TransGen A y z := by
  letI : Preorder V :=
    { le := fun a b => a = b ∨ Relation.TransGen A a b
      le_refl := fun _ => Or.inl rfl
      le_trans := by
        rintro a b c (rfl | hab) (rfl | hbc)
        · exact Or.inl rfl
        · exact Or.inr hbc
        · exact Or.inr hab
        · exact Or.inr (hab.trans hbc) }
  obtain ⟨y, hxy, hy⟩ := (Set.toFinite (Set.univ : Set V)).exists_le_maximal (Set.mem_univ x)
  refine ⟨y, hxy, ?_⟩
  intro z hyz
  have hzy : z = y ∨ Relation.TransGen A z y := hy.2 (Set.mem_univ z) (Or.inr hyz)
  rcases hzy with rfl | hzy
  · exact hirr.irrefl _ hyz
  · exact hirr.irrefl _ (hyz.trans hzy)

private theorem absorb_of_colored_maxima {k n : ℕ} {V : Type} [Fintype V]
    (A : Fin k → V → V → Prop) (c : Fin k) (hirr : Std.Irrefl (Relation.TransGen (A c)))
    (f : V → Fin n) (hf : ∀ x y, (∀ z, ¬ Relation.TransGen (A c) x z) →
      (∀ z, ¬ Relation.TransGen (A c) y z) →
      ∀ i, Relation.TransGen (A i) x y → f x ≠ f y) :
    ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ j, ¬ Relation.TransGen (A j) x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ j, Relation.TransGen (A j) x y := by
  let I (i : Fin n) : Set V := {x | (∀ z, ¬ Relation.TransGen (A c) x z) ∧ f x = i}
  refine ⟨I, ?_, ?_⟩
  · intro i x hx y hy j hxy
    exact hf x y hx.1 hy.1 j hxy (hx.2.trans hy.2.symm)
  · intro x
    obtain ⟨y, rfl | hxy, hy⟩ := reaches_maximal (A c) hirr x
    · exact Or.inl (Set.mem_iUnion.mpr ⟨f x, hy, rfl⟩)
    · exact Or.inr ⟨y, Set.mem_iUnion.mpr ⟨f y, hy, rfl⟩, c, hxy⟩

/-- The three-color case where every maximal set requires more than the proposed bound. -/
def H1 : Prop := ∀ k : ℕ, k = 3 → ∃ n : ℕ,
  ∀ (V : Type) [Fintype V] (A : Fin k → V → V → Prop),
    let R := fun i => Relation.TransGen (A i)
    (∀ i, Std.Irrefl (R i)) →
    (∀ i x y, A i x y → (∀ j, R j x y → j = i) ∧ (∀ j, ¬ R j y x) ∧
      (¬ ∃ z, R i x z ∧ R i z y)) →
    (∀ c, ¬ ∃ rank : V → Fin k, ∀ x y, R c x y → rank x < rank y) →
    (∃ c d x y, R c x y ∧ R d y x) →
    (∀ c, ¬ ∃ f : V → Fin n, ∀ x y, (∀ z, ¬ R c x z) → (∀ z, ¬ R c y z) →
      ∀ i, R i x y → f x ≠ f y) →
    ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y

/-- The case of at least four colors, with the same obstruction in every maximal set. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → ∃ n : ℕ,
  ∀ (V : Type) [Fintype V] (A : Fin k → V → V → Prop),
    let R := fun i => Relation.TransGen (A i)
    (∀ i, Std.Irrefl (R i)) →
    (∀ i x y, A i x y → (∀ j, R j x y → j = i) ∧ (∀ j, ¬ R j y x) ∧
      (¬ ∃ z, R i x z ∧ R i z y)) →
    (∀ c, ¬ ∃ rank : V → Fin k, ∀ x y, R c x y → rank x < rank y) →
    (∃ c d x y, R c x y ∧ R d y x) →
    (∀ c, ¬ ∃ f : V → Fin n, ∀ x y, (∀ z, ¬ R c x z) → (∀ z, ¬ R c y z) →
      ∀ i, R i x y → f x ≠ f y) →
    ∃ I : Fin n → Set V,
      (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ∀ c, ¬ R c x y) ∧
      ∀ x, x ∈ (⋃ i, I i) ∨ ∃ y ∈ (⋃ i, I i), ∃ c, R c x y

theorem main : H1 → H2 → OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2.H2 := by
  classical
  intro h₁ h₂ k hk
  have hcases : k = 3 ∨ 4 ≤ k := by omega
  obtain ⟨n, core⟩ := hcases.elim (h₁ k) (h₂ k)
  refine ⟨n, ?_⟩
  intro V _ A hessential htall hopp
  by_cases h : ∃ (c : Fin k) (f : V → Fin n), ∀ x y,
      (∀ z, ¬ Relation.TransGen (A c) x z) → (∀ z, ¬ Relation.TransGen (A c) y z) →
      ∀ i, Relation.TransGen (A i) x y → f x ≠ f y
  · obtain ⟨c, f, hf⟩ := h
    exact absorb_of_colored_maxima A c (hessential.1 c) f hf
  · exact core V A hessential.1 hessential.2 htall hopp (fun c hc => h ⟨c, hc⟩)

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R2_H2_R1
