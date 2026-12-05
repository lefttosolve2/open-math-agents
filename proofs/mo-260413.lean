import OMAStatements.S_mo_260413

/-!
Proof. Write `T i k = l i k ≫ (L.inc i ▷ C) ≫ (α_ A B C).hom : D ⟶ A ⊗ (B ⊗ C)`.
The splitting `R` of `B ⊗ C` induces a decomposition of `Hom(D, A ⊗ (B ⊗ C))`: for any `T`,
`T = ∑ j, (T ≫ A ◁ R.proj j) ≫ A ◁ R.inc j` (from `R.total`), and expanding each
`T ≫ A ◁ R.proj j` in the basis `r j` gives the expansion of `T` in the family
`r j n ≫ A ◁ R.inc j`. So `F ⟨j, n⟩ ⟨i, k⟩ := (r j).repr (T i k ≫ A ◁ R.proj j) n` works.

Uniqueness: composing any solution with `A ◁ R.proj j0` kills the summands with `j ≠ j0`
(by `R.offDiag`) and leaves `∑ n, F ⟨j0, n⟩ ⟨i, k⟩ • r j0 n = T i k ≫ A ◁ R.proj j0`
(by `R.diag`), so the coefficients are the basis coordinates and are determined.
-/

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_260413.main := by
  intro G _ _ A B C D _ _ _ _ _ I J _ _ L R K N _ _ l r
  have proj : ∀ (c : (Σ j, N j) → ℂ) (j0 : J),
      (∑ j, ∑ n, c ⟨j, n⟩ • (r j n ≫ (A ◁ R.inc j))) ≫ (A ◁ R.proj j0) =
        ∑ n, c ⟨j0, n⟩ • r j0 n := by
    intro c j0
    rw [Preadditive.sum_comp, Finset.sum_eq_single j0]
    · rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Linear.smul_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, R.diag,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    · intro j _ hj
      rw [Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [Linear.smul_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        R.offDiag j j0 hj, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have recon : ∀ T : D ⟶ A ⊗ (B ⊗ C),
      ∑ j, ∑ n, (r j).repr (T ≫ (A ◁ R.proj j)) n • (r j n ≫ (A ◁ R.inc j)) = T := by
    intro T
    have hj : ∀ j, ∑ n, (r j).repr (T ≫ (A ◁ R.proj j)) n • (r j n ≫ (A ◁ R.inc j)) =
        (T ≫ (A ◁ R.proj j)) ≫ (A ◁ R.inc j) := by
      intro j
      conv_rhs => rw [← (r j).sum_repr (T ≫ (A ◁ R.proj j))]
      rw [Preadditive.sum_comp]
      simp only [Linear.smul_comp]
    rw [Finset.sum_congr rfl (fun j _ => hj j)]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [← Preadditive.comp_sum, ← whiskerLeft_sum, R.total, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  refine ⟨fun x y => (r x.1).repr
      ((l y.1 y.2 ≫ (L.inc y.1 ▷ C) ≫ (α_ A B C).hom) ≫ (A ◁ R.proj x.1)) x.2, ?_, ?_⟩
  · intro i k
    exact recon _
  · intro F' hF'
    ext ⟨j0, n0⟩ ⟨i, k⟩
    have h2 := proj (fun x => F' x ⟨i, k⟩) j0
    rw [hF' i k] at h2
    show F' ⟨j0, n0⟩ ⟨i, k⟩ = (r j0).repr
      ((l i k ≫ (L.inc i ▷ C) ≫ (α_ A B C).hom) ≫ (A ◁ R.proj j0)) n0
    rw [h2, Module.Basis.repr_sum_self]
