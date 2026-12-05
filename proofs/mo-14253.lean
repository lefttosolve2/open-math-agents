import OMAStatements.S_mo_14253
import Mathlib

open OMA.S_mo_14253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  rintro ⟨g3, hg3⟩
  let s : Function.End (Fin 3) := ![0, 2, 1]
  let e : Function.End (Fin 3) := ![0, 0, 2]
  let f : Fin 2 → Function.End (Fin 3) := ![s, e]
  have hss : s * s = 1 := by funext x; fin_cases x <;> rfl
  have hee : e * e = e := by funext x; fin_cases x <;> rfl
  let φ : M →* Function.End (Fin 3) := PresentedMonoid.lift f (by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [map_mul, FreeMonoid.lift_eval_of, map_one]
      exact hss
    · simp only [map_mul, FreeMonoid.lift_eval_of]
      exact hee)
  have h1 : φ g1 = s := PresentedMonoid.lift_of _ _
  have h2 : φ g2 = e := PresentedMonoid.lift_of _ _
  let w : Fin 5 → M := ![1, g1, g2, g1 * g2, g2 * g1]
  let tgt : Fin 5 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![0, 0, 2], ![0, 0, 1], ![0, 2, 0]]
  have hcomp : ∀ i, (φ (w i) : Fin 3 → Fin 3) = tgt i := by
    intro i
    fin_cases i
    · simp only [w, map_one]; funext x; fin_cases x <;> rfl
    · simp only [w, h1]; funext x; fin_cases x <;> rfl
    · simp only [w, h2]; funext x; fin_cases x <;> rfl
    · simp only [w, map_mul, h1, h2]; funext x; fin_cases x <;> rfl
    · simp only [w, map_mul, h1, h2]; funext x; fin_cases x <;> rfl
  have htgt : Function.Injective tgt := by decide
  have hw : Function.Injective w := by
    intro i j hij
    apply htgt
    rw [← hcomp i, ← hcomp j, hij]
  have hli : LinearIndependent ℝ (fun i => MonoidAlgebra.of ℝ M (w i)) := by
    have := (MonoidAlgebra.basis M ℝ).linearIndependent.comp w hw
    convert this using 1
    funext i
    simp [MonoidAlgebra.basis_apply]
  let v : Fin 4 → MonoidAlgebra ℝ M :=
    ![1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨a, b, c, d, rfl⟩ := hg3 r
    have m : ∀ i, v i ∈ Submodule.span ℝ (Set.range v) := fun i => Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (m 0)
    · exact Submodule.smul_mem _ _ (m 1)
    · exact Submodule.smul_mem _ _ (m 2)
    · exact Submodule.smul_mem _ _ (m 3)
  have hfin : Module.Finite ℝ (MonoidAlgebra ℝ M) := by
    classical
    refine ⟨⟨Finset.univ.image v, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hspan
  have c1 := hli.fintype_card_le_finrank
  have c2 := finrank_range_le_card (R := ℝ) v
  rw [Set.finrank, hspan, finrank_top] at c2
  simp only [Fintype.card_fin] at c1 c2
  omega
