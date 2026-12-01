import OMAStatements.S_mo_25588
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_25588.main := by
  refine ⟨Cat.of ℕ, Cat.of ℕ, 𝟭 ℕ, 𝟭 ℕ, ⟨Adjunction.id⟩,
    CategoryTheory.Monad.id ℕ, 𝟙 (𝟭 ℕ), ?_⟩
  change ∀ (T : CategoryTheory.Monad ℕ) (q : 𝟭 ℕ ⟶ T.toFunctor), ∃! t : MonadHom (CategoryTheory.Monad.id ℕ) T, 𝟙 (𝟭 ℕ) ≫ t.toNatTrans = q
  intro T q
  let t : MonadHom (CategoryTheory.Monad.id ℕ) T :=
    MonadHom.mk q (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  refine ⟨t, Category.id_comp q, ?_⟩
  intro g _
  apply MonadHom.ext
  funext X
  exact Subsingleton.elim _ _
