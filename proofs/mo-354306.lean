import OMAStatements.S_mo_354306
import Mathlib
abbrev emptyQ173 : Quiver.{0} (Fin 1) := ⟨fun _ _ => Empty⟩

theorem paths_len173 : ∀ (i j : Fin 1) (p : @Quiver.Path (Fin 1) emptyQ173 i j),
    @Quiver.Path.length (Fin 1) emptyQ173 i j p = 0 := by
  intro i j p
  cases p with
  | nil => rfl
  | cons _ e => exact e.elim

theorem paths_sub173 : ∀ a b : @OMA.S_mo_354306.Paths 1 emptyQ173, a = b := by
  rintro ⟨i, j, p⟩ ⟨i', j', p'⟩
  cases p with
  | cons _ e => exact e.elim
  | nil =>
    cases p' with
    | cons _ e => exact e.elim
    | nil =>
      have : i = i' := Subsingleton.elim _ _
      subst this; rfl

theorem pres173 : @OMA.S_mo_354306.presented ℝ ℝ _ _ _ 1 emptyQ173 := by
  let p0 : @OMA.S_mo_354306.Paths 1 emptyQ173 := ⟨0, 0, @Quiver.Path.nil _ emptyQ173 _⟩
  have hall : ∀ a : @OMA.S_mo_354306.Paths 1 emptyQ173, a = p0 := fun a => paths_sub173 a p0
  refine ⟨Finsupp.linearCombination ℝ (fun _ => (1 : ℝ)), ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨Finsupp.single p0 x, ?_⟩
    simp
  · intro i j k p r
    erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    simp
  · intro i j k l p r hjk
    exact absurd (Subsingleton.elim j k) hjk
  · intro c hc p _
    have hc' : c = Finsupp.single p0 (c p0) := by
      ext a; rw [hall a]; simp
    rw [hc'] at hc
    simp at hc
    rw [hall p]; exact hc

theorem OMA.solution : type_of% @OMA.S_mo_354306.main := by
  intro h
  have := @h ℝ ℝ _ _ _ _ 1 emptyQ173 Nat.one_pos (fun i j => by
      rw [Subsingleton.elim i j]; exact Relation.EqvGen.refl _)
    (fun i p => paths_len173 i i p) pres173
  apply this.1
  refine ⟨ModuleCat.of ℝ ℝ, ModuleCat.of ℝ ℝ, Algebra.ofId ℝ _,
    (Algebra.ofId ℝ _).comp (AlgEquiv.toOpposite ℝ ℝ).symm.toAlgHom,
    TensorProduct.lid ℝ ℝ, ?_⟩
  intro a b x y
  simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  ring
