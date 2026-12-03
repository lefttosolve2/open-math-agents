import OMAStatements.S_arxiv_2603_17618
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17618.main := by
  intro Q I _ product leftDiv rightDiv K _ ρ mapProduct separates
  have assoc : ∀ x y z, product (product x y) z = product x (product y z) := by
    intro x y z
    apply separates
    intro i
    simp only [mapProduct, mul_assoc]
  refine ⟨assoc, ?_⟩
  obtain ⟨a⟩ := ‹Nonempty Q›
  obtain ⟨e, he⟩ := (rightDiv a).surjective a
  have hρe : ∀ i, ρ i e = 1 := by
    intro i
    have h := congrArg (ρ i) he
    simp only [mapProduct] at h
    exact mul_eq_right.mp h
  have h1 : ∀ x, product e x = x := by
    intro x
    apply separates
    intro i
    rw [mapProduct, hρe, one_mul]
  let inv : Q → Q := fun x => Classical.choose ((rightDiv x).surjective e)
  have h2 : ∀ x, product (inv x) x = e := fun x =>
    Classical.choose_spec ((rightDiv x).surjective e)
  exact ⟨@Group.ofLeftAxioms Q ⟨product⟩ ⟨inv⟩ ⟨e⟩ assoc h1 h2, fun _ _ => rfl⟩
