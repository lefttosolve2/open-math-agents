import OMAStatements.S_mo_371128
open OMA.S_mo_371128
namespace OMAAux_S_mo_371128

theorem main_aux : ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V],
  let G : V × V → V × V → ℝ := fun x y => inner ℝ x.1 y.1 + inner ℝ x.2 y.2
  let ω : V × V → V × V → ℝ := fun x y => inner ℝ x.1 y.2 - inner ℝ x.2 y.1
  let J : V × V → V × V := fun x => (-x.2, x.1)
  (∀ x, J (J x) = -x) ∧
  (∀ x y, ω x y = G (J x) y) ∧
  (∀ x y, G x y = ω (-J x) y) ∧
  (∀ x y, G (J x) (J y) = G x y) ∧
  (∀ (α : V × V → ℝ) (g : V × V), (∀ y, α y = G g y) →
    (∀ y, ω (-J g) y = α y) ∧ (∀ X, (∀ y, ω X y = α y) → X = -J g))  := by
  intro V _ _ G ω J
  have h1 : ∀ x, J (J x) = -x := fun x => rfl
  have h2 : ∀ x y, ω x y = G (J x) y := by
    intro x y
    simp only [G, ω, J, inner_neg_left]
    ring
  have h3 : ∀ x y, G x y = ω (-J x) y := by
    intro x y
    simp only [G, ω, J, Prod.fst_neg, Prod.snd_neg, neg_neg, inner_neg_left]
    ring
  have h4 : ∀ x y, G (J x) (J y) = G x y := by
    intro x y
    simp only [G, J, inner_neg_left, inner_neg_right, neg_neg]
    ring
  refine ⟨h1, h2, h3, h4, fun α g hα => ⟨fun y => ?_, fun X hX => ?_⟩⟩
  · rw [← h3, hα]
  · have key : ∀ y, G (J X) y = G g y := fun y => by rw [← h2, hX, hα]
    have h5 := key (J X - g)
    have h6 : inner ℝ ((J X).1 - g.1) ((J X).1 - g.1) + inner ℝ ((J X).2 - g.2) ((J X).2 - g.2) = (0:ℝ) := by
      simp only [G, Prod.fst_sub, Prod.snd_sub] at h5
      rw [inner_sub_left ((J X).1) g.1, inner_sub_left ((J X).2) g.2]
      linarith
    have n1 := real_inner_self_nonneg (x := (J X).1 - g.1)
    have n2 := real_inner_self_nonneg (x := (J X).2 - g.2)
    have a1 : (J X).1 = g.1 := sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm (by linarith) n1))
    have a2 : (J X).2 = g.2 := sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm (by linarith) n2))
    have e : J X = g := Prod.ext a1 a2
    rw [← e, h1, neg_neg]
end OMAAux_S_mo_371128

theorem OMA.solution : type_of% @OMA.S_mo_371128.main := by exact @OMAAux_S_mo_371128.main_aux
