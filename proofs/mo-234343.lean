import OMAStatements.S_mo_234343
import Mathlib

open OMA.S_mo_234343

theorem OMA.solution : type_of% @OMA.S_mo_234343.main := by
  intro V _ edge S hreach
  classical
  let W := Submodule.span ℝ (indicator '' {p | FromSource edge S p})
  have hpath {p : List V} (hp : FromSource edge S p) : indicator p ∈ W :=
    Submodule.subset_span ⟨p, hp, rfl⟩
  have hsingle (v : V) :
      ∀ p : List V, FromSource edge S (v :: p) → Pi.single v (1 : ℝ) ∈ W := by
    intro p hp
    cases hp with
    | start hv =>
      have h : indicator [v] = Pi.single v (1 : ℝ) := by
        funext x
        by_cases hx : x = v
        · subst x
          simp [indicator]
        · simp [indicator, hx, Pi.single_eq_of_ne]
      rw [← h]
      exact hpath (FromSource.start hv)
    | @extend u _ tail hp hEdge hnot =>
      have heq : indicator (v :: u :: tail) - indicator (u :: tail) = Pi.single v (1 : ℝ) := by
        funext x
        by_cases hx : x = v
        · subst x
          simp [indicator, hnot]
        · simp [indicator, hx, Pi.single_eq_of_ne]
      rw [← heq]
      exact W.sub_mem (hpath (FromSource.extend hp hEdge hnot)) (hpath hp)
  change W = ⊤
  apply top_unique
  intro f _
  have he : (∑ v : V, f v • Pi.single v (1 : ℝ)) = f := by
    funext x
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [← he]
  exact Submodule.sum_mem W fun v _ => by
    obtain ⟨p, hp⟩ := hreach v
    exact W.smul_mem (f v) (hsingle v p hp)
