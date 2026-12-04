import OMAStatements.S_arxiv_2101_04517
import Mathlib

open OMA.S_arxiv_2101_04517

private lemma pull {V E : Type*} (s d : E → V) (g p : E → ℚ) (v : V → ℚ) (S : Set (Option E)) (hp : ∀ e, p e = -v (s e) + g e + v (d e)) (h : LinearIndepOn ℚ (liftNormal s d p) S) : LinearIndepOn ℚ (liftNormal s d g) S := by
  let A : (Option V → ℚ) →ₗ[ℚ] (Option V → ℚ) :=
    { toFun := fun f i => match i with
        | none => f none
        | some x => f (some x) - v x * f none
      map_add' := by intros; funext i; cases i <;> simp <;> ring
      map_smul' := by intros; funext i; cases i <;> simp <;> ring }
  let T := LinearMap.lcomp ℚ ℚ A
  apply LinearIndependent.of_comp T
  convert h.linearIndependent using 1
  funext i
  apply LinearMap.ext
  intro f
  rcases i with ⟨i, hi⟩
  cases i with
  | none => rfl
  | some e =>
    change (f (some (s e)) - v (s e) * f none) - (f (some (d e)) - v (d e) * f none) + g e * f none = f (some (s e)) - f (some (d e)) + p e * f none
    rw [hp]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ s d g v S
  constructor
  · apply pull s d _ g (-v) S
    intro e; simp; ring
  · apply pull s d g _ v S
    intro e; rfl
