import Mathlib
import OMAStatements.S_mo_204080



/-!
# A tensor equation related to an invariant of a diffeomorphism
Source: https://mathoverflow.net/questions/204080
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Ehm Wronski asks whether a nowhere-zero pullback difference of R equal to the
prescribed contraction of an invariant S with T forces T to be a pullback difference.
The answer is negative. The existential statement supplies a global smooth counterexample
on the real plane with p=1 and q=0. In this bidegree there is one contraction,
T(S,·). A linear involution is its own smooth inverse and derivative. The
contravariant output therefore also transforms by f. Smoothness and symmetry of T
are explicit. The obstruction rules out every vector-valued bilinear tensor field Q
even if no regularity is imposed on its coefficients.
-/
namespace OMA.S_mo_204080
open scoped ContDiff

theorem solution_proof : ∃ (f : E →L[ℝ] E) (S : VectorField) (R : OneField) (T : TwoField),
    Function.Involutive f ∧ f 0 = 0 ∧ ContDiff ℝ ∞ f ∧
    ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ T ∧
    (∀ x, pullVector f S x = S x) ∧ (∀ x a b, T x a b = T x b a) ∧
    (∀ x a, pullOne f R x a - R x a = T x (S x) a) ∧
    (∀ x, ∃ a, pullOne f R x a - R x a ≠ 0) ∧
    ¬ ∃ Q : TwoField, ∀ x a b, pullTwo f Q x a b - Q x a b = T x a b := by
  let x : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let e : E := (1, 0)
  let u : E := (0, 1)
  let f : E →L[ℝ] E := x.prod (-y)
  let S : VectorField := fun _ => e
  let R : OneField := fun _ => x.smulRight u
  let T : TwoField := fun _ => x.smulRight (x.smulRight ((-2 : ℝ) • u)) +
    y.smulRight (y.smulRight e)
  have hf (a : E) : f a = (a.1, -a.2) := rfl
  refine ⟨f, S, R, T, ?_, f.map_zero, f.contDiff, contDiff_const,
    contDiff_const, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp [hf]
  · intro z
    simp [pullVector, S, hf, e]
  · intro z a b
    ext <;> simp [T, x, y, e, u] <;> ring
  · intro z a
    ext <;> simp [pullOne, S, R, T, x, y, hf, e, u] <;> ring
  · intro z
    refine ⟨e, ?_⟩
    intro h
    have h' := congrArg Prod.snd h
    norm_num [pullOne, R, x, hf, e, u] at h'
  · rintro ⟨Q, hQ⟩
    have hu : f u = -u := by ext <;> simp [hf, u]
    have hu2 : Q 0 (-u) (-u) = Q 0 u u := by simp
    have hleft : (pullTwo f Q 0 u u).1 = (Q 0 u u).1 := by
      unfold pullTwo
      rw [f.map_zero, hu, hu2, hf]
    have hT : (T 0 u u).1 = 1 := by norm_num [T, x, y, e, u]
    have h := congrArg Prod.fst (hQ 0 u u)
    change (pullTwo f Q 0 u u).1 - (Q 0 u u).1 = (T 0 u u).1 at h
    rw [hleft, hT, sub_self] at h
    norm_num at h

end OMA.S_mo_204080

open OMA.S_mo_204080 in
theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  exact solution_proof
