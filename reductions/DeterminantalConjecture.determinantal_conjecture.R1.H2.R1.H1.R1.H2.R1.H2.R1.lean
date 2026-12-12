import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! The fixed exceptional vector and the thirteen block indicators describe
normalized rank-two matching gaps. A failing configuration with seven contacts
reduces to at most six positive ordinary coefficients in these coordinates. -/
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators Matrix

/-- Every strict support failure with seven contacts yields a normalized
rank-two gap and a strict violation of its canonical budget. -/
def H1 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (U : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (p : Equiv.Perm (Fin 4)) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ),
    let h (s : Equiv.Perm (Fin 4)) :=
      let P := c (s 0) * (1 + c (s 1))
      f (P, P * c (s 2))
    (∀ s, h s ≤ h p) → 7 ≤ (Finset.univ.filter (fun s => h s = h p)).card →
    h p < ∑ s, w U s * h s →
    ∃ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
      A.rank ≤ 2 ∧
      0 < μ ∧
      (∀ i, 0 ≤ x i) ∧
      (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) ∧
      (Finset.univ.filter (fun i => 0 < x i)).card ≤ 6 ∧
      exceptional V < 0 ∧
      (∑ i, x i * cost V i) < -exceptional V

/-- The canonical lower bound for rank-two gaps supported on at most six
ordinary blocks, with the signed weights of an actual unitary. -/
def H2 : Prop :=
  let blocks : Fin 13 → Finset (Fin 4) × Finset (Fin 4) := ![({0,1},{0,1}), ({0,2},{0,2}), ({0,3},{0,3}),
    ({0},{0}), ({1},{1}), ({2},{2}), ({3},{3}),
    ({0,1},{0,2}), ({0,1},{1,3}), ({0,2},{0,3}), ({0,2},{1,2}),
    ({0,3},{0,1}), ({0,3},{2,3})]
  let b (I J : Finset (Fin 4)) (s : Equiv.Perm (Fin 4)) : ℝ := if I.image s = J then 1 else 0
  let e (s : Equiv.Perm (Fin 4)) :=
    ((∑ i, b {i} {i} s) + b {0,1} {0,2} s + b {0,1} {1,3} s
      - b {0,2} {0,1} s - b {0,2} {2,3} s) / 2
  let o (i : Fin 13) := b (blocks i).1 (blocks i).2
  let w (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (s : Equiv.Perm (Fin 4)) :=
    (((Equiv.Perm.sign s : ℤ) : ℂ) * (∏ r, V.val r (s r)) * (star V.val).det).re
  let exceptional (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) := ∑ s, e s * w V s
  let cost (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (i : Fin 13) :=
    ∑ s : Equiv.Perm (Fin 4), if (blocks i).1.image s = (blocks i).2 then w V s else 0
  ∀ (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) (A : Matrix (Fin 4) (Fin 4) ℂ) (M μ : ℝ) (x : Fin 13 → ℝ),
    A.rank ≤ 2 →
    0 < μ →
    (∀ i, 0 ≤ x i) →
    (∀ s, M - (∏ r, A r (s r)).re = μ * (e s + ∑ i, x i * o i s)) →
    (Finset.univ.filter (fun i => 0 < x i)).card ≤ 6 →
    exceptional V < 0 →
    -exceptional V ≤ ∑ i, x i * cost V i

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro normalize bound U p c f w h hm hc
  by_contra! fail
  obtain ⟨V, A, M, μ, x, hA, hμ, hx, hgap, haxes, hneg, hbad⟩ :=
    normalize U p c f hm hc fail
  exact (not_lt_of_ge (bound V A M μ x hA hμ hx hgap haxes hneg)) hbad

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
