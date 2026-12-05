import OMAStatements.S_mo_439793
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

lemma li_ne_zero {v w : Fin 2 → ZMod 2}
    (h : LinearIndependent (ZMod 2) (![v, w] : Fin 2 → Fin 2 → ZMod 2)) : v ≠ 0 := by
  intro hv
  have hc := (Fintype.linearIndependent_iff.mp h)
  have hz := hc (fun i => if i = 0 then 1 else 0) (by simp [hv])
  have := hz 0
  simp at this

lemma li_ne_eq {v w : Fin 2 → ZMod 2}
    (h : LinearIndependent (ZMod 2) (![v, w] : Fin 2 → Fin 2 → ZMod 2)) : v ≠ w := by
  intro he
  have hc := (Fintype.linearIndependent_iff.mp h)
  have hz := hc (fun i => if i = 0 then 1 else 1) (by
    simp [he]
    funext k
    exact (show ∀ x : ZMod 2, x + x = 0 by decide) (w k))
  have := hz 0
  norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  intro ⟨A, hA⟩
  let g : Fin 4 → {v : Fin 2 → ZMod 2 // v ≠ 0} := fun i =>
    ⟨A.col i, by
      apply li_ne_zero (hA i (i + 1) (by omega))⟩
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hn
    have hh := hA i j hn
    exact li_ne_eq hh (Subtype.ext_iff.mp hij)
  have hc := Fintype.card_le_of_injective g hg
  norm_num at hc
