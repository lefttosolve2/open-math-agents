import OMAStatements.S_mo_379473
import Mathlib

/-!
Proof that the diagonal groupoid fiber over `(x, y)` is naturally equivalent
to the discrete groupoid of isomorphisms `x ≅ y`.
-/

open CategoryTheory OMA.S_mo_379473

private lemma compat_iff {C : Type} [Category C] {x y : C}
    (p q : DiagonalFiber x y) :
    (p.left.symm.trans p.right = q.left.symm.trans q.right) ↔
      ∃! a : p.obj ≅ q.obj, Compatible p q a := by
  constructor
  · intro h
    refine ⟨p.left.trans q.left.symm, ⟨?_, ?_⟩, ?_⟩
    · ext; simp
    · have h' : q.left.symm.trans q.right = p.left.symm.trans p.right := h.symm
      calc
        (p.left.trans q.left.symm).trans q.right
            = p.left.trans (q.left.symm.trans q.right) := by ext; simp [Category.assoc]
        _ = p.left.trans (p.left.symm.trans p.right) := by rw [h']
        _ = p.right := by ext; simp
    · intro b ⟨hbl, _⟩
      calc
        b = (b.trans q.left).trans q.left.symm := by ext; simp
        _ = p.left.trans q.left.symm := by rw [hbl]
  · rintro ⟨a, ⟨hal, har⟩, -⟩
    calc
      p.left.symm.trans p.right
          = (a.trans q.left).symm.trans (a.trans q.right) := by rw [hal, har]
      _ = q.left.symm.trans q.right := by
        ext; simp [Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  refine ⟨?_, ?_⟩
  · intro C _ x y f
    refine ⟨⟨⟨x, Iso.refl x, f⟩, by ext; simp⟩, ?_⟩
    intro p q
    exact compat_iff p q
  · intro C D _ _ F x y p
    ext
    simp [restrictFiber]
