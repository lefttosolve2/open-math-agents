import OMAStatements.S_mo_119311

/-!
# Proof of MathOverflow 119311

We exhibit a relational first-order language `L` with a single unary predicate `P`,
structures `M n` on `ℕ` interpreting `P` as `· ≤ n`, and the formula
`φ(x) := ¬ (P(x) → ∀ y, P(y))` (equivalently `P(x) ∧ ∃ y, ¬ P(y)`).
For every `k ≤ n`, `M n ⊨ φ(k)` since `k ≤ n` and `n + 1` falsifies `P`.
Yet no nonempty structure `N` can satisfy `∀ x, N ⊨ φ(x)`, because every `y : N`
would have to satisfy `P(y)` (lest `P(y) → ∀ z, P(z)` hold vacuously), making
`P(x) → ∀ z, P(z)` true at any element `x : N`.
-/

namespace OMA.P119311

open FirstOrder
open FirstOrder.Language

def lang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

def relSym : lang.Relations 1 := ()

abbrev struct (m : ℕ) : lang.Structure ℕ where
  funMap f _ := f.elim
  RelMap {n} r v := match n with
    | 1 => v 0 ≤ m
    | 0 => r.elim
    | _ + 2 => r.elim

def phi : lang.Formula Unit :=
  let p0 : lang.BoundedFormula Unit 0 :=
    BoundedFormula.rel relSym (fun _ => Term.var (Sum.inl ()))
  let p1 : lang.BoundedFormula Unit 1 :=
    BoundedFormula.rel relSym (fun _ => Term.var (Sum.inr 0))
  BoundedFormula.imp (BoundedFormula.imp p0 (BoundedFormula.all p1)) BoundedFormula.falsum

end OMA.P119311

theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  refine ⟨OMA.P119311.lang, OMA.P119311.phi, OMA.P119311.struct, ?_, ?_⟩
  · intro n k hkn
    simp only [OMA.P119311.phi, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize,
      FirstOrder.Language.Term.realize]
    intro h
    have hk : @FirstOrder.Language.Structure.RelMap OMA.P119311.lang ℕ
        (OMA.P119311.struct n) 1 OMA.P119311.relSym (fun _ => k) := hkn
    have hall := h hk
    have hsucc : @FirstOrder.Language.Structure.RelMap OMA.P119311.lang ℕ
        (OMA.P119311.struct n) 1 OMA.P119311.relSym (fun _ => n + 1) := by
      simpa [Fin.snoc] using hall (n + 1)
    exact Nat.not_succ_le_self n hsucc
  · rintro ⟨N, ⟨x₀⟩, S, hN⟩
    have hall : ∀ y : N, S.RelMap OMA.P119311.relSym (fun _ => y) := by
      intro y
      by_contra hny
      have hy := hN y
      simp only [OMA.P119311.phi, FirstOrder.Language.Formula.Realize,
        FirstOrder.Language.BoundedFormula.Realize,
        FirstOrder.Language.Term.realize] at hy
      apply hy
      intro hy_pos
      exact absurd (by simpa using hy_pos) hny
    have hx0 := hN x₀
    simp only [OMA.P119311.phi, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize,
      FirstOrder.Language.Term.realize] at hx0
    apply hx0
    intro _ a
    simpa [Fin.snoc] using hall a
