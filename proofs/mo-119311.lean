import OMAStatements.S_mo_119311
import Mathlib

open FirstOrder FirstOrder.Language

/-- The language with no function symbols and one relation symbol in each arity. -/
def OMA.L119 : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, fun _ => Unit⟩

/-- The unary relation symbol. -/
def OMA.P119 : OMA.L119.Relations 1 := ()

/-- The formula P(x) and exists y, not P(y). -/
def OMA.phi119 : OMA.L119.Formula Unit :=
  (OMA.P119.boundedFormula₁ (Term.var (Sum.inl ()))) ⊓
    BoundedFormula.ex ((OMA.P119.boundedFormula₁ (Term.var (Sum.inr 0))).not)

/-- The structure on the naturals in which P is the initial segment up to n. -/
abbrev OMA.M119 (n : ℕ) : OMA.L119.Structure ℕ where
  funMap := fun f => Empty.elim f
  RelMap := fun _ xs => ∀ i, xs i ≤ n

/-- The last entry of a one-element snoc. -/
theorem OMA.snoc119 {N : Type*} (y : N) :
    (Fin.snoc (default : Fin 0 → N) y : Fin 1 → N) 0 = y := by
  simp [Fin.snoc]

theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  refine ⟨OMA.L119, OMA.phi119, OMA.M119, ?_, ?_⟩
  · intro n k hk
    simp only [OMA.phi119, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_rel₁]
    refine ⟨?_, n + 1, ?_⟩
    · intro i
      simpa using hk
    · intro h
      have h0 := h 0
      simp [OMA.snoc119] at h0
  · rintro ⟨N, ⟨x⟩, S, h⟩
    have hx := h x
    simp only [OMA.phi119, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_rel₁] at hx
    obtain ⟨-, y, hy⟩ := hx
    apply hy
    have hy' := h y
    simp only [OMA.phi119, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_rel₁] at hy'
    simpa [OMA.snoc119] using hy'.1
