import OMAStatements.S_mo_247177
import Mathlib

open OMA.S_mo_247177 CategoryTheory

/-!
Counterexample: the poset `P = {(0,0) < (1,0), (0,0) < (0,1)}` (a V shape, as a category) and
its opposite `Pᵒᵈ`. Reversing a chain gives a bijection between the `m`-chains of `P` and of
`Pᵒᵈ`, so both have the same zeta function, but `P` has an initial object and `Pᵒᵈ` has none,
so they are not equivalent.
-/

namespace OMA.S_mo_247177.Pf

abbrev P : Type := {p : Bool × Bool // p ≠ (true, true)}

instance : FinCategory P where
  fintypeObj := inferInstance
  fintypeHom X Y := inferInstanceAs (Fintype (ULift (PLift (X ≤ Y))))

instance : FinCategory Pᵒᵈ where
  fintypeObj := inferInstance
  fintypeHom X Y := inferInstanceAs (Fintype (ULift (PLift (X ≤ Y))))

/-- Functors from `Fin n` into a preorder are monotone maps. -/
def e1 (n : ℕ) (Q : Type) [Preorder Q] : (Fin n ⥤ Q) ≃ (Fin n →o Q) where
  toFun F := ⟨F.obj, F.monotone⟩
  invFun f := f.monotone.functor
  left_inv _ := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  right_inv _ := rfl

/-- Reversing a chain. -/
def e2 (n : ℕ) (Q : Type) [Preorder Q] : (Fin n →o Q) ≃ (Fin n →o Qᵒᵈ) where
  toFun f := ⟨fun i => OrderDual.toDual (f i.rev), fun a b h => by
    simpa [OrderDual.toDual_le_toDual] using f.monotone (Fin.rev_le_rev.2 h)⟩
  invFun g := ⟨fun i => OrderDual.ofDual (g i.rev), fun a b h => by
    simpa [OrderDual.ofDual_le_ofDual] using g.monotone (Fin.rev_le_rev.2 h)⟩
  left_inv f := by ext i; change f i.rev.rev = f i; rw [Fin.rev_rev]
  right_inv g := by ext i; change g i.rev.rev = g i; rw [Fin.rev_rev]

theorem count_eq : chainCount P = chainCount Pᵒᵈ := by
  funext m
  exact Nat.card_congr ((e1 (m+1) P).trans ((e2 (m+1) P).trans (e1 (m+1) Pᵒᵈ).symm))

theorem zeta_eq : zeta P = zeta Pᵒᵈ := by
  unfold zeta
  rw [count_eq]

/-- An equivalence carries an object with maps to every object to another such object. -/
theorem transfer {C D : Type} [SmallCategory C] [SmallCategory D] (e : C ≌ D) (i : C)
    (h : ∀ j, Nonempty (i ⟶ j)) : ∀ d, Nonempty (e.functor.obj i ⟶ d) :=
  fun d => ⟨e.functor.map (h (e.inverse.obj d)).some ≫ e.counit.app d⟩

theorem P_init : ∀ j : P, Nonempty ((⟨(false, false), by decide⟩ : P) ⟶ j) := by
  intro j
  refine ⟨homOfLE ?_⟩
  revert j
  decide

theorem Pd_no_init : ∀ i : Pᵒᵈ, ¬ ∀ j : Pᵒᵈ, Nonempty (i ⟶ j) := by
  intro i h
  have h1 := (h (OrderDual.toDual ⟨(true, false), by decide⟩)).some.le
  have h2 := (h (OrderDual.toDual ⟨(false, true), by decide⟩)).some.le
  clear h
  revert h1 h2
  revert i
  decide

end OMA.S_mo_247177.Pf

open OMA.S_mo_247177.Pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247177.main) := by
  intro h
  obtain ⟨e⟩ := h P Pᵒᵈ zeta_eq
  exact Pd_no_init _ (transfer e _ P_init)
