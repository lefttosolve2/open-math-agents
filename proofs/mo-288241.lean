import OMAStatements.S_mo_288241
import Mathlib

/-!
Disproof for MathOverflow 288241: connectivity of `X`, `Y`, `X̄`, `Ȳ` together with `X ≇ Y` and
`X ≇ Ȳ` does not force every automorphism of `X ◇ Y` to come from the Simple Construction.
Take `X = P₄` (the path on 4 vertices) and `Y = C₅` (the 5-cycle): all four of `P₄`, `C₅` and
their complements are connected, and the graphs have different orders, so `X ≇ Y` and `X ≇ Ȳ`.
The explicit automorphism `φ` of `P₄ ◇ C₅` below sends `(0, 0) ↦ (0, 0)` but `(0, 1) ↦ (3, 1)`,
so the first coordinate of `φ (x, y)` is not a function of `x` alone.
-/

namespace Mo288241

open OMA.S_mo_288241

/-- The path `0 - 1 - 2 - 3`. -/
def X : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => i.val + 1 = j.val

/-- The 5-cycle `0 - 1 - 2 - 3 - 4 - 0`. -/
def Y : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun i j => (i.val + 1) % 5 = j.val

instance : DecidableRel X.Adj := fun i j => decidable_of_iff _ (SimpleGraph.fromRel_adj _ i j).symm
instance : DecidableRel Y.Adj := fun i j => decidable_of_iff _ (SimpleGraph.fromRel_adj _ i j).symm
instance : DecidableRel (modularProduct X Y).Adj := fun p q =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ p q).symm

theorem connected_of {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (h : ∀ v : Fin (n + 1), G.Reachable 0 v) : G.Connected :=
  SimpleGraph.Connected.mk (fun u v => (h u).symm.trans (h v))

theorem hX : X.Connected := by
  have h01 : X.Adj 0 1 := by decide
  have h12 : X.Adj 1 2 := by decide
  have h23 : X.Adj 2 3 := by decide
  apply connected_of
  intro v
  fin_cases v
  · rfl
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable

theorem hXc : Xᶜ.Connected := by
  have h02 : Xᶜ.Adj 0 2 := by decide
  have h03 : Xᶜ.Adj 0 3 := by decide
  have h31 : Xᶜ.Adj 3 1 := by decide
  apply connected_of
  intro v
  fin_cases v
  · rfl
  · exact h03.reachable.trans h31.reachable
  · exact h02.reachable
  · exact h03.reachable

theorem hY : Y.Connected := by
  have h01 : Y.Adj 0 1 := by decide
  have h12 : Y.Adj 1 2 := by decide
  have h23 : Y.Adj 2 3 := by decide
  have h34 : Y.Adj 3 4 := by decide
  apply connected_of
  intro v
  fin_cases v
  · rfl
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable

theorem hYc : Yᶜ.Connected := by
  have h02 : Yᶜ.Adj 0 2 := by decide
  have h24 : Yᶜ.Adj 2 4 := by decide
  have h41 : Yᶜ.Adj 4 1 := by decide
  have h13 : Yᶜ.Adj 1 3 := by decide
  apply connected_of
  intro v
  fin_cases v
  · rfl
  · exact (h02.reachable.trans h24.reachable).trans h41.reachable
  · exact h02.reachable
  · exact ((h02.reachable.trans h24.reachable).trans h41.reachable).trans h13.reachable
  · exact h02.reachable.trans h24.reachable

theorem noIso : IsEmpty (X ≃g Y) :=
  ⟨fun e => by have := Fintype.card_congr e.toEquiv; simp at this⟩

theorem noIsoC : IsEmpty (X ≃g Yᶜ) :=
  ⟨fun e => by have := Fintype.card_congr e.toEquiv; simp at this⟩

/-- The table of `φ`: `φ (x, y) = T x y`. -/
def T : Fin 4 → Fin 5 → Fin 4 × Fin 5 :=
  ![![(0, 0), (3, 1), (0, 2), (1, 2), (1, 0)], ![(0, 4), (1, 1), (0, 3), (2, 4), (2, 3)], ![(3, 4), (2, 1), (3, 3), (1, 4), (1, 3)], ![(3, 0), (0, 1), (3, 2), (2, 2), (2, 0)]]

/-- The table of `φ⁻¹`. -/
def Ti : Fin 4 → Fin 5 → Fin 4 × Fin 5 :=
  ![![(0, 0), (3, 1), (0, 2), (1, 2), (1, 0)], ![(0, 4), (1, 1), (0, 3), (2, 4), (2, 3)], ![(3, 4), (2, 1), (3, 3), (1, 4), (1, 3)], ![(3, 0), (0, 1), (3, 2), (2, 2), (2, 0)]]

theorem left_inv' : ∀ p : Fin 4 × Fin 5, Ti (T p.1 p.2).1 (T p.1 p.2).2 = p := by decide
theorem right_inv' : ∀ p : Fin 4 × Fin 5, T (Ti p.1 p.2).1 (Ti p.1 p.2).2 = p := by decide

theorem map_adj : ∀ p q : Fin 4 × Fin 5,
    (modularProduct X Y).Adj (T p.1 p.2) (T q.1 q.2) ↔ (modularProduct X Y).Adj p q := by
  decide

/-- An automorphism of `P₄ ◇ C₅` that is not of product form. -/
def φ : modularProduct X Y ≃g modularProduct X Y where
  toFun p := T p.1 p.2
  invFun p := Ti p.1 p.2
  left_inv p := left_inv' p
  right_inv p := right_inv' p
  map_rel_iff' := map_adj _ _

end Mo288241

open Mo288241 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288241.main) := fun h => by
  obtain ⟨σ₁, σ₂, hσ⟩ := h 4 5 X Y hX hY hXc hYc noIso noIsoC φ
  have h0 := hσ 0 0
  have h1 := hσ 0 1
  have e : (φ (0, 0)).1 = (φ (0, 1)).1 := by rw [h0, h1]
  exact absurd e (by decide)
