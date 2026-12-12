import FormalConjectures.ErdosProblems.«274»

-- Reduction Erdos274.erdos_274.R1
-- Credit: @DiscoCharlie

/-!
# Universe Lifting and Proper-Subgroup Reduction of Erdős Problem 274 (Herzog–Schönheim)

Lifts a `Type 0` counterexample group `G` and canonical finite index set `Fin k` (`k ≥ 2`) to
arbitrary universes via `ULift`, and proves that in every exact covering of size `k ≥ 2` by
cosets of subgroups, every covering subgroup is proper (`P.parts i ≠ ⊤`).
-/

namespace OMA.R_Erdos274_erdos_274_R1

open scoped Pointwise Cardinal
open Erdos274

/--
Every exact covering of a group $G$ by $k \ge 2$ cosets consists strictly of proper subgroups
(`P.parts i ≠ ⊤`), and in `Type 0` existence of an exact covering with distinct subgroup
cardinalities is equivalent to existence with `ι = Fin k`, $k \ge 2$, and all subgroups proper.
-/
def H1 : Prop :=
  (∃ (G : Type) (_ : Group G), 1 < ENat.card G ∧
    ∃ (k : ℕ) (P : Group.ExactCovering G (Fin k)),
      2 ≤ k ∧ (∀ i : Fin k, P.parts i ≠ ⊤) ∧ ∀ i j : Fin k, i ≠ j → #(P.parts i) ≠ #(P.parts j)) ↔
  (∃ (G : Type) (_ : Group G), 1 < ENat.card G ∧
    ∃ (k : ℕ) (P : Group.ExactCovering G (Fin k)),
      2 ≤ k ∧ ∀ i j : Fin k, i ≠ j → #(P.parts i) ≠ #(P.parts j))

/--
Remaining open existence question in `Type 0` with canonical index set `Fin k` ($k \ge 2$) and
explicitly proper covering subgroups.
-/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G), 1 < ENat.card G ∧
    ∃ (k : ℕ) (P : Group.ExactCovering G (Fin k)),
      2 ≤ k ∧ (∀ i : Fin k, P.parts i ≠ ⊤) ∧ ∀ i j : Fin k, i ≠ j → #(P.parts i) ≠ #(P.parts j)

theorem main : H1 → H2 → type_of% @Erdos274.erdos_274 := by
  intro h1 h2
  obtain ⟨G, hGrp, hGcard, k, P, hk2, hdist⟩ := h1.mp h2
  refine ⟨ULift G, inferInstance, ?_, ULift (Fin k), inferInstance, ?_, ?_, ?_⟩
  · simpa [ENat.card_congr Equiv.ulift] using hGcard
  · refine
      { parts := fun i => (P.parts i.down).comap (MulEquiv.ulift (α := G)).toMonoidHom
        reps := fun i => ULift.up (P.reps i.down)
        nonempty := fun i => ⟨ULift.up 1, (P.parts i.down).one_mem⟩
        disjoint := ?_
        covers := ?_ }
    · intro i _ j _ hij
      have hdown : i.down ≠ j.down := fun h => hij (ULift.ext i j h)
      have hdisj := P.disjoint (Set.mem_univ i.down) (Set.mem_univ j.down) hdown
      dsimp only [Function.onFun] at hdisj ⊢
      rw [Set.disjoint_left] at hdisj ⊢
      rintro ⟨x⟩ hxi hxj
      rcases hxi with ⟨⟨a⟩, ha, hax⟩
      rcases hxj with ⟨⟨b⟩, hb, hbx⟩
      have hax' : P.reps i.down * a = x := congrArg ULift.down hax
      have hbx' : P.reps j.down * b = x := congrArg ULift.down hbx
      exact hdisj ⟨a, ha, hax'⟩ ⟨b, hb, hbx'⟩
    · ext ⟨x⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i : Fin k, P.reps i • (P.parts i : Set G) := by
        rw [P.covers]; trivial
      obtain ⟨i, a, ha, hax⟩ := Set.mem_iUnion.mp hx
      exact ⟨ULift.up i, ULift.up a, ha, congrArg ULift.up hax⟩
  · rw [Fintype.card_ulift, Fintype.card_fin]
    omega
  · intro i j hij
    have hdown : i.down ≠ j.down := fun h => hij (ULift.ext i j h)
    have hne : #(P.parts i.down) ≠ #(P.parts j.down) := hdist i.down j.down hdown
    have heq : ∀ r : ULift (Fin k),
        #(((P.parts r.down).comap (MulEquiv.ulift (α := G)).toMonoidHom : Subgroup (ULift G))) =
        Cardinal.lift #(P.parts r.down) := by
      intro r
      let e : {x : ULift G // x.down ∈ P.parts r.down} ≃ ULift {y : G // y ∈ P.parts r.down} :=
        { toFun := fun x => ULift.up ⟨x.1.down, x.2⟩
          invFun := fun y => ⟨ULift.up y.down.1, y.down.2⟩
          left_inv := fun ⟨⟨_⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩⟩ => rfl }
      exact (Cardinal.mk_congr e).trans (Cardinal.mk_uLift _)
    rw [heq i, heq j]
    intro hlift
    exact hne (Cardinal.lift_injective hlift)

end OMA.R_Erdos274_erdos_274_R1
