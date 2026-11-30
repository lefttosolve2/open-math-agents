import OMAStatements.S_mo_288241

/-!
Disproof for `mo-288241`.

Take `X = P₄` on `Fin 4` (edges `0-1-2-3`) and `Y = C₅` on `Fin 5` (edges `0-1-2-3-4-0`).
Both `X` and `Y` are connected and self-complementary (`σ₁ : X ≃g Xᶜ`, `σ₂ : Y ≃g Yᶜ`),
so `Xᶜ` and `Yᶜ` are also connected. Since `|Fin 4| = 4 ≠ 5 = |Fin 5|`, `X ≇ Y` and `X ≇ Yᶜ`.
The map `φ (x, y) = (σ₁ x, σ₂ y)` swaps the two disjuncts in the definition of
`modularProduct X Y`, so `φ` is an automorphism of `X ◇ Y`. However, `σ₁` is not an
automorphism of `X` (it maps the edge `0 ~ 1` to the non-edge `2 ≁ 0`), so `φ` does not
arise from the Simple Construction.
-/

namespace OMA_mo_288241

open OMA.S_mo_288241

private def P4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b => a.val + 1 = b.val

private def C5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b => b = a + 1

private def f1 : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 0
  | 2 => 3
  | 3 => 1

private def f1Inv : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | 3 => 2

private def e1 : Fin 4 ≃ Fin 4 where
  toFun := f1
  invFun := f1Inv
  left_inv := by decide
  right_inv := by decide

private def e2 : Fin 5 ≃ Fin 5 where
  toFun i := 2 * i
  invFun i := 3 * i
  left_inv := by decide
  right_inv := by decide

private lemma e1_adj (a b : Fin 4) : P4.Adj (e1 a) (e1 b) ↔ P4ᶜ.Adj a b := by
  fin_cases a <;> fin_cases b <;> simp [P4, e1, f1, SimpleGraph.fromRel_adj]

private lemma e1_compl_adj (a b : Fin 4) : P4ᶜ.Adj (e1 a) (e1 b) ↔ P4.Adj a b := by
  fin_cases a <;> fin_cases b <;> simp [P4, e1, f1, SimpleGraph.fromRel_adj]

private lemma e2_adj (a b : Fin 5) : C5.Adj (e2 a) (e2 b) ↔ C5ᶜ.Adj a b := by
  fin_cases a <;> fin_cases b <;> simp [C5, e2, SimpleGraph.fromRel_adj]

private lemma e2_compl_adj (a b : Fin 5) : C5ᶜ.Adj (e2 a) (e2 b) ↔ C5.Adj a b := by
  fin_cases a <;> fin_cases b <;> simp [C5, e2, SimpleGraph.fromRel_adj]

private lemma P4_connected : P4.Connected := by
  refine ⟨fun u v => ?_⟩
  have h01 : P4.Adj 0 1 := by simp [P4, SimpleGraph.fromRel_adj]
  have h12 : P4.Adj 1 2 := by simp [P4, SimpleGraph.fromRel_adj]
  have h23 : P4.Adj 2 3 := by simp [P4, SimpleGraph.fromRel_adj]
  have hr : ∀ w : Fin 4, P4.Reachable 0 w := fun w => by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (hr u).symm.trans (hr v)

private lemma C5_connected : C5.Connected := by
  refine ⟨fun u v => ?_⟩
  have h01 : C5.Adj 0 1 := by simp [C5, SimpleGraph.fromRel_adj]
  have h12 : C5.Adj 1 2 := by simp [C5, SimpleGraph.fromRel_adj]
  have h23 : C5.Adj 2 3 := by simp [C5, SimpleGraph.fromRel_adj]
  have h34 : C5.Adj 3 4 := by simp [C5, SimpleGraph.fromRel_adj]
  have hr : ∀ w : Fin 5, C5.Reachable 0 w := fun w => by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  exact (hr u).symm.trans (hr v)

private lemma P4_compl_connected : P4ᶜ.Connected := by
  let iso : P4 ≃g P4ᶜ := { e1 with map_rel_iff' := fun {a b} => e1_compl_adj a b }
  exact iso.connected_iff.mp P4_connected

private lemma C5_compl_connected : C5ᶜ.Connected := by
  let iso : C5 ≃g C5ᶜ := { e2 with map_rel_iff' := fun {a b} => e2_compl_adj a b }
  exact iso.connected_iff.mp C5_connected

private def phi : modularProduct P4 C5 ≃g modularProduct P4 C5 where
  toEquiv := Equiv.prodCongr e1 e2
  map_rel_iff' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    change (modularProduct P4 C5).Adj (e1 x₁, e2 y₁) (e1 x₂, e2 y₂) ↔
      (modularProduct P4 C5).Adj (x₁, y₁) (x₂, y₂)
    simp only [modularProduct, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq, e1_adj, e1_compl_adj, e2_adj, e2_compl_adj]
    tauto

end OMA_mo_288241

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288241.main) := by
  intro hmain
  have hne1 : IsEmpty (OMA_mo_288241.P4 ≃g OMA_mo_288241.C5) :=
    ⟨fun iso => by
      have hcard := Fintype.card_congr iso.toEquiv
      simp at hcard⟩
  have hne2 : IsEmpty (OMA_mo_288241.P4 ≃g OMA_mo_288241.C5ᶜ) :=
    ⟨fun iso => by
      have hcard := Fintype.card_congr iso.toEquiv
      simp at hcard⟩
  rcases hmain 4 5 OMA_mo_288241.P4 OMA_mo_288241.C5
    OMA_mo_288241.P4_connected OMA_mo_288241.C5_connected
    OMA_mo_288241.P4_compl_connected OMA_mo_288241.C5_compl_connected
    hne1 hne2 OMA_mo_288241.phi with ⟨σ₁, σ₂, hσ⟩
  have h0 : σ₁ 0 = 2 := congrArg Prod.fst (hσ 0 0).symm
  have h1 : σ₁ 1 = 0 := congrArg Prod.fst (hσ 1 0).symm
  have hadj : OMA_mo_288241.P4.Adj 0 1 := by simp [OMA_mo_288241.P4, SimpleGraph.fromRel_adj]
  have hmap : OMA_mo_288241.P4.Adj (σ₁ 0) (σ₁ 1) := σ₁.map_rel_iff.mpr hadj
  rw [h0, h1] at hmap
  simp [OMA_mo_288241.P4, SimpleGraph.fromRel_adj] at hmap
