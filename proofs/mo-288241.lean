import OMAStatements.S_mo_288241

open OMA.S_mo_288241

namespace OMA.P_mo_288241

private def path : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v => u.val + 1 = v.val

private def cycle : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v => (u.val + 1) % 5 = v.val

private instance : DecidableRel path.Adj := by
  unfold path
  infer_instance

private instance : DecidableRel cycle.Adj := by
  unfold cycle
  infer_instance

private def pathPerm : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv := by intro i; fin_cases i <;> decide +kernel
  right_inv := by intro i; fin_cases i <;> decide +kernel

private def cyclePerm : Fin 5 ≃ Fin 5 where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv := by intro i; fin_cases i <;> decide +kernel
  right_inv := by intro i; fin_cases i <;> decide +kernel

private def pathFlip : path ≃g pathᶜ where
  toEquiv := pathPerm
  map_rel_iff' := by
    intro a b
    change pathᶜ.Adj (pathPerm a) (pathPerm b) ↔ path.Adj a b
    fin_cases a <;> fin_cases b <;> decide +kernel

private def cycleFlip : cycle ≃g cycleᶜ where
  toEquiv := cyclePerm
  map_rel_iff' := by
    intro a b
    change cycleᶜ.Adj (cyclePerm a) (cyclePerm b) ↔ cycle.Adj a b
    fin_cases a <;> fin_cases b <;> decide +kernel

private theorem pathConnected : path.Connected := by
  have h01 : path.Reachable 0 1 := (show path.Adj 0 1 by decide +kernel).reachable
  have h02 : path.Reachable 0 2 :=
    h01.trans (show path.Adj 1 2 by decide +kernel).reachable
  have h03 : path.Reachable 0 3 :=
    h02.trans (show path.Adj 2 3 by decide +kernel).reachable
  refine (path.connected_iff_exists_forall_reachable).2 ⟨0, ?_⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact h01
  · exact h02
  · exact h03

private theorem cycleConnected : cycle.Connected := by
  have h01 : cycle.Reachable 0 1 := (show cycle.Adj 0 1 by decide +kernel).reachable
  have h02 : cycle.Reachable 0 2 :=
    h01.trans (show cycle.Adj 1 2 by decide +kernel).reachable
  have h04 : cycle.Reachable 0 4 := (show cycle.Adj 0 4 by decide +kernel).reachable
  have h03 : cycle.Reachable 0 3 :=
    h04.trans (show cycle.Adj 4 3 by decide +kernel).reachable
  refine (cycle.connected_iff_exists_forall_reachable).2 ⟨0, ?_⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact h01
  · exact h02
  · exact h03
  · exact h04

private theorem noIso (Y : SimpleGraph (Fin 5)) : IsEmpty (path ≃g Y) :=
  ⟨fun e => (by decide : ¬ (Fintype.card (Fin 4) = Fintype.card (Fin 5)))
    (Fintype.card_congr e.toEquiv)⟩

private theorem reverseAdj {V : Type*} {G : SimpleGraph V} (e : G ≃g Gᶜ) (a b : V) :
    G.Adj (e a) (e b) ↔ Gᶜ.Adj a b := by
  by_cases hab : a = b
  · subst b
    simp
  · have hne : e a ≠ e b := fun h => hab (e.toEquiv.injective h)
    have h := e.map_rel_iff (a := a) (b := b)
    simp [SimpleGraph.compl_adj, hab, hne] at h ⊢
    tauto

-- Swapping adjacency and nonadjacency in both coordinates preserves the product.
private def productFlip {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}
    (e₁ : X ≃g Xᶜ) (e₂ : Y ≃g Yᶜ) : modularProduct X Y ≃g modularProduct X Y := by
  let e := e₁.toEquiv.prodCongr e₂.toEquiv
  let rel : V × W → V × W → Prop := fun u v =>
    (X.Adj u.1 v.1 ∧ Y.Adj u.2 v.2) ∨ (Xᶜ.Adj u.1 v.1 ∧ Yᶜ.Adj u.2 v.2)
  have hrel (u v : V × W) : rel (e u) (e v) ↔ rel u v := by
    change
      ((X.Adj (e₁ u.1) (e₁ v.1) ∧ Y.Adj (e₂ u.2) (e₂ v.2)) ∨
        (Xᶜ.Adj (e₁ u.1) (e₁ v.1) ∧ Yᶜ.Adj (e₂ u.2) (e₂ v.2))) ↔ rel u v
    rw [reverseAdj e₁, reverseAdj e₂, e₁.map_rel_iff, e₂.map_rel_iff]
    exact or_comm
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro u v
  change (SimpleGraph.fromRel rel).Adj (e u) (e v) ↔ (SimpleGraph.fromRel rel).Adj u v
  simp only [SimpleGraph.fromRel_adj, e.injective.ne_iff, hrel]

end OMA.P_mo_288241

open OMA.P_mo_288241 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288241.main) := by
  intro h
  obtain ⟨σ, τ, hfactor⟩ := h 4 5 path cycle pathConnected cycleConnected
    (pathFlip.connected_iff.mp pathConnected) (cycleFlip.connected_iff.mp cycleConnected)
    (noIso cycle) (noIso cycleᶜ) (productFlip pathFlip cycleFlip)
  have h0 : σ 0 = pathPerm 0 := (congrArg Prod.fst (hfactor 0 0)).symm
  have h1 : σ 1 = pathPerm 1 := (congrArg Prod.fst (hfactor 1 0)).symm
  have hedge := (σ.map_rel_iff (a := (0 : Fin 4)) (b := 1)).2
    (show path.Adj 0 1 by decide +kernel)
  rw [h0, h1] at hedge
  exact (show ¬ path.Adj (pathPerm 0) (pathPerm 1) by decide +kernel) hedge
