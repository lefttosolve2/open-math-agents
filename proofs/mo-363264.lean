import OMAStatements.S_mo_363264

namespace OMA.X_mo_363264

open OMA.S_mo_363264

private def BinaryTree := List Bool

private instance : PartialOrder BinaryTree where
  le a b := (b : List Bool) <+: (a : List Bool)
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ hab hbc := hbc.trans hab
  le_antisymm _ _ hab hba := hba.sublist.antisymm hab.sublist

private def tower : ℕ → PartOrd
  | 0 => PartOrd.of (Set ℕ)
  | 1 => PartOrd.of PUnit
  | 2 => PartOrd.of BinaryTree
  | _ => PartOrd.of PUnit

private theorem subsingleton_distributive (P : Type) [PartialOrder P] [Subsingleton P]
    (κ : Cardinal) : distributive P κ := by
  intro I hI D hd p
  refine ⟨p,le_rfl,Set.mem_iInter.mpr (fun i => ?_)⟩
  obtain ⟨q,_,hq⟩ := (hd i).1 p
  exact Subsingleton.elim q p ▸ hq

private theorem one_distributive (P : Type) [PartialOrder P] :
    distributive P (Order.succ (Cardinal.mk PUnit)) := by
  classical
  intro I hI D hd p
  have hcard : Cardinal.mk I ≤ 1 := by simpa using (Order.lt_succ_iff.mp hI)
  have hi : Subsingleton I := by
    rw [← Cardinal.mk_univ] at hcard
    exact ⟨fun i j => (Cardinal.mk_le_one_iff_set_subsingleton.mp hcard)
      (Set.mem_univ i) (Set.mem_univ j)⟩
  by_cases h : Nonempty I
  · obtain ⟨i⟩ := h
    obtain ⟨q,hqp,hq⟩ := (hd i).1 p
    exact ⟨q,hqp,Set.mem_iInter.mpr (fun j => hi.elim i j ▸ hq)⟩
  · exact ⟨p,le_rfl,Set.mem_iInter.mpr (fun i => False.elim (h ⟨i⟩))⟩

private theorem tower_distributive (n : ℕ) :
    distributive (tower (n+1)) (Order.succ (Cardinal.mk (tower n))) := by
  cases n with
  | zero => exact subsingleton_distributive PUnit _
  | succ n =>
    cases n with
    | zero => exact one_distributive BinaryTree
    | succ n => exact subsingleton_distributive PUnit _

private abbrev FullProduct := (n : ℕ) → tower (n+1)

private def lengthDense (k : ℕ) : Set FullProduct :=
  {p | k ≤ (p 1 : List Bool).length}

private theorem length_dense (k : ℕ) : forcingDense (lengthDense k) := by
  intro p
  let l : List Bool := p 1
  let w : tower (1+1) := l ++ List.replicate k false
  let q := Function.update p 1 w
  have hq : q 1 = w := Function.update_self _ _ _
  refine ⟨q, ?_, ?_⟩
  · intro n
    by_cases hn : n = 1
    · subst n
      rw [hq]
      exact ⟨List.replicate k false,rfl⟩
    · simp [q, Function.update_of_ne hn]
  · change k ≤ (q 1 : List Bool).length
    rw [hq]
    change k ≤ (l ++ List.replicate k false).length
    rw [List.length_append, List.length_replicate]
    omega

private theorem length_lower (k : ℕ) : IsLowerSet (lengthDense k) :=
  fun _ _ hpq hq => hq.trans (List.IsPrefix.length_le (hpq 1))

private def emptyProduct : FullProduct
  | 0 => PUnit.unit
  | 1 => []
  | _+2 => PUnit.unit

private theorem failure : ¬ distributive FullProduct (Cardinal.mk (tower 0)) := by
  intro h
  have hc : Cardinal.mk ℕ < Cardinal.mk (tower 0) := by
    change Cardinal.mk ℕ < Cardinal.mk (Set ℕ)
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  obtain ⟨p,_,hp⟩ := h ℕ hc lengthDense (fun k => ⟨length_dense k,length_lower k⟩) emptyProduct
  have hno := Set.mem_iInter.mp hp ((p 1 : List Bool).length + 1)
  exact (Nat.not_succ_le_self _) hno

end OMA.X_mo_363264

open OMA.X_mo_363264 in
theorem OMA.solution : type_of% @OMA.S_mo_363264.main := by
  intro h
  exact failure (h tower tower_distributive)
