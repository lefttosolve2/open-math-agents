import OMAStatements.S_mo_363264
import Mathlib

open OMA.S_mo_363264

private def P : ℕ → PartOrd
  | 0 => PartOrd.of (Set ℕ)
  | 1 => PartOrd.of Unit
  | 2 => PartOrd.of ℕᵒᵈ
  | _+3 => PartOrd.of Unit

private lemma unitD (k : Cardinal) : distributive Unit k := by
  intro I _ D h p
  refine ⟨p, le_rfl, Set.mem_iInter.mpr fun i => ?_⟩
  obtain ⟨q, _, hq⟩ := (h i).1 p
  simpa only [Subsingleton.elim q p] using hq

private lemma smallD : distributive ℕᵒᵈ (Order.succ (Cardinal.mk Unit)) := by
  intro I hi D h p
  have hle : Cardinal.mk I ≤ 1 := by simpa using (Order.lt_succ_iff.mp hi)
  haveI : Subsingleton I := Cardinal.le_one_iff_subsingleton.mp hle
  by_cases hn : Nonempty I
  · obtain ⟨i⟩ := hn
    obtain ⟨q, hq, hd⟩ := (h i).1 p
    exact ⟨q, hq, Set.mem_iInter.mpr fun j => Subsingleton.elim i j ▸ hd⟩
  · exact ⟨p, le_rfl, Set.mem_iInter.mpr fun i => (hn ⟨i⟩).elim⟩

theorem OMA.solution : type_of% @OMA.S_mo_363264.main := by
  intro H
  have hh := H P (by intro n; match n with | 0 => exact unitD _ | 1 => exact smallD | n+2 => exact unitD _)
  let D : ℕ → Set ((n : ℕ) → P (n+1)) := fun i => {x | i ≤ (show ℕ from x 1)}
  have hd := hh ℕ (by change Cardinal.mk ℕ < Cardinal.mk (Set ℕ); rw [Cardinal.mk_set]; exact Cardinal.cantor _) D (by
    intro i
    constructor
    · intro x
      let y : (n : ℕ) → P (n+1) := fun n => match n with | 0 => () | 1 => Nat.max i (x 1) | k+2 => ()
      refine ⟨y, ?_, Nat.le_max_left _ _⟩
      intro j
      match j with
      | 0 => exact le_of_eq (Subsingleton.elim (α := Unit) _ _)
      | 1 => exact Nat.le_max_right _ _
      | k+2 => exact le_of_eq (Subsingleton.elim (α := Unit) _ _)
    · intro x y hxy hy
      exact Nat.le_trans hy (hxy 1))
  let p : (n : ℕ) → P (n+1) := fun n => match n with | 0 => () | 1 => (0 : ℕ) | _+2 => ()
  obtain ⟨q, _, hq⟩ := hd p
  exact (Nat.not_succ_le_self _) (Set.mem_iInter.mp hq ((show ℕ from q 1)+1))
