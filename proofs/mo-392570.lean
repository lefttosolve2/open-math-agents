import OMAStatements.S_mo_392570
import Mathlib

/-!
Disproof: the equivalence fails already for the empty map into a two-point indiscrete space `Y`.
Every continuous `v : Y → Fin 3` is constant (the preimages of the open sets `{1}`, `{0, 1}`,
`{1, 2}` are `∅` or `Y`), so a constant lift exists and `lifts f` holds, while `Y` is not T₂.
-/

open OMA.S_mo_392570

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392570.main) := by
  intro H
  letI tY : TopologicalSpace (ULift Bool) := ⊤
  have hiff := H PEmpty (ULift Bool) (fun x => x.elim) (continuous_of_discreteTopology)
  have hl : lifts (fun x : PEmpty => (x.elim : ULift Bool)) := by
    letI : TopologicalSpace (Fin 5) := upTopology leftRel
    letI : TopologicalSpace (Fin 3) := upTopology rightRel
    intro u v hu hv _
    have same : ∀ a b, v a = v b := by
      intro a b
      have key : ∀ U : Set (Fin 3), IsOpen U → (v a ∈ U ↔ v b ∈ U) := by
        intro U hU
        rcases TopologicalSpace.isOpen_top_iff _ |>.1 (hv.isOpen_preimage U hU) with h | h
        · have ha : a ∉ v ⁻¹' U := by rw [h]; simp
          have hb : b ∉ v ⁻¹' U := by rw [h]; simp
          exact ⟨fun x => absurd x ha, fun x => absurd x hb⟩
        · have ha : a ∈ v ⁻¹' U := by rw [h]; simp
          have hb : b ∈ v ⁻¹' U := by rw [h]; simp
          exact ⟨fun _ => hb, fun _ => ha⟩
      have k1 := key {1} (by intro x hx y hy; simp [rightRel] at hx hy ⊢; omega)
      have k2 := key {0, 1} (by intro x hx y hy; simp [rightRel] at hx hy ⊢; omega)
      have k3 := key {1, 2} (by intro x hx y hy; simp [rightRel] at hx hy ⊢; omega)
      revert k1 k2 k3
      generalize v a = p
      generalize v b = q
      revert p q
      decide
    let g : Fin 3 → Fin 5 := ![0, 1, 4]
    refine ⟨fun _ => g (v (ULift.up true)), continuous_const, funext fun x => x.elim, ?_⟩
    funext y
    simp only [Function.comp_apply, same (ULift.up true) y]
    generalize v y = p
    revert p
    decide
  obtain ⟨-, -, hT2⟩ := hiff.2 hl
  obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ :=
    t2_separation (show (ULift.up true : ULift Bool) ≠ ULift.up false by simp)
  rcases TopologicalSpace.isOpen_top_iff _ |>.1 hU with h | h
  · rw [h] at ha; exact ha
  rcases TopologicalSpace.isOpen_top_iff _ |>.1 hV with h' | h'
  · rw [h'] at hb; exact hb
  rw [h, h'] at hUV
  exact Set.disjoint_left.1 hUV (Set.mem_univ (ULift.up true : ULift Bool)) (Set.mem_univ _)
