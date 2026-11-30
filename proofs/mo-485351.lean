import OMAStatements.S_mo_485351
import Mathlib

open scoped ENNReal Classical
open OMA.S_mo_485351

theorem OMA.solution : type_of% @OMA.S_mo_485351.main := by
  intro m n w
  let M : ℕ := ∑ i : Fin m, ∑ j : Fin n, w i j
  let S : Set (Network m n) := {v | statistics v = statistics w}
  have hS_fin : S.Finite := by
    let box : Set (Network m n) :=
      Set.pi Set.univ fun _ : Fin m => Set.pi Set.univ fun _ : Fin n => Set.Iic M
    have hbox_fin : box.Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Iic M
    refine hbox_fin.subset fun v hv i _ j _ => ?_
    have hrow : ∑ j' : Fin n, v i j' = ∑ j' : Fin n, w i j' := by
      have h1 := congrArg (fun x => (x.1 i).2) hv
      exact h1
    have hle1 : v i j ≤ ∑ j' : Fin n, v i j' :=
      Finset.single_le_sum (f := fun j' => v i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hle2 : ∑ j' : Fin n, w i j' ≤ M :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, w i' j') (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    exact le_trans hle1 (hrow ▸ hle2)
  let s : Finset (Network m n) := hS_fin.toFinset
  have hs_mem : ∀ v, v ∈ s ↔ statistics v = statistics w := by
    intro v
    simp [s, S]
  have hs_ne : s.Nonempty := ⟨w, (hs_mem w).mpr rfl⟩
  refine ⟨s, PMF.uniformOfFinset s hs_ne, hs_mem, ?_, ?_⟩
  · intro v hv
    simp [PMF.uniformOfFinset_apply, hv]
  · intro v hv
    simp [PMF.uniformOfFinset_apply, hv]
