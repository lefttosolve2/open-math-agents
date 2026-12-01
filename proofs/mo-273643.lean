import OMAStatements.S_mo_273643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  let B : Fin M → Finset (Fin N) := fun i =>
    Finset.univ.filter (fun j => A i j = true)
  let U := rows.biUnion B
  refine ⟨Finset.univ \ U, ?_, ?_⟩
  · have hU : U.card ≤ rows.card * d :=
      Finset.card_biUnion_le_card_mul rows B d (fun i _ => hA i)
    rw [Finset.card_univ_sdiff, Fintype.card_fin]
    exact Nat.sub_le_sub_left hU N
  · intro i hi j hj
    cases he : A i j with
    | false => rfl
    | true =>
      have hjB : j ∈ B i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      exact False.elim ((Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr ⟨i, hi, hjB⟩))
