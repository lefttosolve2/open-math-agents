import OMAStatements.S_mo_42771
import Mathlib

/-!
For each v in S the walk p v starts in S and ends outside I (hence outside S), so it has a dart
leaving S; send v to the edge of that dart. Two distinct v, w give distinct edges because the
walks p v and p w have disjoint edge sets.
-/

theorem OMA.solution : type_of% @OMA.S_mo_42771.main := by
  intro V G I target htarget p _ hdisj S hSI
  have key : ∀ v : S, ∃ d : G.Dart, d ∈ (p ⟨v.1, hSI v.2⟩).darts ∧ d.fst ∈ S ∧ d.snd ∉ S :=
    fun v => (p ⟨v.1, hSI v.2⟩).exists_boundary_dart S v.2 (fun h => htarget _ (hSI h))
  choose d hd hfst hsnd using key
  refine ⟨⟨fun v => ⟨(d v).edge, (d v).fst, hfst v, (d v).snd, hsnd v, (d v).adj, rfl⟩, ?_⟩⟩
  intro v w hvw
  have he : (d v).edge = (d w).edge := congrArg Subtype.val hvw
  by_contra hne
  have hne' : (⟨v.1, hSI v.2⟩ : I) ≠ ⟨w.1, hSI w.2⟩ :=
    fun h => hne (Subtype.ext (congrArg (fun x : I => (x : V)) h :))
  have h1 : (d v).edge ∈ (p ⟨v.1, hSI v.2⟩).edgeSet :=
    SimpleGraph.Walk.mem_edgeSet.mpr (List.mem_map_of_mem (hd v))
  have h2 : (d v).edge ∈ (p ⟨w.1, hSI w.2⟩).edgeSet := by
    rw [he]
    exact SimpleGraph.Walk.mem_edgeSet.mpr (List.mem_map_of_mem (hd w))
  exact Set.disjoint_left.mp (hdisj hne') h1 h2
