import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3
import Mathlib

/-! Restrict a coloring to an embedded subset of the vertices. -/

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn h f
  let i : Fin m ↪ Fin n := ⟨Fin.castLE hmn, fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
  obtain ⟨S, hSk, b, hb⟩ := h (fun e => f (e.map i))
  refine ⟨S.map i, by simpa, b, ?_⟩
  intro e he he3
  classical
  let T := S.filter (fun x => i x ∈ e)
  have hT : T.map i = e := by
    ext y
    simp only [T, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (he hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hT3 : T.card = 3 := by rw [← Finset.card_map i, hT, he3]
  have hcolor := hb T (Finset.filter_subset _ _) hT3
  simpa only [hT] using hcolor
