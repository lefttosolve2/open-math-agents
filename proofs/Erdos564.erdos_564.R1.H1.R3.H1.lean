import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn hm f
  let emb : Fin m ↪ Fin n :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hmn⟩,
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  obtain ⟨S, hScard, b, hb⟩ := hm (fun e => f (e.map emb))
  refine ⟨S.map emb, by simpa using hScard, b, fun e he he3 => ?_⟩
  let e₀ : Finset (Fin m) := S.filter (fun x => emb x ∈ e)
  have he_eq : e₀.map emb = e := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hye
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp (he hye)
      exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hye⟩, rfl⟩
  have he₀_card : e₀.card = 3 := by
    rw [← he_eq, Finset.card_map] at he3
    exact he3
  rw [← he_eq]
  exact hb e₀ (Finset.filter_subset _ S) he₀_card
