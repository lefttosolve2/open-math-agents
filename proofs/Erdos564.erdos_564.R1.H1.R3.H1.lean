import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3
import Mathlib

-- Monotonicity in the ground set: pull a colouring of Fin n back along Fin m ↪ Fin n.
theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn hm f
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  obtain ⟨S, hS, b, hb⟩ := hm (fun e => f (e.map emb))
  refine ⟨S.map emb, by rw [Finset.card_map, hS], b, ?_⟩
  intro e he hcard
  have hpre : (e.preimage emb emb.injective.injOn).map emb = e := by
    ext x
    simp only [Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (he hx)
      exact ⟨y, hx, rfl⟩
  have h1 : e.preimage emb emb.injective.injOn ⊆ S := by
    intro y hy
    rw [Finset.mem_preimage] at hy
    obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (he hy)
    rwa [← emb.injective hzy]
  have h2 : (e.preimage emb emb.injective.injOn).card = 3 := by
    rw [← hcard, ← hpre, Finset.card_map, hpre]
  have := hb _ h1 h2
  simp only [hpre] at this
  exact this
